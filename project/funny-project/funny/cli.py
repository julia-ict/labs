"""Командная строка компилятора Funny.

    python3 -m funny <команда> <файл.funny> [аргументы] [опции]

Команды:
  tokens   — список токенов (эталон для T0)
  ast      — AST после семантического анализа (типы выведены)
  interp   — исполнить функцию эталонным интерпретатором
  tac      — трёхадресный код
  cfg      — CFG по базовым блокам
  opt      — TAC после локальных оптимизаций (свертка + DCE)
  compile  — сгенерировать <имя>.class (JVM)
  run      — скомпилировать, сгенерировать драйвер и запустить java
  vc       — условия корректности (wp, бонус)
  smt      — SMT-LIB2 скрипт для Z3 (бонус)
  verify   — проверка VC через Z3 (бонус)
  check    — массовая проверка каталога .funny (бонус)

Аргументы функций: целые (например 42) или массивы [1,2,3].
"""

from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

from . import ast as A
from .codegen import build_driver, compile_module, method_descriptor
from .errors import FunnyError, FunnyRuntimeError, ParseError, SemanticError
from .interp import Interp
from .lexer import tokenize
from .parser import parse_source
from .sema import analyze
from .smt import HAVE_Z3, SmtError, check_vc, emit_smtlib
from .vcgen import function_vcs, simplify, to_source, top_conjuncts
from .ir import build_cfg, gen_function, print_cfg, print_tac
from .opt import optimize

_PROJECT_ROOT = Path(__file__).resolve().parent.parent
_DEFAULT_JAR = _PROJECT_ROOT / "runtime_jar" / "funny-runtime.jar"

_CLASSNAME_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*$")


# ---------- загрузка ----------

def load(path: str):
    src = Path(path).read_text(encoding="utf-8")
    module = parse_source(src)
    sema = analyze(module)
    return module, sema


def parse_args_list(args, f, where: str):
    """Строки CLI -> ('int', v) | ('array', [..]) со сверкой сигнатуры."""
    ptypes = [t for _, t in f.params]
    if len(args) != len(ptypes):
        raise FunnyError(
            f"{where}: функция '{f.name}' ожидает {len(ptypes)} аргументов, "
            f"передано {len(args)}")
    out = []
    for raw, t in zip(args, ptypes):
        if t == "int":
            try:
                out.append(("int", int(raw)))
            except ValueError:
                raise FunnyError(f"{where}: аргумент {raw!r} не является целым")
        else:
            s = raw.strip()
            if not (s.startswith("[") and s.endswith("]")):
                raise FunnyError(
                    f"{where}: аргумент {raw!r} должен быть массивом вида [1,2,3]")
            try:
                vals = [int(x) for x in s[1:-1].replace(" ", "").split(",") if x]
            except ValueError:
                raise FunnyError(f"{where}: массив {raw!r} содержит не целые")
            out.append(("array", vals))
    return out


def args_to_python(specs):
    py = []
    for kind, v in specs:
        py.append(v)
    return py


def result_to_string(res):
    if isinstance(res, tuple):
        return "[" + ", ".join(str(x) for x in res) + "]"
    if isinstance(res, list):
        return "[" + ", ".join(str(x) for x in res) + "]"
    return str(res)


# ---------- команды ----------

def cmd_tokens(args):
    toks = tokenize(Path(args.file).read_text(encoding="utf-8"))
    for t in toks:
        print(f"{t.line}:{t.col}\t{t.kind}\t{t.text!r}")
    return 0


def cmd_ast(args):
    module, sema = load(args.file)
    print(A.dump_module(module))
    return 0


def cmd_interp(args):
    module, sema = load(args.file)
    if args.func not in sema.funcs:
        raise FunnyError(f"нет функции '{args.func}'")
    f = sema.funcs[args.func]
    specs = parse_args_list(args.call_args, f, "interp")
    res = Interp(sema).call(args.func, args_to_python(specs))
    print(result_to_string(res))
    return 0


def cmd_tac(args):
    module, sema = load(args.file)
    for f in sema.funcs.values():
        instrs = gen_function(f)
        print(print_tac(f.name, f.params, f.returns, instrs))
        print()
    return 0


def cmd_opt(args):
    module, sema = load(args.file)
    for f in sema.funcs.values():
        instrs = gen_function(f)
        opt, stats = optimize(instrs)
        print(print_tac(f.name + " (после оптимизаций)", f.params, f.returns, opt))
        print(f"  # статистика: {stats}")
        print()
    return 0


def cmd_cfg(args):
    module, sema = load(args.file)
    for f in sema.funcs.values():
        instrs = gen_function(f)
        print(print_cfg(f.name, build_cfg(instrs)))
        print()
    return 0


def cmd_compile(args):
    module, sema = load(args.file)
    stem = Path(args.file).stem
    if not _CLASSNAME_RE.match(stem):
        raise FunnyError(f"имя файла '{stem}' не является допустимым именем класса JVM")
    outdir = Path(args.o) if args.o else Path(args.file).parent
    outdir.mkdir(parents=True, exist_ok=True)
    data = compile_module(sema, stem)
    target = outdir / f"{stem}.class"
    target.write_bytes(data)
    print(f"записан {target} ({len(data)} байт)")
    return 0


def cmd_run(args):
    module, sema = load(args.file)
    if args.func not in sema.funcs:
        raise FunnyError(f"нет функции '{args.func}'")
    f = sema.funcs[args.func]
    specs = parse_args_list(args.call_args, f, "run")
    stem = Path(args.file).stem
    if not _CLASSNAME_RE.match(stem):
        raise FunnyError(f"имя файла '{stem}' не является допустимым именем класса JVM")
    jar = Path(args.jar) if args.jar else _DEFAULT_JAR
    if not jar.exists():
        raise FunnyError(f"рантайм-jar не найден: {jar}")
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        (tmp / f"{stem}.class").write_bytes(compile_module(sema, stem))
        driver_name = "FunnyMain"
        (tmp / f"{driver_name}.class").write_bytes(
            build_driver(driver_name, stem, f, specs))
        cmd = ["java", "-cp", f"{tmp}{os.pathsep}{jar}", driver_name]
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=30)
    if proc.returncode == 0:
        print(proc.stdout.strip())
        return 0
    err = proc.stderr
    if "ArithmeticException" in err:
        print("RuntimeException: DivisionByZero (JVM ArithmeticException)")
    elif "ArrayIndexOutOfBoundsException" in err:
        print("RuntimeException: ArrayIndexOutOfBounds (JVM)")
    else:
        print(err.strip()[-800:])
    return 3


def _each_function_vcs(sema):
    for f in sema.funcs.values():
        yield f, function_vcs(sema, f)


def cmd_vc(args):
    module, sema = load(args.file)
    for f, vcs in _each_function_vcs(sema):
        print(f"функция {f.name} (строка {f.loc[0]})")
        for k, vc in enumerate(vcs, 1):
            prem = simplify(vc.premise)
            conc = simplify(vc.conclusion)
            where = f" (строка {vc.loc[0]})" if vc.loc else ""
            print(f"  VC {k}. {vc.desc}{where}:")
            print("    из:")
            for c in top_conjuncts(prem):
                print(f"      {to_source(c)}")
            print("    доказать:")
            for c in top_conjuncts(conc):
                print(f"      {to_source(c)}")
            print()
    return 0


def cmd_smt(args):
    module, sema = load(args.file)
    print("; SMT-LIB2, сгенерировано компилятором Funny (бонус VC/wp)")
    print("; unsat => условие корректности верно; sat => контрпример")
    for f, vcs in _each_function_vcs(sema):
        var_types = dict(f.sema_env)
        pcs = []
        for vc in vcs:
            pcs.append((simplify(vc.premise), simplify(vc.conclusion),
                        vc.desc, vc.loc))
        print(emit_smtlib(f.name, f.params, pcs, var_types))
    print("(exit)")
    return 0


def cmd_verify(args):
    module, sema = load(args.file)
    if not HAVE_Z3:
        print("Z3 не установлен (pip install z3-solver); доступно: vc, smt")
        return 2
    ok_all = True
    for f, vcs in _each_function_vcs(sema):
        var_types = dict(f.sema_env)
        print(f"функция {f.name} (строка {f.loc[0]}):")
        bad = 0
        for k, vc in enumerate(vcs, 1):
            prem = simplify(vc.premise)
            conc = simplify(vc.conclusion)
            status, cex, info = check_vc(prem, conc, var_types, args.timeout)
            if status == "valid":
                mark = "ВЕРНО (unsat)"
            elif status == "invalid":
                mark = "НЕВЕРНО (sat)"
                bad += 1
            else:
                mark = "НЕИЗВЕСТНО"
                bad += 1
            where = f" (строка {vc.loc[0]})" if vc.loc else ""
            print(f"  VC {k}. {vc.desc}{where}: {mark}")
            if status == "invalid" and cex:
                vals = ", ".join(f"{n}={v}" for n, v in cex.items())
                print(f"        контрпример (значения в точке условия): {vals}")
            if info:
                print(f"        решатель: {info}")
        if bad == 0:
            print(f"  итог: {f.name} — контракты доказаны ({len(vcs)} условий)")
        else:
            ok_all = False
            print(f"  итог: {f.name} — отвергнуто условий: {bad} из {len(vcs)}")
            print("  подсказка: обычно нужно усилить инвариант или предусловие")
    return 0 if ok_all else 1


def cmd_check(args):
    d = Path(args.file)
    files = sorted(d.rglob("*.funny"))
    if not files:
        print(f"в {d} нет .funny файлов")
        return 2
    print(f"{'файл':60} {'статус':12} детали")
    n_ok = n_fail = n_err = 0
    for path in files:
        rel = str(path)
        try:
            module, sema = load(str(path))
        except FunnyError as e:
            print(f"{rel:60} {'ошибка':12} {e}")
            n_err += 1
            continue
        if not HAVE_Z3:
            print(f"{rel:60} {'без z3':12} установите z3-solver")
            continue
        verdicts = []
        for f, vcs in _each_function_vcs(sema):
            var_types = dict(f.sema_env)
            for k, vc in enumerate(vcs, 1):
                status, cex, info = check_vc(
                    simplify(vc.premise), simplify(vc.conclusion),
                    var_types, args.timeout)
                verdicts.append(f"{f.name}#VC{k}:{'OK' if status == 'valid' else status.upper()}")
        all_ok = all(v.endswith(":OK") for v in verdicts)
        if all_ok:
            print(f"{rel:60} {'пройдено':12}")
            n_ok += 1
        else:
            print(f"{rel:60} {'отвергнуто':12} {', '.join(v for v in verdicts if not v.endswith(':OK'))}")
            n_fail += 1
    print(f"\nитого: пройдено {n_ok}, отвергнуто {n_fail}, ошибок загрузки {n_err}")
    return 0 if n_fail == 0 and n_err == 0 else 1


# ---------- точка входа ----------

def main(argv=None):
    ap = argparse.ArgumentParser(
        prog="funny",
        description="Компилятор Funny -> JVM байт-код + VC/wp + SMT (бонус)")
    sub = ap.add_subparsers(dest="command", required=True)

    def add(name, help_text, need_func=False):
        p = sub.add_parser(name, help=help_text)
        p.add_argument("file", help=".funny файл")
        if need_func:
            p.add_argument("func", help="имя функции")
            p.add_argument("call_args", nargs="*",
                           help="аргументы: целые или [1,2,3]")
        return p

    add("tokens", "список токенов")
    add("ast", "AST после семантического анализа")
    add("interp", "исполнение эталонным интерпретатором", True)
    add("tac", "трёхадресный код")
    add("cfg", "CFG по базовым блокам")
    add("opt", "TAC после локальных оптимизаций")
    add("compile", "сгенерировать .class").add_argument("-o", default=None)
    p = add("run", "скомпилировать и запустить через java", True)
    p.add_argument("--jar", default=None, help="путь к funny-runtime.jar")
    add("vc", "печать условий корректности (wp)")
    add("smt", "экспорт SMT-LIB2")
    p = add("verify", "проверка VC через Z3")
    p.add_argument("--timeout", type=int, default=30000)
    p = add("check", "массовая проверка каталога")
    p.add_argument("--timeout", type=int, default=30000)

    args = ap.parse_args(argv)
    handlers = {
        "tokens": cmd_tokens, "ast": cmd_ast, "interp": cmd_interp,
        "tac": cmd_tac, "cfg": cmd_cfg, "opt": cmd_opt,
        "compile": cmd_compile, "run": cmd_run,
        "vc": cmd_vc, "smt": cmd_smt, "verify": cmd_verify, "check": cmd_check,
    }
    try:
        return handlers[args.command](args)
    except FunnyError as e:
        print(f"ошибка: {e}", file=sys.stderr)
        return 2
    except FunnyRuntimeError as e:
        print(f"RuntimeException: {e}", file=sys.stderr)
        return 3
    except SmtError as e:
        print(f"smt: {e}", file=sys.stderr)
        return 2
