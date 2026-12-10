"""Полный набор тестов проекта (pytest-совместимо, но запускается и без pytest).

    python tests/test_suite.py           — прямой запуск (Windows: python/py)
    python3 tests/test_suite.py          — Linux/macOS
    python -m pytest tests/test_suite.py -q — через pytest

Проверяются:
  * негативные примеры step01-14 (все должны давать ошибку компиляции);
  * позитивные примеры: семантика + эталонный интерпретатор;
  * байт-код: запуск через java с funny-runtime.jar и сверка с интерпретатором;
  * исключения времени исполнения (деление на ноль, границы массива);
  * бонус VC/SMT: статусы условий через Z3;
  * эталонные дампы (токены/AST/TAC/CFG).
"""

import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from funny.cli import load, parse_args_list, result_to_string
from funny.codegen import build_driver, compile_module
from funny.errors import FunnyError, FunnyRuntimeError
from funny.interp import Interp
from funny.sema import analyze
from funny.parser import parse_source
from funny.smt import HAVE_Z3
from funny.vcgen import function_vcs, simplify

EX = ROOT / "examples"
EXTRA = ROOT / "tests" / "extra"
JAR = ROOT / "runtime_jar" / "funny-runtime.jar"
# shutil.which — кросс-платформенно (на Windows команды `which` нет)
HAVE_JAVA = JAR.exists() and shutil.which("java") is not None

# (файл, функция, аргументы) — ожидаемый результат берётся из интерпретатора
RUN_CASES = [
    ("examples/step01/good_basic.funny", "main", []),
    ("examples/step01/good_parentheses.funny", "main", []),
    ("examples/step01/good_precedence.funny", "main", []),
    ("examples/step01/good_unary.funny", "main", []),
    ("examples/step02/good_calls_single.funny", "main", []),
    ("examples/step02/good_nested_calls.funny", "main", []),
    ("examples/step03/good_chain_multi.funny", "main", []),
    ("examples/step03/good_multi_return.funny", "main", []),
    ("examples/step04/good_if_basic.funny", "abs", ["-5"]),
    ("examples/step04/good_nested_if.funny", "choose", ["3", "2"]),
    ("examples/step05/good_while_basic.funny", "sum", ["4"]),
    ("examples/step06/good_array_head.funny", "head", ["[7,8]"]),
    ("examples/step06/good_arrays_read_copy.funny", "head", ["[9]"]),
    ("examples/step07/good_array_update_nested.funny", "setdiag", ["[0,0]"]),
    ("examples/step07/good_array_update_sugar.funny", "setfirst", ["[5,6]"]),
    ("examples/step07/growarray.funny", "growarray", []),
    ("examples/step08/good_length_bounds.funny", "getlast", ["[3,4,9]"]),
    ("examples/step08/good_length_sum.funny", "sum2", ["[1,2,3]"]),
    ("examples/step09/good_requires_ensures.funny", "incpos", ["4"]),
    ("examples/step10/good_invariant_sum.funny", "sum", ["4"]),
    ("examples/step11/good_assert_assume.funny", "safe_div", ["7", "2"]),
    ("examples/step12/good_formulas_sorted.funny", "check_sorted", ["[1,2,3]"]),
    ("examples/step13/good_recursion_fact.funny", "fact", ["5"]),
    ("examples/step13/good_recursion_fact.funny", "fact", ["0"]),
    ("examples/step14/good_minmax_normalize.funny", "normalize", ["[3,1,2]"]),
    ("examples/step14/reverse.funny", "main", ["[1,2,3]", "3"]),
    ("examples/step14/sqrt.funny", "main", ["0"]),
    ("examples/step14/sqrt.funny", "main", ["9"]),
    ("examples/step14/sqrt.funny", "main", ["10"]),
    ("examples/step14/sqrt.funny", "main", ["16"]),
    ("examples/step14/sqrt.funny", "main", ["17"]),
    ("examples/step14/sqrt.funny", "main", ["24"]),
]

# пример, противоречащий спецификации (запись в параметр) — см. README
SPEC_CONFLICT = "examples/step05/good_while_nested.funny"


def _interp(fname, func, args):
    module, sema = load(str(ROOT / fname))
    f = sema.funcs[func]
    specs = parse_args_list(args, f, "test")
    res = Interp(sema).call(func, [v for _, v in specs])
    return result_to_string(res)


def _jvm(fname, func, args):
    module, sema = load(str(ROOT / fname))
    f = sema.funcs[func]
    specs = parse_args_list(args, f, "test")
    stem = Path(fname).stem
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        (tmp / f"{stem}.class").write_bytes(compile_module(sema, stem))
        (tmp / "FunnyMain.class").write_bytes(build_driver("FunnyMain", stem, f, specs))
        proc = subprocess.run(
            ["java", "-cp", f"{tmp}{os.pathsep}{JAR}", "FunnyMain"],
            capture_output=True, text=True, timeout=30)
    return proc


# ---------- негативные примеры ----------

def test_bad_examples_rejected():
    bad = sorted(EX.glob("step*/bad_*.funny"))
    assert len(bad) >= 15, "не найдены негативные примеры"
    for path in bad:
        try:
            load(str(path))
        except FunnyError as e:
            assert e.loc is not None, f"{path}: ошибка без позиции: {e}"
        else:
            raise AssertionError(f"{path} должен давать ошибку компиляции")


def test_spec_conflict_param_write():
    """good_while_nested записывает в параметр — по спецификации это ошибка."""
    try:
        load(str(ROOT / SPEC_CONFLICT))
    except FunnyError:
        pass
    else:
        raise AssertionError("запись в параметр должна отвергаться (funny.ru.md)")


# ---------- позитивные примеры: семантика и интерпретатор ----------

def test_good_examples_parse_and_interp():
    for fname, func, args in RUN_CASES:
        expected = _interp(fname, func, args)  # бросит исключение при проблеме
        assert isinstance(expected, str)


def test_interp_values():
    cases = {
        ("examples/step01/good_basic.funny", "main"): "7",
        ("examples/step01/good_parentheses.funny", "main"): "-3",
        ("examples/step03/good_multi_return.funny", "main"): "1",
        ("examples/step04/good_if_basic.funny", "abs"): "5",
        ("examples/step07/growarray.funny", "growarray"): "[42, 0, 0, 17]",
        ("examples/step13/good_recursion_fact.funny", "fact"): "120",
        ("examples/step14/reverse.funny", "main"): "[3, 2, 1]",
        ("examples/step14/sqrt.funny", "main"): "4",
    }
    for (fname, func), want in cases.items():
        args = {
            ("examples/step14/reverse.funny", "main"): ["[1,2,3]", "3"],
            ("examples/step04/good_if_basic.funny", "abs"): ["-5"],
            ("examples/step14/sqrt.funny", "main"): ["17"],
            ("examples/step13/good_recursion_fact.funny", "fact"): ["5"],
        }.get((fname, func), [])
        assert _interp(fname, func, args) == want, fname


# ---------- байт-код JVM ----------

def test_jvm_matches_interp():
    if not HAVE_JAVA:
        print("  [skip] java или funny-runtime.jar недоступны")
        return
    for fname, func, args in RUN_CASES:
        expected = _interp(fname, func, args)
        proc = _jvm(fname, func, args)
        assert proc.returncode == 0, \
            f"{fname} {func}{args}: JVM завершилась с ошибкой:\n{proc.stderr[-500:]}"
        assert proc.stdout.strip() == expected, \
            f"{fname} {func}{args}: JVM {proc.stdout.strip()!r} != интерпретатор {expected!r}"


def test_jvm_runtime_exceptions():
    if not HAVE_JAVA:
        print("  [skip] java недоступна")
        return
    cases = {
        "tests/extra/div0.funny": "ArithmeticException",
        "tests/extra/bounds_read.funny": "ArrayIndexOutOfBoundsException",
        "tests/extra/negindex.funny": "ArrayIndexOutOfBoundsException",
    }
    for fname, exc in cases.items():
        proc = _jvm(fname, "main", [])
        assert proc.returncode != 0, f"{fname}: ожидалось исключение"
        assert exc in proc.stderr, f"{fname}: в stderr нет {exc}"


def test_interp_runtime_exceptions():
    for fname in ("tests/extra/div0.funny", "tests/extra/bounds_read.funny",
                  "tests/extra/negindex.funny"):
        try:
            _interp(fname, "main", [])
        except FunnyRuntimeError:
            pass
        else:
            raise AssertionError(f"{fname}: ожидалось исключение исполнения")


# ---------- бонус VC/SMT ----------

def _statuses(fname, func):
    module, sema = load(str(ROOT / fname))
    f = sema.funcs[func]
    from funny.smt import check_vc
    out = []
    for vc in function_vcs(sema, f):
        status, _, _ = check_vc(simplify(vc.premise), simplify(vc.conclusion),
                                dict(f.sema_env))
        out.append(status)
    return out


def test_vc_incpos_proven():
    if not HAVE_Z3:
        print("  [skip] z3 не установлен")
        return
    assert _statuses("examples/step09/good_requires_ensures.funny", "incpos") == ["valid"]


def test_vc_sqrt_finds_gap():
    """sqrt.funny: инвариант не исключает x<0 — корневое/сохранение верны,
    выход — неверно (контрпример)."""
    if not HAVE_Z3:
        print("  [skip] z3 не установлен")
        return
    st = _statuses("examples/step14/sqrt.funny", "main")
    assert st == ["valid", "valid", "invalid"], st


def test_vc_sqrt_fixed_proven():
    if not HAVE_Z3:
        print("  [skip] z3 не установлен")
        return
    assert _statuses("tests/extra/sqrt_fixed.funny", "main") == ["valid"] * 3


def test_vc_reverse_fixed_proven():
    if not HAVE_Z3:
        print("  [skip] z3 не установлен")
        return
    assert _statuses("tests/extra/reverse_fixed.funny", "main") == ["valid"] * 3


def test_vc_broken_reverse_rejected():
    if not HAVE_Z3:
        print("  [skip] z3 не установлен")
        return
    st = _statuses("tests/extra/broken_reverse.funny", "main")
    assert "invalid" in st


# ---------- эталонные дампы ----------

def test_golden_dumps():
    import io
    from contextlib import redirect_stdout
    import importlib
    cli = importlib.import_module("funny.cli")
    goldens = [
        ("tokens", "tests/golden/tokens_good_basic.txt",
         "examples/step01/good_basic.funny"),
        ("ast", "tests/golden/ast_good_multi_return.txt",
         "examples/step03/good_multi_return.funny"),
        ("tac", "tests/golden/tac_good_while_basic.txt",
         "examples/step05/good_while_basic.funny"),
        ("opt", "tests/golden/opt_good_basic.txt",
         "examples/step01/good_basic.funny"),
        ("cfg", "tests/golden/cfg_good_while_basic.txt",
         "examples/step05/good_while_basic.funny"),
    ]
    for cmd, golden, target in goldens:
        want = (ROOT / golden).read_text(encoding="utf-8")
        buf = io.StringIO()
        args = type("A", (), {"command": cmd, "file": str(ROOT / target)})()
        with redirect_stdout(buf):
            getattr(cli, f"cmd_{cmd}")(args)
        assert buf.getvalue() == want, f"эталон разошёлся: {golden}"


def main() -> int:
    tests = [v for k, v in sorted(globals().items()) if k.startswith("test_")]
    failed = 0
    for t in tests:
        name = t.__name__
        try:
            t()
            print(f"OK      {name}")
        except AssertionError as e:
            failed += 1
            print(f"FAIL    {name}: {e}")
        except Exception as e:  # noqa: BLE001
            failed += 1
            print(f"ERROR   {name}: {type(e).__name__}: {e}")
    print(f"\nитого: {len(tests) - failed}/{len(tests)} тестов пройдено")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
