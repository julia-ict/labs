"""Семантический анализ Funny: имена, типы, области видимости контрактов.

Ключевые правила (funny.ru.md):
  * параметры (включая массивы) — только чтение;
  * локальные переменные могут опускать тип — он выводится из первого
    присваивания; контекст задаёт ожидания (арифметика/индексы — int,
    length/arrayAccess — int[], вызовы — объявленные типы);
  * области видимости предикатов: requires — параметры; ensures —
    параметры и возвраты; invariant/assert/assume — параметры, возвраты,
    локальные;
  * гарантируется: ensures по умолчанию false, requires — true,
    инвариант цикла — true;
  * многозначный вызов допустим только в присваивании кортежа;
  * условия if/while — без кванторов и формул.
"""

from __future__ import annotations

from . import ast as A
from .errors import SemanticError

_SCOPES = {
    "requires": ("param",),
    "ensures": ("param", "return"),
    "invariant": ("param", "return", "local", "uses"),
    "assert": ("param", "return", "local", "uses"),
    "assume": ("param", "return", "local", "uses"),
}


class Sema:
    def __init__(self, module: A.Module):
        self.module = module
        self.funcs = {}      # имя -> FuncDef
        self.formulas = {}   # имя -> FormulaDef

    # ---------- запуск ----------
    def run(self) -> "Sema":
        for item in self.module.items:
            if item.name in self.funcs or item.name in self.formulas:
                raise SemanticError(f"имя '{item.name}' уже определено в модуле", item.loc)
            if isinstance(item, A.FormulaDef):
                for n, t in item.params:
                    if t not in ("int", "int[]"):
                        raise SemanticError(f"недопустимый тип параметра формулы: {t}", item.loc)
                self.formulas[item.name] = item
            else:
                self.funcs[item.name] = item
        for f in self.funcs.values():
            self._check_func(f)
        for f in self.formulas.values():
            self._check_formula(f)
        return self

    # ---------- формулы ----------
    def _check_formula(self, f: A.FormulaDef):
        env = {n: t for n, t in f.params}
        self._pred(f.body, env, {n: "param" for n, _ in f.params}, "formula", set())

    # ---------- функции ----------
    def _check_func(self, f: A.FuncDef):
        env, kinds = {}, {}
        for n, t in f.params:
            if t not in ("int", "int[]"):
                raise SemanticError(f"недопустимый тип параметра: {t}", f.loc)
            env[n], kinds[n] = t, "param"
        for n, t in f.returns:
            if n in env:
                raise SemanticError(f"имя '{n}' уже использовано (параметр/возврат/uses)", f.loc)
            env[n], kinds[n] = t, "return"
        for n, t in f.uses:
            if n in env:
                raise SemanticError(f"имя '{n}' уже использовано (параметр/возврат/uses)", f.loc)
            env[n] = t
            kinds[n] = "uses"
        if f.requires is not None:
            self._pred(f.requires, env, kinds, "requires", set())
        else:
            f.requires = A.BoolLit(True)
        if f.ensures is not None:
            self._pred(f.ensures, env, kinds, "ensures", set())
        else:
            f.ensures = A.BoolLit(False)   # по умолчанию false (спецификация)
        self._stmt(f.body, env, kinds)
        for n, t in env.items():
            if t is None:
                raise SemanticError(
                    f"не удалось вывести тип переменной '{n}' (нет ни аннотации, "
                    "ни определяющего присваивания)", f.loc)
        f.sema_env = env      # имя -> 'int' | 'int[]' (включая параметры)
        f.sema_kinds = kinds  # имя -> param | return | uses | local

    # ---------- инструкции ----------
    def _stmt(self, s, env, kinds):
        if isinstance(s, A.Block):
            for st in s.stmts:
                self._stmt(st, env, kinds)
        elif isinstance(s, A.ScalarAssign):
            self._assign_scalar(s, env, kinds)
        elif isinstance(s, A.ArrayAssign):
            self._assign_array(s, env, kinds)
        elif isinstance(s, A.TupleAssign):
            self._assign_tuple(s, env, kinds)
        elif isinstance(s, A.If):
            self._cond(s.cond, env, kinds)
            self._stmt(s.then_body, env, kinds)
            if s.else_body is not None:
                self._stmt(s.else_body, env, kinds)
        elif isinstance(s, A.While):
            self._cond(s.cond, env, kinds)
            if s.invariant is not None:
                self._pred(s.invariant, env, kinds, "invariant", set())
            self._stmt(s.body, env, kinds)
        elif isinstance(s, (A.Assert, A.Assume)):
            scope = "assert" if isinstance(s, A.Assert) else "assume"
            self._pred(s.pred, env, kinds, scope, set())
        else:
            raise SemanticError("неизвестная инструкция", getattr(s, "loc", None))

    def _declare(self, name, loc, env, kinds) -> None:
        """Автообъявление локальной при присваивании (или ошибка для параметра)."""
        if name in env:
            if kinds[name] == "param":
                raise SemanticError(
                    f"параметр '{name}' доступен только для чтения", loc)
            return
        env[name] = None
        kinds[name] = "local"

    def _assign_scalar(self, s: A.ScalarAssign, env, kinds):
        self._declare(s.name, s.loc, env, kinds)
        expected = env[s.name]
        t = self._expr(s.expr, env, kinds, expected)
        if env[s.name] is None:
            env[s.name] = t
        elif env[s.name] != t:
            raise SemanticError(
                f"переменная '{s.name}' имеет тип {env[s.name]}, "
                f"а выражение — {t}", s.loc)

    def _assign_array(self, s: A.ArrayAssign, env, kinds):
        # обессахаривание: a[i] = v  ==>  a = set(a, i, v); фиксирует типы
        self._declare(s.name, s.loc, env, kinds)
        if env[s.name] is None:
            env[s.name] = "int[]"
        if env[s.name] != "int[]":
            raise SemanticError(
                f"'{s.name}' имеет тип {env[s.name]}, обновление элемента "
                "допустимо только для int[]", s.loc)
        t_idx = self._expr(s.idx, env, kinds, "int")
        if t_idx != "int":
            raise SemanticError(f"индекс должен быть int, получен {t_idx}", s.idx.loc)
        t_val = self._expr(s.expr, env, kinds, "int")
        if t_val != "int":
            raise SemanticError(f"значение элемента должно быть int, получено {t_val}", s.expr.loc)

    def _assign_tuple(self, s: A.TupleAssign, env, kinds):
        if s.callee not in self.funcs:
            if s.callee in self.formulas:
                raise SemanticError(f"'{s.callee}' — формула, её нельзя вызывать в теле функции", s.loc)
            raise SemanticError(f"неизвестная функция '{s.callee}'", s.loc)
        f = self.funcs[s.callee]
        if len(s.args) != len(f.params):
            raise SemanticError(
                f"функция '{s.callee}' ожидает {len(f.params)} аргументов, передано {len(s.args)}", s.loc)
        ret_types = [t for _, t in f.returns]
        if len(s.names) != len(ret_types):
            raise SemanticError(
                f"слева {len(s.names)} переменных, функция '{s.callee}' "
                f"возвращает {len(ret_types)} значений", s.loc)
        for a, (pname, ptype) in zip(s.args, f.params):
            t = self._expr(a, env, kinds, ptype)
            if t != ptype:
                raise SemanticError(
                    f"аргумент '{pname}' функции '{s.callee}': ожидался {ptype}, получен {t}",
                    a.loc)
        for name, rt in zip(s.names, ret_types):
            self._declare(name, s.loc, env, kinds)
            if env[name] is None:
                env[name] = rt
            elif env[name] != rt:
                raise SemanticError(
                    f"переменная '{name}' имеет тип {env[name]}, "
                    f"а возвращаемое значение — {rt}", s.loc)

    # ---------- условия if/while (без кванторов и формул) ----------
    def _cond(self, e, env, kinds):
        if isinstance(e, A.Quant):
            raise SemanticError("кванторы не допускаются в условиях if/while", e.loc)
        if isinstance(e, A.Call):
            if e.name in self.formulas:
                raise SemanticError(
                    f"формула '{e.name}' не допускается в условиях if/while "
                    "(только в предикатах)", e.loc)
            raise SemanticError(
                f"вызов '{e.name}' в условии не является логическим значением", e.loc)
        if isinstance(e, (A.Var, A.Num, A.Length)):
            raise SemanticError("условие должно быть логическим выражением", e.loc)
        if isinstance(e, A.BoolLit):
            return
        if isinstance(e, A.Not):
            self._cond(e.arg, env, kinds)
            return
        if isinstance(e, (A.And, A.Or, A.Imp)):
            self._cond(e.left, env, kinds)
            self._cond(e.right, env, kinds)
            return
        if isinstance(e, A.Cmp):
            tl = self._expr(e.left, env, kinds, "int")
            tr = self._expr(e.right, env, kinds, "int")
            if tl != "int" or tr != "int":
                raise SemanticError("операнды сравнения должны быть int", e.loc)
            return
        raise SemanticError("недопустимое условие", getattr(e, "loc", None))

    # ---------- предикаты ----------
    def _pred(self, e, env, kinds, scope: str, bound):
        allowed = _SCOPES.get(scope, ("param", "return", "local", "uses"))
        if isinstance(e, A.BoolLit):
            return
        if isinstance(e, A.Not):
            self._pred(e.arg, env, kinds, scope, bound)
            return
        if isinstance(e, (A.And, A.Or, A.Imp)):
            self._pred(e.left, env, kinds, scope, bound)
            self._pred(e.right, env, kinds, scope, bound)
            return
        if isinstance(e, A.Cmp):
            tl = self._expr(e.left, env, kinds, "int", bound)
            tr = self._expr(e.right, env, kinds, "int", bound)
            if tl != "int" or tr != "int":
                raise SemanticError("операнды сравнения должны быть int", e.loc)
            return
        if isinstance(e, A.Quant):
            if e.vtype != "int":
                raise SemanticError(
                    "квантор допускается только по переменной типа int", e.loc)
            # затенение связанной переменной допускается (пример reverse.funny
            # из курса использует два одноимённых j); подстановка в wp —
            # с защитой от захвата (альфа-переименование)
            self._pred(e.body, env, kinds, scope, bound | {e.var})
            return
        if isinstance(e, A.Call):
            if e.name in self.formulas:
                f = self.formulas[e.name]
                if len(e.args) != len(f.params):
                    raise SemanticError(
                        f"формула '{e.name}' ожидает {len(f.params)} аргументов, "
                        f"передано {len(e.args)}", e.loc)
                for a, (pname, ptype) in zip(e.args, f.params):
                    t = self._expr(a, env, kinds, ptype, bound)
                    if t != ptype:
                        raise SemanticError(
                            f"аргумент '{pname}' формулы '{e.name}': ожидался {ptype}, получен {t}",
                            a.loc)
                return
            if e.name in self.funcs:
                raise SemanticError(
                    f"'{e.name}' — функция с типом int; в предикате допустимы "
                    "только формулы (вызов функции возможен внутри сравнения)", e.loc)
            raise SemanticError(f"неизвестная формула '{e.name}'", e.loc)
        if isinstance(e, A.Var):
            if e.name in bound:
                return
            if e.name not in env:
                raise SemanticError(f"неизвестный идентификатор '{e.name}'", e.loc)
            if kinds.get(e.name) not in allowed:
                raise SemanticError(
                    f"в '{scope}' недоступна переменная '{e.name}' "
                    f"(разрешены: {', '.join(allowed)})", e.loc)
            raise SemanticError(
                f"'{e.name}' имеет тип {env[e.name]} и не является логическим значением", e.loc)
        if isinstance(e, (A.Num, A.Length, A.Select, A.UnOp, A.BinOp)):
            raise SemanticError("выражение не является логическим значением (нужно сравнение)", e.loc)
        raise SemanticError("недопустимый предикат", getattr(e, "loc", None))

    # ---------- int-выражения ----------
    def _expr(self, e, env, kinds, expected, bound=frozenset()):
        """Выводит тип int-выражения ('int' | 'int[]') с учётом ожидаемого типа."""
        if isinstance(e, A.Num):
            return "int"
        if isinstance(e, A.Var):
            if e.name in bound:
                return "int" if expected in (None, "int") else expected
            if e.name not in env:
                raise SemanticError(f"неизвестный идентификатор '{e.name}'", e.loc)
            t = env[e.name]
            if t is not None:
                return t
            if expected is not None:
                return expected      # контекст выводит тип (не фиксируем)
            raise SemanticError(
                f"не удалось вывести тип '{e.name}' (нет контекста)", e.loc)
        if isinstance(e, A.Length):
            t = self._expr(e.arg, env, kinds, "int[]", bound)
            if t != "int[]":
                raise SemanticError(
                    f"length() применяется к int[], а не к {t}", e.loc)
            return "int"
        if isinstance(e, A.Select):
            if e.name in bound:
                raise SemanticError(
                    f"переменная квантора '{e.name}' не может быть массивом", e.loc)
            if e.name not in env:
                raise SemanticError(f"неизвестный идентификатор '{e.name}'", e.loc)
            t = env[e.name]
            if t is None:
                t = "int[]"          # контекст индексации фиксирует тип массива
            if t != "int[]":
                raise SemanticError(
                    f"индексация допустима только для int[], '{e.name}' имеет тип {t}", e.loc)
            ti = self._expr(e.idx, env, kinds, "int", bound)
            if ti != "int":
                raise SemanticError(f"индекс должен быть int, получен {ti}", e.idx.loc)
            return "int"
        if isinstance(e, A.UnOp):
            t = self._expr(e.arg, env, kinds, "int", bound)
            if t != "int":
                raise SemanticError("унарный минус применяется к int", e.loc)
            return "int"
        if isinstance(e, A.BinOp):
            tl = self._expr(e.left, env, kinds, "int", bound)
            tr = self._expr(e.right, env, kinds, "int", bound)
            if tl != "int" or tr != "int":
                raise SemanticError(
                    f"арифметика определена для int (получены {tl} и {tr})", e.loc)
            return "int"
        if isinstance(e, A.Call):
            if e.name in self.formulas:
                raise SemanticError(
                    f"формула '{e.name}' не может использоваться в int-выражении", e.loc)
            if e.name not in self.funcs:
                raise SemanticError(f"неизвестная функция '{e.name}'", e.loc)
            f = self.funcs[e.name]
            if len(e.args) != len(f.params):
                raise SemanticError(
                    f"функция '{e.name}' ожидает {len(f.params)} аргументов, "
                    f"передано {len(e.args)}", e.loc)
            for a, (pname, ptype) in zip(e.args, f.params):
                t = self._expr(a, env, kinds, ptype, bound)
                if t != ptype:
                    raise SemanticError(
                        f"аргумент '{pname}' функции '{e.name}': ожидался {ptype}, получен {t}",
                        a.loc)
            rets = [t for _, t in f.returns]
            if len(rets) != 1:
                raise SemanticError(
                    f"функция '{e.name}' возвращает {len(rets)} значений — "
                    "такой вызов недопустим внутри выражения (только в присваивании кортежа)",
                    e.loc)
            return rets[0]
        if isinstance(e, (A.BoolLit, A.Not, A.And, A.Or, A.Imp, A.Cmp, A.Quant)):
            raise SemanticError(
                "логическое выражение в арифметическом контексте", e.loc)
        raise SemanticError("неизвестное выражение", getattr(e, "loc", None))


def analyze(module: A.Module) -> Sema:
    return Sema(module).run()
