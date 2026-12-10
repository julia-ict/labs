"""Экспорт условий корректности в SMT-LIB2 и проверка через Z3.

Моделирование:
  * int -> Int (математические целые, как в спецификации логики);
  * int[] -> (Array Int Int); length -> неинтерпретированная len;
  * set(a, i, v) -> (store a i v); a[i] -> (select a i);
  * a / b -> (div a b) — евклидово деление SMT-LIB (в примерах курса
    делитель положителен, расхождение с усечением JVM возможно только
    для отрицательных делимых — зафиксировано в README);
  * вызовы функций Funny -> неинтерпретированные f$retK.

Проверка VC: запрос (assert (not (=> premise conclusion))); unsat => VC
верно, sat => VC неверно (модель = контрпример).
"""

from __future__ import annotations

from . import ast as A
from .vcgen import SelectV, StoreV, UFV

try:
    import z3
    HAVE_Z3 = True
except Exception:      # pragma: no cover
    HAVE_Z3 = False

ARR_SORT = "(Array Int Int)"


class SmtError(Exception):
    pass


# ---------- сбор сигнатур UF и определение необходимости len ----------

def _walk(e):
    yield e
    if isinstance(e, (A.Not, A.Length)):
        yield from _walk(e.arg)
    elif isinstance(e, (A.And, A.Or, A.Imp, A.Cmp)):
        yield from _walk(e.left)
        yield from _walk(e.right)
    elif isinstance(e, A.Select):
        yield from _walk(e.idx)
    elif isinstance(e, A.BinOp):
        yield from _walk(e.left)
        yield from _walk(e.right)
    elif isinstance(e, A.UnOp):
        yield from _walk(e.arg)
    elif isinstance(e, SelectV):
        yield from _walk(e.base)
        yield from _walk(e.idx)
    elif isinstance(e, A.Quant):
        yield from _walk(e.body)
    elif isinstance(e, StoreV):
        yield from _walk(e.arr)
        yield from _walk(e.idx)
        yield from _walk(e.val)
    elif isinstance(e, UFV):
        for a in e.args:
            yield from _walk(a)


def collect_uf(exprs):
    """UFV -> {name: (rettype, [типы аргументов])}; нужен ли len."""
    ufs = {}
    need_len = [False]

    for root in exprs:
        for e in _walk(root):
            if isinstance(e, UFV):
                if e.name not in ufs:
                    ufs[e.name] = e
            if isinstance(e, A.Length):
                need_len[0] = True
    return ufs, need_len[0]


# ---------- перевод в термы z3 ----------

class ToZ3:
    def __init__(self, var_types: dict, ufs: dict, need_len: bool):
        self.var_types = var_types          # имя -> 'int' | 'int[]'
        self.consts = {}
        self.ufs = ufs                      # name -> UFV (образец)
        self.uf_consts = {}
        self.len_fn = None
        if need_len and HAVE_Z3:
            arr = z3.ArraySort(z3.IntSort(), z3.IntSort())
            self.len_fn = z3.Function("len", arr, z3.IntSort())
        self.binder_counter = 0

    def prog_const(self, name):
        if name not in self.consts:
            t = self.var_types[name]
            if t == "int":
                c = z3.Int(name)
            elif t == "int[]":
                c = z3.Array(name, z3.IntSort(), z3.IntSort())
            else:
                raise SmtError(f"неизвестный тип переменной '{name}': {t}")
            self.consts[name] = c
        return self.consts[name]

    def uf_const(self, name):
        if name not in self.uf_consts:
            u = self.ufs[name]
            sorts = []
            for a in u.args:
                sorts.append(self.sort_of(a))
            if u.rettype == "int":
                ret = z3.IntSort()
            else:
                ret = z3.ArraySort(z3.IntSort(), z3.IntSort())
            self.uf_consts[name] = z3.Function(name, *sorts, ret)
        return self.uf_consts[name]

    def sort_of(self, e):
        if isinstance(e, StoreV):
            return z3.ArraySort(z3.IntSort(), z3.IntSort())
        if isinstance(e, UFV):
            return z3.IntSort() if e.rettype == "int" else z3.ArraySort(z3.IntSort(), z3.IntSort())
        if isinstance(e, (A.Num, A.Length)):
            return z3.IntSort()
        if isinstance(e, A.Var):
            # тип программной переменной или связанной
            if e.name in self.var_types:
                t = self.var_types[e.name]
                return z3.IntSort() if t == "int" else z3.ArraySort(z3.IntSort(), z3.IntSort())
            return z3.IntSort()      # связанная переменная квантора — int
        return z3.IntSort()

    def tr(self, e, bound):
        if isinstance(e, A.Num):
            return z3.IntVal(e.val)
        if isinstance(e, A.BoolLit):
            return z3.BoolVal(e.val)
        if isinstance(e, A.Var):
            if e.name in bound:
                return bound[e.name]
            return self.prog_const(e.name)
        if isinstance(e, A.Not):
            return z3.Not(self.tr(e.arg, bound))
        if isinstance(e, A.And):
            return z3.And(self.tr(e.left, bound), self.tr(e.right, bound))
        if isinstance(e, A.Or):
            return z3.Or(self.tr(e.left, bound), self.tr(e.right, bound))
        if isinstance(e, A.Imp):
            return z3.Implies(self.tr(e.left, bound), self.tr(e.right, bound))
        if isinstance(e, A.Cmp):
            l = self.tr(e.left, bound)
            r = self.tr(e.right, bound)
            return {"==": l == r, "!=": l != r, "<": l < r,
                    "<=": l <= r, ">": l > r, ">=": l >= r}[e.op]
        if isinstance(e, A.Length):
            return self.len_fn(self.tr(e.arg, bound))
        if isinstance(e, A.BinOp):
            l = self.tr(e.left, bound)
            r = self.tr(e.right, bound)
            if e.op == "+":
                return l + r
            if e.op == "-":
                return l - r
            if e.op == "*":
                return l * r
            if e.op == "/":
                return l / r        # z3: (div l r) — евклидово
            raise SmtError(f"перевод: операция {e.op}")
        if isinstance(e, A.UnOp):
            return -self.tr(e.arg, bound)
        if isinstance(e, A.Select):
            # после развертки формул не встречается (Unfolder -> SelectV);
            # оставлено для устойчивости
            return z3.Select(self.prog_const(e.name), self.tr(e.idx, bound))
        if isinstance(e, SelectV):
            return z3.Select(self.tr(e.base, bound), self.tr(e.idx, bound))
        if isinstance(e, A.Quant):
            self.binder_counter += 1
            v = z3.Int(f"{e.var}!{self.binder_counter}")
            body = self.tr(e.body, {**bound, e.var: v})
            if e.kind == "forall":
                return z3.ForAll([v], body)
            return z3.Exists([v], body)
        if isinstance(e, StoreV):
            arr = self.tr(e.arr, bound)
            return z3.Store(arr, self.tr(e.idx, bound), self.tr(e.val, bound))
        if isinstance(e, UFV):
            fn = self.uf_const(e.name)
            return fn(*[self.tr(a, bound) for a in e.args])
        raise SmtError(f"перевод: неизвестный узел {type(e).__name__}")


def check_vc(premise, conclusion, var_types: dict, timeout_ms: int = 30000):
    """-> (status: 'valid'|'invalid'|'unknown', контрпример|None, причина|None)"""
    if not HAVE_Z3:
        raise SmtError("Z3 не установлен: pip install z3-solver")
    roots = [premise, conclusion]
    ufs, need_len = collect_uf(roots)
    t = ToZ3(var_types, ufs, need_len)
    # Select по store: подстановки уже заменяют Var(name) целиком,
    # поэтому Select всегда ссылается на программную переменную.
    prem = t.tr(premise, {})
    conc = t.tr(conclusion, {})
    goal = z3.Implies(prem, conc)
    s = z3.Solver()
    s.set("timeout", timeout_ms)
    s.add(z3.Not(goal))
    res = s.check()
    if res == z3.unsat:
        return "valid", None, None
    if res == z3.sat:
        model = s.model()
        cex = {}
        for name in var_types:
            c = t.prog_const(name)
            v = model.eval(c, model_completion=True)
            cex[name] = _fmt_value(v)
        return "invalid", cex, None
    return "unknown", None, s.reason_unknown()


def _fmt_value(v) -> str:
    try:
        import z3 as _z
        if isinstance(v, _z.IntNumRef):
            return str(v.as_long())
        if _z.is_true(v):
            return "true"
        if _z.is_false(v):
            return "false"
    except Exception:
        pass
    s = v.sexpr()
    return s if len(s) <= 72 else s[:69] + "..."


# ---------- текстовый SMT-LIB2 (без z3) ----------

class _Sexpr:
    def __init__(self, var_types, ufs, need_len):
        self.var_types = var_types
        self.ufs = ufs
        self.need_len = need_len
        self.counter = 0

    def tr(self, e, bound):
        if isinstance(e, A.Num):
            return str(e.val)
        if isinstance(e, A.BoolLit):
            return "true" if e.val else "false"
        if isinstance(e, A.Var):
            if e.name in bound:
                return bound[e.name]
            return e.name
        if isinstance(e, A.Not):
            return f"(not {self.tr(e.arg, bound)})"
        if isinstance(e, A.And):
            return f"(and {self.tr(e.left, bound)} {self.tr(e.right, bound)})"
        if isinstance(e, A.Or):
            return f"(or {self.tr(e.left, bound)} {self.tr(e.right, bound)})"
        if isinstance(e, A.Imp):
            return f"(=> {self.tr(e.left, bound)} {self.tr(e.right, bound)})"
        if isinstance(e, A.Cmp):
            l, r = self.tr(e.left, bound), self.tr(e.right, bound)
            if e.op == "==":
                return f"(= {l} {r})"
            if e.op == "!=":
                return f"(not (= {l} {r}))"
            return f"({e.op} {l} {r})"
        if isinstance(e, A.Length):
            return f"(len {self.tr(e.arg, bound)})"
        if isinstance(e, A.BinOp):
            l, r = self.tr(e.left, bound), self.tr(e.right, bound)
            opmap = {"+": "+", "-": "-", "*": "*", "/": "div"}
            return f"({opmap[e.op]} {l} {r})"
        if isinstance(e, A.UnOp):
            return f"(- {self.tr(e.arg, bound)})"
        if isinstance(e, A.Select):
            return f"(select {e.name} {self.tr(e.idx, bound)})"
        if isinstance(e, SelectV):
            return f"(select {self.tr(e.base, bound)} {self.tr(e.idx, bound)})"
        if isinstance(e, A.Quant):
            self.counter += 1
            v = f"{e.var}!{self.counter}"
            body = self.tr(e.body, {**bound, e.var: v})
            kw = "forall" if e.kind == "forall" else "exists"
            return f"({kw} (({v} Int)) {body})"
        if isinstance(e, StoreV):
            return f"(store {self.tr(e.arr, bound)} {self.tr(e.idx, bound)} {self.tr(e.val, bound)})"
        if isinstance(e, UFV):
            args = " ".join(self.tr(a, bound) for a in e.args)
            return f"({e.name} {args})".replace(f"({e.name} )", f"({e.name})")
        raise SmtError(f"sexpr: неизвестный узел {type(e).__name__}")


def emit_smtlib(fname, params_desc, vcs_premises_conclusions, var_types):
    """Полный SMT-LIB2 скрипт по всем VC функции."""
    lines = []
    lines.append(f"; ==== функция {fname} ====")
    for name, ty in var_types.items():
        if ty == "int":
            lines.append(f"(declare-fun {name} () Int)")
        else:
            lines.append(f"(declare-fun {name} () {ARR_SORT})")
    roots = []
    for prem, conc in vcs_premises_conclusions:
        roots.extend([prem, conc])
    ufs, need_len = collect_uf(roots)
    if need_len:
        lines.append("; длина массива — неинтерпретированная функция")
        lines.append(f"(declare-fun len ({ARR_SORT}) Int)")
    by_sig = {}
    for name, u in ufs.items():
        sorts = [_sexpr_sort(a, var_types) for a in u.args]
        ret = "Int" if u.rettype == "int" else ARR_SORT
        by_sig.setdefault((tuple(sorts), ret), []).append(name)
    for (sorts, ret), names in by_sig.items():
        sig = " ".join(sorts)
        for name in names:
            lines.append(f"(declare-fun {name} ({sig}) {ret})")
    sx = _Sexpr(var_types, ufs, need_len)
    for k, (prem, conc, desc, loc) in enumerate(vcs_premises_conclusions, 1):
        where = f" (строка {loc[0]})" if loc else ""
        lines.append(f"; VC {k}. {desc}{where}")
        lines.append("; unsat => условие верно; sat => условие неверно")
        lines.append("(push)")
        lines.append(f"(assert (not (=> {sx.tr(prem, {})} {sx.tr(conc, {})})))")
        lines.append("(check-sat)")
        lines.append("(pop)")
    lines.append("")
    return "\n".join(lines)


def _sexpr_sort(e, var_types):
    if isinstance(e, (A.Num, A.Length)):
        return "Int"
    if isinstance(e, A.Var):
        t = var_types.get(e.name, "int")
        return "Int" if t == "int" else ARR_SORT
    if isinstance(e, StoreV):
        return ARR_SORT
    if isinstance(e, UFV):
        return "Int" if e.rettype == "int" else ARR_SORT
    return "Int"
