"""Бонус «VC/wp + SMT»: генерация условий корректности слабейшим предусловием.

Схема (классическая, для программ с аннотированными циклами):
  * корневое условие:  requires -> wp(тело, ensures);  ensures по умолчанию
    false (спецификация Funny), requires — true;
  * для каждого цикла `while (b) invariant I do S done` в контексте
    продолжения W:
        сохранение:  I and b -> wp(S, I)
        выход:       I and not b -> W
  * assert P добавляет P к требуемому предусловию (обязательство в корне),
    assume A даёт предположение A -> wp(остатка, Q);
  * вызовы функций Funny в предикатах -> неинтерпретированные функции
    (частичная корректность: исключения/завершимость не моделируются);
  * формулы (minus и т.п.) разворачиваются подстановкой;
  * a[i] = v (обессахаренное set) -> store — теория массивов SMT-LIB.

Протяжка выполняется справа налево, поэтому W — уже wp всего кода,
следующего за циклом.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Optional

from . import ast as A
from .errors import VcError


# ---------- внутренние узлы VC-формул ----------

@dataclass
class StoreV:
    """Результат set(a, i, v) — теория массивов (store)."""
    arr: object
    idx: object
    val: object


@dataclass
class SelectV:
    """Чтение массива в VC-формуле: база — выражение (Var/StoreV-цепочка).

    Нужно потому, что ast.Select хранит имя переменной строкой, а подстановка
    в wp обязана проникать в базу: m ↦ store(m, i, v) превращает select(m, j)
    в select(store(m, i, v), j)."""
    base: object
    idx: object
    loc: Optional[tuple] = None


@dataclass
class UFV:
    """Неинтерпретированная функция — вызов функции Funny в предикате."""
    name: str          # f$retK
    args: list
    rettype: str       # 'int' | 'int[]'


@dataclass
class VC:
    desc: str
    loc: Optional[tuple]
    premise: object
    conclusion: object


# ---------- развертка формул и функций ----------

class Unfolder:
    def __init__(self, sema):
        self.sema = sema
        self.site = 0

    def expr(self, e, stack=()):
        if isinstance(e, (A.Num, A.BoolLit, A.Var)):
            return e
        if isinstance(e, A.Not):
            return A.Not(self.expr(e.arg, stack), e.loc)
        if isinstance(e, A.And):
            return A.And(self.expr(e.left, stack), self.expr(e.right, stack), e.loc)
        if isinstance(e, A.Or):
            return A.Or(self.expr(e.left, stack), self.expr(e.right, stack), e.loc)
        if isinstance(e, A.Imp):
            return A.Imp(self.expr(e.left, stack), self.expr(e.right, stack), e.loc)
        if isinstance(e, A.Cmp):
            return A.Cmp(e.op, self.expr(e.left, stack), self.expr(e.right, stack), e.loc)
        if isinstance(e, A.Length):
            return A.Length(self.expr(e.arg, stack), e.loc)
        if isinstance(e, A.Select):
            return SelectV(A.Var(e.name), self.expr(e.idx, stack), e.loc)
        if isinstance(e, A.BinOp):
            return A.BinOp(e.op, self.expr(e.left, stack), self.expr(e.right, stack), e.loc)
        if isinstance(e, A.UnOp):
            return A.UnOp(e.op, self.expr(e.arg, stack), e.loc)
        if isinstance(e, A.Quant):
            return A.Quant(e.kind, e.var, e.vtype, self.expr(e.body, stack), e.loc)
        if isinstance(e, A.Call):
            if e.name in self.sema.formulas:
                if e.name in stack:
                    raise VcError(f"рекурсивная формула '{e.name}'", e.loc)
                f = self.sema.formulas[e.name]
                mapping = {p: a for (p, _), a in zip(f.params, e.args)}
                return self.expr(_subst(f.body, mapping), stack + (e.name,))
            if e.name in self.sema.funcs:
                f = self.sema.funcs[e.name]
                rets = [t for _, t in f.returns]
                if len(rets) != 1:
                    raise VcError(
                        f"вызов '{e.name}' с несколькими возвратами недопустим в выражении",
                        e.loc)
                return UFV(f"{e.name}$ret0", [self.expr(a, stack) for a in e.args], rets[0])
            raise VcError(f"неизвестное имя '{e.name}'", e.loc)
        raise VcError(f"недопустимый узел {type(e).__name__} в предикате", getattr(e, "loc", None))

    def stmts(self, stmts):
        out = []
        for s in stmts:
            out.append(self.stmt(s))
        return out

    def stmt(self, s):
        if isinstance(s, A.Block):
            return A.Block(self.stmts(s.stmts), s.loc)
        if isinstance(s, A.ScalarAssign):
            return A.ScalarAssign(s.name, self.expr(s.expr), s.loc)
        if isinstance(s, A.ArrayAssign):
            return A.ArrayAssign(s.name, self.expr(s.idx), self.expr(s.expr), s.loc)
        if isinstance(s, A.TupleAssign):
            return A.TupleAssign(s.names, s.callee, [self.expr(a) for a in s.args], s.loc)
        if isinstance(s, A.If):
            return A.If(self.expr(s.cond), self.stmt(s.then_body),
                        self.stmt(s.else_body) if s.else_body is not None else None, s.loc)
        if isinstance(s, A.While):
            return A.While(self.expr(s.cond),
                           self.expr(s.invariant) if s.invariant is not None else None,
                           self.stmt(s.body), s.loc)
        if isinstance(s, A.Assert):
            return A.Assert(self.expr(s.pred), s.loc)
        if isinstance(s, A.Assume):
            return A.Assume(self.expr(s.pred), s.loc)
        raise VcError(f"инструкция {type(s).__name__} не поддержана в VC", getattr(s, "loc", None))


# ---------- подстановка с защитой от захвата ----------

_fresh_counter = [0]


def _fresh(base: str) -> str:
    _fresh_counter[0] += 1
    return f"{base}%q{_fresh_counter[0]}"


def _subst(e, mapping):
    if isinstance(e, A.Var):
        return mapping.get(e.name, e)
    if isinstance(e, (A.Num, A.BoolLit)):
        return e
    if isinstance(e, A.Not):
        return A.Not(_subst(e.arg, mapping), e.loc)
    if isinstance(e, A.And):
        return A.And(_subst(e.left, mapping), _subst(e.right, mapping), e.loc)
    if isinstance(e, A.Or):
        return A.Or(_subst(e.left, mapping), _subst(e.right, mapping), e.loc)
    if isinstance(e, A.Imp):
        return A.Imp(_subst(e.left, mapping), _subst(e.right, mapping), e.loc)
    if isinstance(e, A.Cmp):
        return A.Cmp(e.op, _subst(e.left, mapping), _subst(e.right, mapping), e.loc)
    if isinstance(e, A.Length):
        return A.Length(_subst(e.arg, mapping), e.loc)
    if isinstance(e, A.BinOp):
        return A.BinOp(e.op, _subst(e.left, mapping), _subst(e.right, mapping), e.loc)
    if isinstance(e, A.UnOp):
        return A.UnOp(e.op, _subst(e.arg, mapping), e.loc)
    if isinstance(e, A.Select):
        return A.Select(e.name, _subst(e.idx, mapping), e.loc)
    if isinstance(e, SelectV):
        return SelectV(_subst(e.base, mapping), _subst(e.idx, mapping))
    if isinstance(e, A.Quant):
        if e.var in mapping:
            # защита от захвата: альфа-переименование
            new_name = _fresh(e.var)
            body = _subst(e.body, {e.var: A.Var(new_name)})
            return A.Quant(e.kind, new_name, e.vtype, _subst(body, mapping), e.loc)
        return A.Quant(e.kind, e.var, e.vtype, _subst(e.body, mapping), e.loc)
    if isinstance(e, StoreV):
        return StoreV(_subst(e.arr, mapping), _subst(e.idx, mapping), _subst(e.val, mapping))
    if isinstance(e, UFV):
        return UFV(e.name, [_subst(a, mapping) for a in e.args], e.rettype)
    raise VcError(f"подстановка: неизвестный узел {type(e).__name__}")


# ---------- упрощение (константная свертка) ----------

def _cmp_fold(op, a, b):
    return {"==": a == b, "!=": a != b, "<": a < b,
            "<=": a <= b, ">": a > b, ">=": a >= b}[op]


def simplify(e):
    if isinstance(e, (A.Num, A.BoolLit, A.Var)):
        return e
    if isinstance(e, A.Not):
        a = simplify(e.arg)
        if isinstance(a, A.BoolLit):
            return A.BoolLit(not a.val)
        return A.Not(a)
    if isinstance(e, A.And):
        l, r = simplify(e.left), simplify(e.right)
        if isinstance(l, A.BoolLit):
            return r if l.val else A.BoolLit(False)
        if isinstance(r, A.BoolLit):
            return l if r.val else A.BoolLit(False)
        return A.And(l, r)
    if isinstance(e, A.Or):
        l, r = simplify(e.left), simplify(e.right)
        if isinstance(l, A.BoolLit):
            return A.BoolLit(True) if l.val else r
        if isinstance(r, A.BoolLit):
            return A.BoolLit(True) if r.val else l
        return A.Or(l, r)
    if isinstance(e, A.Imp):
        l, r = simplify(e.left), simplify(e.right)
        if isinstance(l, A.BoolLit):
            return r if l.val else A.BoolLit(True)
        if isinstance(r, A.BoolLit):
            return A.BoolLit(True) if r.val else A.Imp(l, A.BoolLit(False))
        return A.Imp(l, r)
    if isinstance(e, A.Cmp):
        l, r = simplify(e.left), simplify(e.right)
        if isinstance(l, A.Num) and isinstance(r, A.Num):
            return A.BoolLit(_cmp_fold(e.op, l.val, r.val))
        return A.Cmp(e.op, l, r)
    if isinstance(e, A.BinOp):
        l, r = simplify(e.left), simplify(e.right)
        # в логике int — математические целые (без 32-битного переполнения)
        if isinstance(l, A.Num) and isinstance(r, A.Num):
            if e.op == "+":
                return A.Num(l.val + r.val)
            if e.op == "-":
                return A.Num(l.val - r.val)
            if e.op == "*":
                return A.Num(l.val * r.val)
            if e.op == "/" and r.val != 0:
                # евклидово деление (совпадает с SMT div)
                q = l.val // r.val if r.val > 0 else -((-l.val) // r.val)
                return A.Num(q)
        return A.BinOp(e.op, l, r)
    if isinstance(e, A.UnOp):
        a = simplify(e.arg)
        if isinstance(a, A.Num):
            return A.Num(-a.val)
        return A.UnOp(e.op, a)
    if isinstance(e, A.Length):
        return A.Length(simplify(e.arg), e.loc)
    if isinstance(e, A.Select):
        return A.Select(e.name, simplify(e.idx), e.loc)
    if isinstance(e, SelectV):
        return SelectV(simplify(e.base), simplify(e.idx))
    if isinstance(e, A.Quant):
        b = simplify(e.body)
        if isinstance(b, A.BoolLit):
            return b     # (forall x. true) == true; (exists x. false) == false
        return A.Quant(e.kind, e.var, e.vtype, b, e.loc)
    if isinstance(e, StoreV):
        return StoreV(simplify(e.arr), simplify(e.idx), simplify(e.val))
    if isinstance(e, UFV):
        return UFV(e.name, [simplify(a) for a in e.args], e.rettype)
    return e


# ---------- протяжка wp ----------

def gen_block(stmts, target, sema=None):
    """(список VC, требуемое предусловие блока) — протяжка справа налево."""
    vcs = []
    q = target
    for s in reversed(stmts):
        if isinstance(s, A.ScalarAssign):
            q = _subst(q, {s.name: s.expr})
        elif isinstance(s, A.ArrayAssign):
            # a = set(a, i, v)
            q = _subst(q, {s.name: StoreV(A.Var(s.name), s.idx, s.expr)})
        elif isinstance(s, A.TupleAssign):
            mapping = {}
            ret_types = ["int"] * len(s.names)
            if sema is not None and s.callee in sema.funcs:
                ret_types = [t for _, t in sema.funcs[s.callee].returns]
            for k, name in enumerate(s.names):
                rt = ret_types[k] if k < len(ret_types) else "int"
                mapping[name] = UFV(f"{s.callee}$ret{k}", s.args, rt)
            q = _subst(q, mapping)
        elif isinstance(s, A.Assume):
            q = A.Imp(s.pred, q, s.loc)
        elif isinstance(s, A.Assert):
            q = A.And(s.pred, q, s.loc)
        elif isinstance(s, A.If):
            v_th, pre_th = gen_block(_stmts_of(s.then_body), q, sema)
            v_el, pre_el = gen_block(_stmts_of(s.else_body) if s.else_body is not None else [], q, sema)
            vcs = v_th + v_el + vcs
            q = A.And(A.Imp(s.cond, pre_th), A.Imp(A.Not(s.cond), pre_el), s.loc)
        elif isinstance(s, A.While):
            inv = s.invariant if s.invariant is not None else A.BoolLit(True, s.loc)
            v_body, pre_body = gen_block(_stmts_of(s.body), inv, sema)
            vcs = [VC("сохранение инварианта цикла", s.loc,
                      A.And(inv, s.cond, s.loc), pre_body)] \
                + v_body \
                + [VC("постусловие при выходе из цикла", s.loc,
                      A.And(inv, A.Not(s.cond), s.loc), q)] \
                + vcs
            q = inv
        else:
            raise VcError(f"инструкция {type(s).__name__} не поддержана", getattr(s, "loc", None))
    return vcs, q


def _stmts_of(s):
    return s.stmts if isinstance(s, A.Block) else [s]


def function_vcs(sema, f):
    """VC одной функции: [корневое, ...условия циклов]."""
    unf = Unfolder(sema)
    requires = unf.expr(f.requires)
    ensures = unf.expr(f.ensures)
    body = unf.stmt(f.body)
    stmts = body.stmts if isinstance(body, A.Block) else [body]
    vcs, pre = gen_block(stmts, ensures, sema)
    root = VC("корневое: requires -> wp(тела, ensures)", f.loc, requires, pre)
    return [root] + vcs


# ---------- печать формул в синтаксисе Funny ----------

def to_source(e) -> str:
    if isinstance(e, A.Num):
        return str(e.val)
    if isinstance(e, A.BoolLit):
        return "true" if e.val else "false"
    if isinstance(e, A.Var):
        return e.name
    if isinstance(e, A.Length):
        return f"length({to_source(e.arg)})"
    if isinstance(e, A.Select):
        return f"{e.name}[{to_source(e.idx)}]"
    if isinstance(e, SelectV):
        base = to_source(e.base)
        if not isinstance(e.base, A.Var):
            base = f"({base})"
        return f"{base}[{to_source(e.idx)}]"
    if isinstance(e, A.UnOp):
        return f"-({to_source(e.arg)})"
    if isinstance(e, A.BinOp):
        return f"({to_source(e.left)} {e.op} {to_source(e.right)})"
    if isinstance(e, A.Not):
        a = to_source(e.arg)
        if not isinstance(e.arg, (A.Var, A.Num, A.BoolLit, A.Select, A.Length)):
            a = f"({a})"
        return f"not {a}"
    if isinstance(e, A.And):
        return f"{to_source(e.left)} and {to_source(e.right)}"
    if isinstance(e, A.Or):
        return f"({to_source(e.left)} or {to_source(e.right)})"
    if isinstance(e, A.Imp):
        return f"({to_source(e.left)} -> {to_source(e.right)})"
    if isinstance(e, A.Cmp):
        return f"{to_source(e.left)} {e.op} {to_source(e.right)}"
    if isinstance(e, A.Quant):
        return f"{e.kind}({e.var}: {e.vtype} | {to_source(e.body)})"
    if isinstance(e, StoreV):
        return f"set({to_source(e.arr)}, {to_source(e.idx)}, {to_source(e.val)})"
    if isinstance(e, UFV):
        return f"{e.name.split('$')[0]}({', '.join(to_source(a) for a in e.args)})"
    return f"?{type(e).__name__}"


def top_conjuncts(e):
    """Разложение верхнего уровня по and (для печати условия построчно)."""
    if isinstance(e, A.And):
        return top_conjuncts(e.left) + top_conjuncts(e.right)
    return [e]
