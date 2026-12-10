"""Эталонный интерпретатор Funny (референс для тестов и CLI).

Семантика исполнения:
  * int — 32-битное знаковое, переполнение по модулю 2^32;
  * деление — усечение к нулю (как JVM idiv), деление на ноль — ошибка;
  * int[] — неизменяемый массив: set создаёт НОВОЕ значение
    (длины max(len, i+1), промежуток заполняется нулями),
    чтение вне 0..len-1 и запись по отрицательному индексу — ошибка;
  * локальные скалярные величины до первого присваивания считаются 0
    (в языке значение «неопределено»; для исполняемой семантики выбрано
    детерминированное доопределение нулём — зафиксировано в README);
  * assert/assume не исполняются (верификационные аннотации).
"""

from __future__ import annotations

from . import ast as A
from .errors import FunnyRuntimeError

_INT_MIN = -(2 ** 31)


def wrap32(v: int) -> int:
    """Приведение к 32-битному знаковому (переполнение по модулю 2^32)."""
    v &= 0xFFFFFFFF
    return v - 0x100000000 if v >= 0x80000000 else v


def trunc_div(a: int, b: int) -> int:
    """Деление с усечением к нулю (семантика JVM idiv)."""
    if b == 0:
        raise FunnyRuntimeError("DivisionByZero", "деление на ноль")
    q = abs(a) // abs(b)
    if (a < 0) != (b < 0):
        q = -q
    return wrap32(q)


def array_set(arr, idx: int, val: int):
    """Функциональное обновление массива (семантика ImmutableIntArray.with)."""
    if idx < 0:
        raise FunnyRuntimeError(
            "ArrayIndexOutOfBounds", f"запись по отрицательному индексу {idx}")
    res = list(arr) + [0] * max(0, idx + 1 - len(arr))
    res[idx] = val
    return res


def array_get(arr, idx: int) -> int:
    if not (0 <= idx < len(arr)):
        raise FunnyRuntimeError(
            "ArrayIndexOutOfBounds",
            f"чтение по индексу {idx} при длине {len(arr)}")
    return arr[idx]


class Interp:
    """Исполнение модуля. Значения: int — python int (wrapped), int[] — list."""

    def __init__(self, sema):
        self.sema = sema

    # ---------- вызов функции ----------
    def call(self, fname: str, args: list):
        if fname not in self.sema.funcs:
            raise FunnyRuntimeError("UnknownFunction", f"нет функции '{fname}'")
        f = self.sema.funcs[fname]
        ptypes = [t for _, t in f.params]
        if len(args) != len(ptypes):
            raise FunnyRuntimeError(
                "ArgMismatch",
                f"'{fname}' ожидает {len(ptypes)} аргументов, передано {len(args)}")
        for i, (a, t) in enumerate(zip(args, ptypes)):
            if t == "int" and not isinstance(a, int):
                raise FunnyRuntimeError("ArgMismatch", f"аргумент {i + 1} должен быть int")
            if t == "int[]" and not isinstance(a, list):
                raise FunnyRuntimeError("ArgMismatch", f"аргумент {i + 1} должен быть int[]")
        env = {}
        for (n, _), v in zip(f.params, args):
            env[n] = v
        for n, t in f.sema_env.items():
            if kinds_ok(f, n):
                env.setdefault(n, [] if t == "int[]" else 0)
        self._stmt(f.body, env)
        results = [env[n] for n, _ in f.returns]
        return results[0] if len(results) == 1 else tuple(results)

    # ---------- инструкции ----------
    def _stmt(self, s, env):
        if isinstance(s, A.Block):
            for st in s.stmts:
                self._stmt(st, env)
        elif isinstance(s, A.ScalarAssign):
            env[s.name] = self._expr(s.expr, env)
        elif isinstance(s, A.ArrayAssign):
            idx = self._expr(s.idx, env)
            val = self._expr(s.expr, env)
            env[s.name] = array_set(env[s.name], idx, val)
        elif isinstance(s, A.TupleAssign):
            vals = self.call(s.callee, [self._expr(a, env) for a in s.args])
            vals = vals if isinstance(vals, tuple) else (vals,)
            for n, v in zip(s.names, vals):
                env[n] = v
        elif isinstance(s, A.If):
            if self._cond(s.cond, env):
                self._stmt(s.then_body, env)
            elif s.else_body is not None:
                self._stmt(s.else_body, env)
        elif isinstance(s, A.While):
            while self._cond(s.cond, env):
                self._stmt(s.body, env)
        elif isinstance(s, (A.Assert, A.Assume)):
            pass  # верификационные аннотации не исполняются
        else:
            raise FunnyRuntimeError("Internal", f"неизвестная инструкция {type(s).__name__}")

    # ---------- условия ----------
    def _cond(self, e, env) -> bool:
        if isinstance(e, A.BoolLit):
            return e.val
        if isinstance(e, A.Not):
            return not self._cond(e.arg, env)
        if isinstance(e, A.And):
            return self._cond(e.left, env) and self._cond(e.right, env)
        if isinstance(e, A.Or):
            return self._cond(e.left, env) or self._cond(e.right, env)
        if isinstance(e, A.Imp):
            return (not self._cond(e.left, env)) or self._cond(e.right, env)
        if isinstance(e, A.Cmp):
            l = self._expr(e.left, env)
            r = self._expr(e.right, env)
            return {"==": l == r, "!=": l != r, "<": l < r,
                    "<=": l <= r, ">": l > r, ">=": l >= r}[e.op]
        raise FunnyRuntimeError("Internal", f"неизвестное условие {type(e).__name__}")

    # ---------- выражения ----------
    def _expr(self, e, env):
        if isinstance(e, A.Num):
            return e.val
        if isinstance(e, A.Var):
            return env[e.name]
        if isinstance(e, A.Select):
            return array_get(env[e.name], self._expr(e.idx, env))
        if isinstance(e, A.Length):
            return len(self._expr(e.arg, env))
        if isinstance(e, A.UnOp):
            return wrap32(-self._expr(e.arg, env))
        if isinstance(e, A.BinOp):
            l = self._expr(e.left, env)
            r = self._expr(e.right, env)
            if e.op == "+":
                return wrap32(l + r)
            if e.op == "-":
                return wrap32(l - r)
            if e.op == "*":
                return wrap32(l * r)
            if e.op == "/":
                return trunc_div(l, r)
            raise FunnyRuntimeError("Internal", f"неизвестная операция {e.op}")
        if isinstance(e, A.Call):
            return self.call(e.name, [self._expr(a, env) for a in e.args])
        raise FunnyRuntimeError("Internal", f"неизвестное выражение {type(e).__name__}")


def kinds_ok(f, n) -> bool:
    """Локальные и возвраты инициализируются; параметры приходят извне."""
    return f.sema_kinds.get(n) in ("return", "uses", "local")
