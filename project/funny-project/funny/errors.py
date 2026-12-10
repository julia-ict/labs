"""Ошибки компилятора Funny: все позиции — (строка, колонка), с 1."""

from __future__ import annotations


class FunnyError(Exception):
    """Базовая ошибка компиляции с позицией в исходном тексте."""

    def __init__(self, msg: str, loc=None):
        self.msg = msg
        self.loc = loc  # (line, col) или None
        where = f"строка {loc[0]}:{loc[1]}: " if loc else ""
        super().__init__(where + msg)


class LexError(FunnyError):
    pass


class ParseError(FunnyError):
    pass


class SemanticError(FunnyError):
    pass


class VcError(FunnyError):
    pass


class FunnyRuntimeError(Exception):
    """Ошибка исполнения (интерпретатор и исключения JVM-запуска).

    kind: 'DivisionByZero' | 'ArrayIndexOutOfBounds'
    """

    def __init__(self, kind: str, msg: str):
        self.kind = kind
        super().__init__(f"{kind}: {msg}")
