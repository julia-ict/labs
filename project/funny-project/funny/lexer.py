"""Лексер языка Funny (по funny.ru.md).

Токены: идентификаторы, целые числа, ключевые слова, знаки.
Комментарии `// ...` и пробелы игнорируются. Стрелка `→` допустима
как синоним `->` (встречается в примерах курса).
"""

from __future__ import annotations

import re
from dataclasses import dataclass

from .errors import LexError

KEYWORDS = frozenset({
    "requires", "returns", "ensures", "uses",
    "while", "invariant", "if", "else",
    "assert", "assume",
    "forall", "exists", "not", "and", "or",
    "true", "false", "int",
})

# length — встроенная функция, распознаётся парсером как идентификатор.


@dataclass(frozen=True)
class Tok:
    kind: str  # 'ident' | 'num' | 'kw' | 'punct' | 'eof'
    text: str
    line: int
    col: int

    def __str__(self) -> str:
        return f"{self.kind}({self.text!r})@{self.line}:{self.col}"


_TOKEN_RE = re.compile(
    r"""
      (?P<ws>\s+)
    | (?P<comment>//[^\n]*)
    | (?P<num>\d+)
    | (?P<ident>[A-Za-z_][A-Za-z0-9_]*)
    | (?P<punct>=>|==|!=|<=|>=|->|→|[()\[\]{},:;|=<>+\-*/])
    """,
    re.VERBOSE,
)


def tokenize(src: str) -> list:
    """Разбивает исходный текст на список токенов."""
    toks = []
    pos = 0
    line, line_start = 1, 0
    n = len(src)
    while pos < n:
        m = _TOKEN_RE.match(src, pos)
        if m is None:
            col = pos - line_start + 1
            raise LexError(f"неожидаемый символ {src[pos]!r}", (line, col))
        kind = m.lastgroup
        text = m.group(0)
        if kind in ("ws", "comment"):
            nl = text.count("\n")
            if nl:
                line += nl
                line_start = src.rfind("\n", 0, m.end()) + 1
        else:
            col = pos - line_start + 1
            if kind == "ident" and text in KEYWORDS:
                toks.append(Tok("kw", text, line, col))
            else:
                toks.append(Tok(kind, text, line, col))
        pos = m.end()
    toks.append(Tok("eof", "", line, pos - line_start + 1))
    return toks
