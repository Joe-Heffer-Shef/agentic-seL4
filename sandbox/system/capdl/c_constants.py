"""Reads the constants that the description shares with the C code from its headers.

It understands only what those headers use: `enum` and `#define` with integer expressions.
The compiler checks the result, because write_spec.py writes an assertion for every
constant that the description used.
"""

from __future__ import annotations

import re
from collections.abc import Callable, Iterable
from pathlib import Path

COMMENT = re.compile(r"/\*.*?\*/|//[^\n]*", re.S)
DEFINE = re.compile(r"^[ \t]*#[ \t]*define[ \t]+(\w+)(?:\((\w+(?:,\s*\w+)*)\))?[ \t]+(.+)$", re.M)
ENUM = re.compile(r"\benum\b[^{;]*\{(.*?)\}", re.S)
SUFFIX = re.compile(r"\b(0[xX][0-9a-fA-F]+|\d+)[uUlL]+\b")
CAST = re.compile(r"\((?:unsigned|unsigned long|uint32_t|uint64_t)\)")
NAME = re.compile(r"\b[A-Za-z_]\w*\b(?!\s*\()|\b[A-Za-z_]\w*(?=\s*\()")


class Constants:
    """`constants.NAME` is a number, and `constants.NAME(1)` the value of a macro."""

    def __init__(self, headers: Iterable[Path], known: dict[str, int]) -> None:
        self._macros: dict[str, tuple[list[str] | None, str]] = {
            name: (None, str(value)) for name, value in known.items()}
        self.used: dict[str, int] = {}  # what was asked for, as C, and the answer
        for header in headers:
            self._read(COMMENT.sub(" ", header.read_text(encoding="utf-8")).replace("\\\n", " "))

    def _read(self, text: str) -> None:
        for name, parameters, body in DEFINE.findall(text):
            self._macros[name] = (re.split(r",\s*", parameters) if parameters else None, body)
        for body in ENUM.findall(text):
            previous = "-1"
            for item in filter(None, (part.strip() for part in body.split(","))):
                name, _, value = (part.strip() for part in item.partition("="))
                self._macros[name] = (None, value or f"{previous} + 1")
                previous = name

    def _evaluate(self, name: str, arguments: tuple[int, ...]) -> int:
        parameters, body = self._macros[name]
        if len(parameters or []) != len(arguments):
            raise TypeError(f"{name} takes {len(parameters or [])} arguments")
        body = CAST.sub("", SUFFIX.sub(r"\1", body))
        scope: dict[str, object] = {"__builtins__": {}}
        for other in set(NAME.findall(body)) & self._macros.keys():
            scope[other] = self._value(other)
        scope.update(zip(parameters or [], arguments))
        return int(eval(body, scope))  # the project's own headers

    def _value(self, name: str) -> int | Callable[..., int]:
        if self._macros[name][0] is None:
            return self._evaluate(name, ())
        return lambda *arguments: self._evaluate(name, arguments)

    def __getattr__(self, name: str) -> int | Callable[..., int]:
        if name.startswith("_") or name not in self._macros:
            raise AttributeError(f"no header defines {name}")
        if self._macros[name][0] is None:
            return self.used.setdefault(name, self._evaluate(name, ()))

        def call(*arguments: int) -> int:
            text = f"{name}({', '.join(map(str, arguments))})"
            return self.used.setdefault(text, self._evaluate(name, arguments))
        return call
