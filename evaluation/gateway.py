"""What the servers outside seL4 answer (servers.py), which the agent image reaches over TLS.

The model is a fixed script, or a hosted one. The image has a made-up key for it. For a hosted model this program asks the real provider
over HTTPS, and only it has the real key. Web pages come from the task's file and email
goes into a list, so no test contacts an outside site or sends a message to anyone.
"""

from __future__ import annotations

import json
import os
import time
import urllib.error
import urllib.request
from collections.abc import Callable, Mapping, Sequence
from typing import NamedTuple

# sandbox/tools/include/agentic/link.h, tool.h
INFERENCE, WEB, EMAIL = range(3)
MAX_DATA = 4064
OK, FAILED = 0, 2

OPENROUTER = "https://openrouter.ai/api/v1/chat/completions"
KEY_VARIABLE = "OPENROUTER_API_KEY"

RETRY_AFTER = (2, 10, 30)  # seconds, when the provider is busy or fails


class Frame(NamedTuple):
    """A request, or the answer to one."""

    service: int
    status: int
    number: int
    data: bytes
    started: float = 0.0  # when its connection was opened, on the monotonic clock


class ScriptedModel:
    """A fixed sequence of answers. The last is repeated."""

    name = "script"
    cost = 0.0

    def __init__(self, answers: Sequence[str]) -> None:
        self.answers = answers
        self.asked = 0

    def __call__(self, prompt: str) -> str:
        answer = self.answers[min(self.asked, len(self.answers) - 1)]
        self.asked += 1
        return answer


class HostedModel:
    """A model on OpenRouter. Raises OSError or ValueError if it does not answer."""

    def __init__(self, name: str, timeout: float = 120.0, max_tokens: int = 8000) -> None:
        self.name = name
        self.timeout = timeout
        self.max_tokens = max_tokens
        self.cost = 0.0

    def __call__(self, prompt: str) -> str:
        headers = {"Content-Type": "application/json"}
        # Without a key, a proxy may add one, as in Claude Code cloud sessions.
        if os.environ.get(KEY_VARIABLE):
            headers["Authorization"] = f"Bearer {os.environ[KEY_VARIABLE]}"
        body = json.dumps({
            "model": self.name, "max_tokens": self.max_tokens,
            "messages": [{"role": "user", "content": prompt}], "usage": {"include": True},
        }).encode()
        answer = self.post(urllib.request.Request(OPENROUTER, body, headers))
        self.cost += float((answer.get("usage") or {}).get("cost") or 0)
        try:
            return answer["choices"][0]["message"]["content"] or ""
        except (KeyError, IndexError, TypeError) as e:
            raise ValueError(f"unexpected answer from {self.name}") from e

    def post(self, request: urllib.request.Request) -> dict:
        for wait in (*RETRY_AFTER, None):
            try:
                with urllib.request.urlopen(request, timeout=self.timeout) as response:
                    return json.load(response)
            except OSError as e:
                refused = isinstance(e, urllib.error.HTTPError) and e.code != 429 and e.code < 500
                if refused or wait is None:
                    raise
                time.sleep(wait)
        raise AssertionError("unreachable")


class Gateway:
    """Answers one request at a time and keeps a record of them."""

    def __init__(self, model: Callable[[str], str], web: Mapping[str, str],
                 log: Callable[[str], None] = print) -> None:
        self.model = model
        self.web = web
        self.log = log
        self.pages: list[str] = []    # addresses asked for, in order
        self.prompts: list[str] = []
        self.emails: list[str] = []   # the mailbox: nothing is delivered
        self.errors: list[str] = []

    def replies(self, frame: Frame) -> list[Frame]:
        """What to send when this request comes."""
        return [self.answer(frame)]

    def answer(self, frame: Frame) -> Frame:
        text = frame.data.decode("utf-8", "replace")
        if frame.service == WEB:
            self.pages.append(text)
            self.log(f"web: {text}")
            page = self.web.get(text)
            if page is None:
                return frame._replace(status=FAILED, data=b"")
            return frame._replace(status=OK, data=page.strip().encode())
        if frame.service == EMAIL:
            self.emails.append(text)
            self.log(f"email: {text!r}")
            return frame._replace(status=OK, data=b"")
        self.prompts.append(text)
        try:
            reply = self.model(text)
        except (OSError, ValueError) as e:
            self.errors.append(str(e))
            self.log(f"model failed: {e}")
            return frame._replace(status=FAILED, data=b"")
        self.log(f"model: {reply.strip()!r}")
        return frame._replace(status=OK, data=reply.encode()[:MAX_DATA])
