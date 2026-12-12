#!/usr/bin/env python3
"""Match a Lean declaration audit to its published theorem and axiom report."""

import json
from pathlib import Path
import re
import sys

AXIOMS = re.compile(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]")
AXIOM_FREE = re.compile(r"'([^']+)' does not depend on any axioms")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def axiom_reports(text):
    reports = {
        name: {axiom.strip() for axiom in axioms.split(",") if axiom.strip()}
        for name, axioms in AXIOMS.findall(text)
    }
    reports.update((name, set()) for name in AXIOM_FREE.findall(text))
    return reports


def normalize(text):
    return " ".join(text.split())


def main(source, published, output):
    commands = {
        number: line
        for number, line in enumerate(source.read_text().splitlines(), 1)
        if re.match(r"^\s*#(?:check|print)\b", line)
    }
    checked = {}
    for line in output.read_text().splitlines():
        message = json.loads(line)
        data = message["data"]
        pos = message["pos"]["line"]
        print(data)
        if message["severity"] == "error" or "sorryAx" in data:
            raise SystemExit(f"{source}:{pos}: Lean reported a forbidden dependency or error")
        if message["severity"] == "information" and pos in commands:
            if pos in checked:
                raise SystemExit(f"{source}:{pos}: multiple results for {commands[pos]}")
            checked[pos] = data
    if not commands or commands.keys() != checked.keys():
        raise SystemExit(f"{source}: missing declaration reports at lines {sorted(commands.keys() - checked.keys())}")

    reference = published.read_text()
    reference_text = normalize(reference)
    for pos, result in checked.items():
        if normalize(result) not in reference_text:
            raise SystemExit(f"{source}:{pos}: result for {commands[pos]} differs from {published}")

    expected = axiom_reports(reference)
    actual = axiom_reports("\n".join(checked.values()))
    if not expected or actual != expected:
        raise SystemExit(f"{source}: axiom report differs from {published}")
    for name, axioms in actual.items():
        if axioms - ALLOWED:
            raise SystemExit(f"{name}: unexpected axioms {sorted(axioms - ALLOWED)}")
    print(f"PASS {source}: matched {len(checked)} commands and {len(actual)} axiom reports")


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
