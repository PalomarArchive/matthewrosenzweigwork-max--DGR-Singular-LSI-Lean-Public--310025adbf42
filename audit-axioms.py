#!/usr/bin/env python3
"""Check the transitive axioms of all 11 theorem exports."""

from pathlib import Path
import re
import subprocess
import sys


EXPECTED_COUNT = 11
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])")


def audit() -> None:
    root = Path(__file__).resolve().parent
    expected = re.findall(r"^#print axioms (\S+)$", (root / "Audit.lean").read_text(),
                          flags=re.MULTILINE)
    if len(expected) != EXPECTED_COUNT or len(set(expected)) != EXPECTED_COUNT:
        raise SystemExit(f"Expected {EXPECTED_COUNT} distinct theorem probes in Audit.lean")

    result = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "Audit.lean"],
        cwd=root, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
    )
    print(result.stdout, end="", flush=True)
    if result.returncode:
        raise SystemExit(f"Lean probe failed with exit code {result.returncode}")

    seen = set()
    for line in result.stdout.splitlines():
        if not line.strip():
            continue
        match = REPORT.fullmatch(line)
        if not match:
            raise SystemExit(f"Unexpected Lean output: {line}")
        name, report = match.groups()
        if name not in expected or name in seen:
            raise SystemExit(f"Unexpected or repeated axiom report for {name}")
        seen.add(name)
        axioms = {axiom.strip() for axiom in report.split(",")} if report else set()
        extra = axioms - ALLOWED
        if extra:
            raise SystemExit(f"{name} uses unapproved axioms: {', '.join(sorted(extra))}")

    missing = set(expected) - seen
    if missing:
        raise SystemExit(f"Missing axiom reports: {', '.join(sorted(missing))}")
    print(f"Axiom audit passed for all {EXPECTED_COUNT} theorem exports.")


if __name__ == "__main__":
    try:
        audit()
    except OSError as exc:
        sys.exit(f"Axiom audit failed: {exc}")
