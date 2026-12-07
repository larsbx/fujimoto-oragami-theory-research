#!/usr/bin/env python3
"""Reject missing, duplicated or unexpected axioms in a selected proof inventory.

Usage: lake env lean research/scripts/spectre_axioms.lean | python3 \
       research/scripts/check_spectre_axioms.py
The caller must use pipefail so Lean errors cannot be masked.
"""
from pathlib import Path
import re
import sys

inventory = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).with_name("spectre_axioms.lean")
if len(sys.argv) > 2:
    raise SystemExit("usage: check_spectre_axioms.py [inventory.lean]")
source = inventory.read_text()
expected = re.findall(r"^#print axioms (\S+)$", source, flags=re.M)
log = sys.stdin.read()
print(log, end="")
records = re.findall(
    r"^'([^']+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)$",
    log,
    flags=re.M,
)
names = [name for name, _ in records]
if len(names) != len(expected) or set(names) != set(expected):
    raise SystemExit(f"Axiom inventory mismatch: missing={set(expected)-set(names)}, "
                     f"unexpected={set(names)-set(expected)}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
seen = {a.strip() for _, axioms in records for a in axioms.split(",") if a.strip()}
if seen - allowed:
    raise SystemExit(f"Unexpected axioms: {seen-allowed}")
print(f"PASS: {len(records)} theorem inventories; allowed axioms used: {sorted(seen)}")
