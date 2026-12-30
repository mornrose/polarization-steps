#!/usr/bin/env python3
"""Cross-check shipped inventories and recorded replays. Does not run Lean."""
import csv
import hashlib
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
LOG = HERE / "records"


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def replayed(text):
    return sorted(re.findall(r"^replaying (\S+)$", text, re.MULTILINE))


def module(p):
    return ".".join(p.with_suffix("").parts)


vendor = json.loads((ROOT / "vendor/manifest.json").read_text())
extra = json.loads((HERE / "manifest.json").read_text())
expected = {}
for f, pair in vendor.items():
    require(digest(ROOT / "vendor" / f) == pair["vendored"], f)
    expected[module(Path(f))] = (pair["upstream"], pair["vendored"])
for f, pair in extra.items():
    require(digest(HERE / "snapshot" / f) == pair["upstream"], f)
    expected[module(Path(f))] = (pair["upstream"], pair["port"])
require(len(expected) == 99, "Bad snapshot count")
for name in ("FourStep", "FourCost", "FourEnd", "Four", "R11"):
    expected["Polarization.Geometry." + name] = ("-", digest(ROOT / "Polarization/Geometry" / (name + ".lean")))
for name in ("FrameFour", "CompareFrame"):
    expected[name] = ("-", digest(HERE / (name + ".lean")))
with (LOG / "modules.tsv").open() as f:
    table = list(csv.DictReader(f, delimiter="\t"))
require(len(table) == len(expected) == 106, "Bad record count")
require({r["module"]: (r["upstream_sha256"], r["lean437_sha256"]) for r in table} == expected,
        "Manifest disagreement")
require(replayed((LOG / "full-replay.txt").read_text()) == sorted(expected), "Full replay mismatch")
interface = (LOG / "interface.txt").read_text()
require("Frame interface matches by definitional equality." in interface, "Missing interface check")
isolated = (LOG / "isolated.txt").read_text()
names = sorted(set(expected) - {"CompareFrame"})
require(replayed(isolated) == names and "Replayed 105 local modules" in isolated, "Isolated replay mismatch")
require(sorted(re.findall(r"^\d+ (\S+) OK$", isolated, re.MULTILINE)) == names, "Isolated build mismatch")
for log in (interface, isolated):
    require("'Grand.HodgeSignConclusion.Frame.orthogonal_four' depends on axioms: [propext, Classical.choice, Quot.sound]" in log, "Unexpected axiom report")
print("Recorded Frame checks agree: 106 full, 105 isolated.")
