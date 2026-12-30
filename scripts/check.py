#!/usr/bin/env python3
"""Build in a temporary directory. Requires an installed Lean, never invokes lake update."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent
GEOM = "Polarization.Geometry."
SCALAR = "Polarization.Scalar."
EXPECTED = {"propext", "Quot.sound", "Classical.choice"}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def checked(command, cwd=ROOT, env=None):
    r = subprocess.run(command, cwd=cwd, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, text=True)
    if r.returncode:
        raise SystemExit(f"Exit {r.returncode} for {command[0]}\n{r.stdout}")
    return r.stdout.strip()


def dependencies(packages):
    lock = json.loads((ROOT / "lake-manifest.json").read_text())
    paths = []
    for entry in lock["packages"]:
        p = packages / entry["name"]
        require(p.is_dir(), f"Missing {p}. See the build instructions.")
        actual = checked(["git", "-C", p, "rev-parse", "HEAD"])
        require(actual == entry["rev"], f"Unexpected revision for {entry['name']}: {actual}")
        if entry["name"] == "mathlib":
            print("Mathlib", actual)
        lib = p / ".lake/build/lib/lean"
        if lib.is_dir():
            require(not (lib / "GaussianModel").exists(), f"Unexpected GaussianModel in {lib}")
            require(not (lib / "Polarization").exists(), f"Unexpected Polarization in {lib}")
            paths.append(lib.resolve())
    return paths


def inventory():
    vendor = ROOT / "vendor"
    manifest = json.loads((vendor / "manifest.json").read_text())
    actual = {p.relative_to(vendor).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
              for p in vendor.rglob("*.lean")}
    require(len(actual) == 16 and actual == {k: v["vendored"] for k, v in manifest.items()},
            "Unexpected vendor file or checksum mismatch")


def trim(path, start):
    text = path.read_text(encoding="utf8")
    require(text.count(start) == 1, f"Invalid cut point in {path}")
    text = text.split(start)[0] + "\n-- Isolation check: removed the original proof.\nend Grand.HodgeSignConclusion\n"
    path.write_text(text, encoding="utf8")


def build(mode, binary, deps, replay):
    with tempfile.TemporaryDirectory(prefix="polarization-") as tmp:
        root = Path(tmp)
        project = root / "Polarization"
        if mode != "isolated":
            shutil.copytree(ROOT / "Polarization/Scalar", project / "Scalar")
        if mode != "scalar":
            shutil.copytree(ROOT / "vendor/GaussianModel", root / "GaussianModel")
            shutil.copytree(ROOT / "Polarization/Geometry", project / "Geometry")
        if mode == "isolated":
            h = root / "GaussianModel/AllRanks/HodgeSign"
            trim(h / "PolarisationCost.lean", "theorem smul_mem_terms ")
            trim(h / "DivisorPolynomials.lean", "theorem orthogonal_of_steps ")
            (project / "Geometry/FourType.lean").unlink()
            require(all("orthogonal_of_steps" not in f.read_text(encoding="utf8")
                        for f in h.glob("*.lean")), "Baseline proof is present")
        if mode == "full":
            shutil.copyfile(ROOT / "Polarization.lean", root / "Polarization.lean")
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [root] + deps)),
                   LEAN_NUM_THREADS="1", PATH=str(binary) + os.pathsep + os.environ["PATH"])
        done = set()
        reports = {}
        def visit(name):
            if name in done or name == "Std" or name.startswith("Mathlib."):
                return
            path = Path(*name.split(".")).with_suffix(".lean")
            src = (root / path).read_text(encoding="utf8")
            for dep in re.findall(r"^import\s+(\S+)", src, re.MULTILINE):
                visit(dep)
            out = checked([binary / "lean", "-j2", "-DautoImplicit=false",
                           "-o", path.with_suffix(".olean"), path], root, env)
            require(not re.search(r"warning:|sorryAx|declaration uses .sorry", out), out)
            for theorem, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out):
                used = set(axioms.split(", ")) if axioms else set()
                require(used <= EXPECTED, f"Unexpected axioms for {theorem}: {used}")
                reports[theorem] = sorted(used)
                print(theorem, sorted(used), flush=True)
            if name == GEOM + "FourType":
                require("definitionally equal types" in out, out)
                print("Definitionally equal interface types")
            done.add(name)
        roots = {
            "full": ["Polarization"],
            "scalar": [SCALAR + "Example", SCALAR + "R10"],
            "isolated": [GEOM + "R09", GEOM + "R11"],
        }
        for name in roots[mode]:
            visit(name)
        require(len(done) == {"scalar": 6, "isolated": 22, "full": 30}[mode],
                f"Unexpected module inventory: {len(done)}")
        expected_reviews = set()
        if mode != "scalar":
            expected_reviews.update(
                "Grand.HodgeSignConclusion.R09." + s
                for s in ["presentations", "inverse_bound", "negligible_defects", "extend", "sign_within_cap", "uniform"])
            expected_reviews.update(
                "Grand.HodgeSignConclusion.R11." + s
                for s in ["radius_spec", "keep_within", "simultaneous",
                          "Chosen.repaired_above_base", "Prefix.finish", "from_steps"])
        if mode != "isolated":
            expected_reviews.update(
                "Polarization.R10." + s
                for s in ["sharp", "required_jump", "minimum", "boundary", "endpoints"])
        if mode == "full":
            expected_reviews.update({"Polarization.R10.ratio", "Polarization.same_schedule"})
        require(expected_reviews <= reports.keys(),
                f"Missing review reports: {sorted(expected_reviews - reports.keys())}")
        if mode != "scalar":
            require("Grand.HodgeSignConclusion.Four.orthogonal_of_steps" in reports,
                    "Missing four-step axiom report")
        if mode != "isolated":
            require({"WeilFrontier.frontier", "WeilFrontier.strict_frontier",
                     "WeilFrontier.four_boundary", "WeilFrontier.six_unscaled",
                     "WeilScaled.scaled_four_iff"} <= reports.keys(),
                    "Missing scalar axiom report")
        print(f"{mode}: {len(done)} compiled, {len(reports)} axiom reports", flush=True)
        if replay:
            prefixes = ["Polarization"] if mode == "scalar" else ["GaussianModel.AllRanks", "Polarization"]
            out = checked([binary / "leanchecker", "--verbose", *prefixes], root, env)
            seen = re.findall(r"^replaying (\S+)$", out, re.MULTILINE)
            want = sorted(done)
            require(sorted(seen) == want, f"Unexpected replay inventory:\n{out}")
            print(out)
            print(f"{mode}: {len(want)} kernel replays completed", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("scalar", "full", "isolated", "all"))
    parser.add_argument("--replay", action="store_true")
    parser.add_argument("--packages", type=Path, default=ROOT / ".lake/packages",
                        help="Lake packages directory with the locked checkouts and built libraries")
    args = parser.parse_args()
    binary = Path(checked(["lean", "--print-prefix"])) / "bin"
    version = checked([binary / "lean", "--version"])
    require("version 4.37.1," in version, "Expected Lean 4.37.1")
    print(version, flush=True)
    deps = []
    if args.mode != "scalar":
        inventory()
        deps = dependencies(args.packages.resolve())
    for mode in (["scalar", "full", "isolated"] if args.mode == "all" else [args.mode]):
        build(mode, binary, [] if mode == "scalar" else deps, args.replay)
