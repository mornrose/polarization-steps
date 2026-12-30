#!/usr/bin/env python3
"""Rebuild the Frame caller from scratch against an installed, pinned Mathlib."""
import argparse
import hashlib
import concurrent.futures as futures
import json
import os
from pathlib import Path
import re
import shutil
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "scripts"))
from check import inventory, dependencies, checked, require, trim, EXPECTED


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def prepare(root, isolated):
    inventory()
    manifest = json.loads((HERE / "manifest.json").read_text())
    require(len(manifest) == 83, "Unexpected extension size")
    for name, digests in manifest.items():
        p = HERE / "snapshot" / name
        require(sha(p) == digests["upstream"], f"Bad upstream source: {name}")
    shutil.copytree(HERE / "snapshot", root, dirs_exist_ok=True)
    checked(["patch", "-s", "-f", "-F", "0", "-p1", "-i", HERE / "lean-4.37.1.patch"], root)
    for name, digests in manifest.items():
        require(sha(root / name) == digests["port"], f"Wrong port: {name}")
    for src in (ROOT / "vendor/GaussianModel").rglob("*.lean"):
        dst = root / src.relative_to(ROOT / "vendor")
        require(not dst.exists(), f"Overlapping module: {dst}")
        dst.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(src, dst)
    geom = root / "Polarization/Geometry"
    geom.mkdir(parents=True)
    for n in ["FourStep", "FourCost", "FourEnd", "Four", "R11"]:
        shutil.copyfile(ROOT / "Polarization/Geometry" / (n + ".lean"), geom / (n + ".lean"))
    shutil.copyfile(HERE / "FrameFour.lean", root / "FrameFour.lean")
    if isolated:
        h = root / "GaussianModel/AllRanks/HodgeSign"
        trim(h / "PolarisationCost.lean", "theorem smul_mem_terms ")
        trim(h / "DivisorPolynomials.lean", "theorem orthogonal_of_steps ")
        p = h / "Primitive.lean"
        s = p.read_text()
        marker = "theorem orthogonal (zz :"
        require(s.count(marker) == 1, "Unexpected Frame cut point")
        p.write_text(s.split(marker)[0] + "\n-- Isolated copy: old proof removed.\n"
                     "end Grand.HodgeSignConclusion.Frame\n")
        require("theorem step " in p.read_text(), "Frame.step must be retained")
    else:
        shutil.copyfile(HERE / "CompareFrame.lean", root / "CompareFrame.lean")


def main(args):
    binary = Path(checked(["lean", "--print-prefix"])) / "bin"
    version = checked([binary / "lean", "--version"])
    require("version 4.37.1," in version, "Expected Lean 4.37.1")
    print(version, flush=True)
    deps = dependencies(args.packages.resolve())
    with TemporaryDirectory(prefix="frame-four-") as tmp:
        root = Path(tmp)
        prepare(root, args.isolated)
        env = dict(os.environ, LEAN_NUM_THREADS="1",
                   PATH=str(binary) + os.pathsep + os.environ["PATH"],
                   LEAN_PATH=os.pathsep.join(map(str, [root] + deps)))
        paths = {".".join(f.relative_to(root).with_suffix("").parts): f.relative_to(root)
                 for f in root.rglob("*.lean")}
        edges = {}
        for n, p in paths.items():
            text = (root / p).read_text(encoding="utf8")
            require(not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx|implemented_by)\b", text),
                    f"Review declaration in {p}")
            edges[n] = {d for d in re.findall(r"^import\s+(\S+)", text, re.M)
                        if not (d == "Mathlib" or d.startswith("Mathlib."))}
        target = "FrameFour" if args.isolated else "CompareFrame"
        reachable = set()

        def visit(n):
            if n not in reachable:
                reachable.add(n)
                for d in edges[n]:
                    visit(d)

        visit(target)
        require(len(paths) == (105 if args.isolated else 106) and reachable == paths.keys(),
                "Unexpected local dependency closure")

        def compile_one(n):
            p = paths[n]
            out = checked([binary / "lean", "-j2", "-DautoImplicit=false", "-Dlinter.all=false",
                           "-o", p.with_suffix(".olean"), p], root, env)
            require(not re.search(r"warning:|sorryAx|declaration uses .sorry", out), out)
            if n == "FrameFour":
                hit = re.search(r"'Grand.HodgeSignConclusion.Frame.orthogonal_four' depends on axioms: "
                                r"\[([^\]]*)\]", out)
                require(hit and set(hit[1].split(", ")) <= EXPECTED, out)
                print(out)
            if n == "CompareFrame":
                require("Frame interface matches by definitional equality." in out, out)
                print(out)

        todo, active, done = set(paths), {}, set()
        with futures.ThreadPoolExecutor(args.jobs) as pool:
            while todo or active:
                ready = sorted(n for n in todo if edges[n] <= done)
                for n in ready[:args.jobs-len(active)]:
                    todo.remove(n)
                    active[pool.submit(compile_one, n)] = n
                require(active, "Dependency cycle")
                for task in futures.wait(active, return_when=futures.FIRST_COMPLETED).done:
                    task.result()
                    name = active.pop(task)
                    done.add(name)
                    print(len(done), name, "OK", flush=True)
        print("Compiled", len(done), "local modules", flush=True)
        if args.replay:
            args2 = ["GaussianModel", "Polarization", "FrameFour"]
            if not args.isolated:
                args2.append("CompareFrame")
            out = checked([binary / "leanchecker", "--verbose", *args2], root, env)
            require(sorted(re.findall(r"^replaying (\S+)$", out, re.M)) == sorted(done),
                    "Replay inventory mismatch")
            print(out)
            print("Replayed", len(done), "local modules", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--isolated", action="store_true",
                        help="Remove both upstream proof sections and the original Frame theorem")
    parser.add_argument("--jobs", choices=[1, 2, 3], type=int, default=2)
    parser.add_argument("--replay", action="store_true")
    parser.add_argument("--packages", type=Path, default=ROOT / ".lake/packages")
    main(parser.parse_args())
