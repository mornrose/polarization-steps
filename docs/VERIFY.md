# Verification

The toolchain is pinned by [lean-toolchain](../lean-toolchain). [lake-manifest.json](../lake-manifest.json) records the exact package revisions. Use an installed Lean 4.37.1, matching leanchecker, Git and Python 3.9 or later. If using elan, install the toolchain before an offline run.

## Scalar-only check

```sh
python3 scripts/check.py scalar --replay
```

This needs no Mathlib. The entry points are [Example.lean](../Polarization/Scalar/Example.lean) and [R10.lean](../Polarization/Scalar/R10.lean). The script starts with a clean temporary directory and uses the installed toolchain directly.

## With a previously built dependency tree

```sh
python3 scripts/check.py all --packages /path/to/project/.lake/packages --replay
```

The path must contain the nine locked Git checkouts, with compiled outputs for all dependencies used by this project. When omitted, it defaults to this project's .lake/packages directory. The checker compares each HEAD with the lockfile. This is a revision check, not verification of the dependency builds. Use clean checkouts. The script never runs lake update. A standard connected setup can use the commands in the [README](../README.md).

| Mode | Lean modules | Named axiom reports | Coverage |
|---|---:|---:|---|
| scalar | 6 | 16 | Uncapped margin, algebra, all-length characterization, four-step boundary and six-step example |
| full | 30 | 35 | 16 vendor modules, 6 scalar modules, 7 geometry modules and the root consistency checks |
| isolated | 22 | 17 | 16 vendor modules with the old proof sections removed, 4 geometric proof modules and R09 and R11 |

The modes run in different directories. Counts overlap. Each run with `--replay` replays every listed local module in that mode using the bundled Lean checker, including the vendor files when present. Mathlib and the Lean distribution are imported dependencies. The script verifies the replayed names and checks the process status. Named axiom reports may use only propext, Classical.choice and Quot.sound. The checker runs on the same Lean kernel implementation.

## Two distinct geometry checks

- In the full build, [FourType](../Polarization/Geometry/FourType.lean) uses Lean's definitional equality test on two declaration **types**. It compares the original theorem with `Four.original_interface`, whose proof restricts the original step hypothesis to four indices. The strengthened theorem itself has a different type.
- In the isolated build, [check.py](../scripts/check.py) cuts the original PolarisationCost file just before `smul_mem_terms` and DivisorPolynomials just before `orthogonal_of_steps`. FourType is omitted. The temporary import path contains the new objects and the locked package directories, excluding project build directories. This tests whether the four-step proof still compiles without the original proof. Shared definitions, assumptions and preliminary lemmas are retained.

For a standard Lake build with installed dependencies, run `lake --no-cache --wfail build`. To inspect the last local test result see [verification record](CHECKS.md).

## Optional check of the upstream caller

The separate [integration check](../integration/README.md) adds 83 upstream modules and uses the real Frame interface. Its two modes share most files. They do not run as part of the default Lake target. This integration test exercises R11 and the four-step proof. The independent R09 and R10 checks remain part of the main project.
