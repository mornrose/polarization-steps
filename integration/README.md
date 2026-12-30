# Testing the upstream Frame caller

This optional test plugs [the R11 proof](../Polarization/Geometry/R11.lean) into the actual interface of [Frame.orthogonal](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/AllRanks/HodgeSign/Primitive.lean#L86-L96). It is separate from the default 30-module Lake build.

The test uses Lean 4.37.1 with the same Mathlib lock as the parent project. From the parent directory, with the dependencies built, run either or both commands.

```sh
python3 -B integration/check_frame.py --replay
python3 -B integration/check_frame.py --isolated --replay
```

The `--packages` option accepts an existing pinned Lake packages directory. The program uses the system patch command and Python's standard library. It builds in a new temporary directory, compiles two files at a time by default and replays with a single Lean worker. No downloads or changes to the installed libraries are requested. The process checks module identities, the import closure, compiler and checker exits, and the final axiom list. It disables compiler linters for the additional integration build and rejects reported proof warnings. The separate Lake build keeps the parent project's warning checks.

## What is compared

[FrameFour.lean](FrameFour.lean) uses `large_out` for the two initial representations and `std_mono` for increasing levels. It calls `Frame.step` with labels 0 and 3. The two resulting hypotheses feed into `R11.from_steps`, which uses only the first four transitions. The original local requirements (`Local`, `Serves`, `Rest` and exactness) remain hypotheses.

- **Full.** Compile 99 upstream modules, the five geometry modules FourStep, FourCost, FourEnd, Four and R11, the FrameFour replacement and [CompareFrame](CompareFrame.lean). The last command checks definitional equality of the two theorem types. It does not compare proofs.
- **Isolated.** Start from scratch without the old cost argument in PolarisationCost, the original orthogonal_of_steps in DivisorPolynomials or the original Frame.orthogonal in Primitive. Keep Frame.step. Omit CompareFrame because its reference declaration no longer exists. The replacement still has to type-check. This run has 105 modules.

## Sources and limits

The 83 additional unmodified files in [snapshot](snapshot) are from [constantterm/gln at 9924a353](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451), under the [Apache License 2.0](../LICENSE). See [NOTICE](../NOTICE). The [manifest](manifest.json) gives digests before and after the [compatibility patch](lean-4.37.1.patch), applied only to a temporary copy. The other 16 files are the parent project's [vendor subset](../vendor/README.md). Of the 99 upstream modules, 31 have compatibility changes including the four in the vendor subset. The two imported proofs Frame.step and Frame.orthogonal in the full comparison retain the upstream text. The port changes earlier code in Primitive, including the proof of rest_second.

This checks a real user of the abstract orthogonality lemma. It does not assert that every hypothesis in the GLn Informalization book has been translated into Lean, or that higher stages can be removed elsewhere in the original library. It is not a check of the whole library.

## Inspect the evidence without a toolchain

From the parent directory run `python3 integration/audit_records.py`. This compares the recorded inventories, source and compatibility manifests, replay names, interface message and named axiom reports. It does not run the compiler, recheck any proof or verify the unpublished binary objects. The .olean hashes in the table identify the full run on the build machine.
