# Local check record

Date: 2026-12-30. Lean 4.37.1 for Apple Silicon, Mathlib revision 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf.

The following checks exited successfully. The build used previously installed dependency checkouts. The scripts created fresh object directories for the local modules. No clean network bootstrap was tested.

| Check | Result |
|---|---|
| `lake --no-cache --wfail build` | Passed, including the review modules |
| Scalar with bundled Std | 6 compiled, 6 replayed |
| Full including the upstream proof | 30 compiled, 30 replayed, wrapper type comparison passed |
| Isolated without the upstream proof | 22 compiled, 22 replayed |

The 35 named axiom reports in the full run use subsets of `propext`, `Classical.choice` and `Quot.sound`. The replay groups overlap. See the [checker output](checks.txt) and [scope of the checks](VERIFY.md).

## Frame caller

The integration build compared `Frame.orthogonal` with `Frame.orthogonal_four` and reported definitionally equal types. The [interface transcript](../integration/records/interface.txt) includes the axiom report for the new declaration. It names only propext, Classical.choice and Quot.sound. The [module inventory](../integration/records/modules.tsv) records SHA-256 hashes for this full comparison on the test machine. Its [106 replay lines](../integration/records/full-replay.txt) were checked against the expected module names and the successful checker exit status.

For the separate isolated run, `integration/check_frame.py --isolated --jobs 2 --replay` used clean temporary directories and the pinned prebuilt packages. It kept Frame.step and removed the original Frame.orthogonal, the upstream orthogonal_of_steps and the old polarization cost proof. The names from the two runs overlap. No full recursive replay of Lean or Mathlib is included.

All 105 isolated modules compiled and replayed successfully. The [isolated transcript](../integration/records/isolated.txt) contains the build names and replay names as well as the axiom report. As above, replay used leanchecker from the same Lean distribution.
