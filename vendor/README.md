# Upstream source

The 16 Lean files here come from [GaussianModel/AllRanks](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/AllRanks) in the anonymous project constantterm/gln. They consist of nine files under Limit and seven under HodgeSign. See the [license](../LICENSE) and [notice](../NOTICE).

The original bytes were compared to the pinned raw files. [manifest.json](manifest.json) gives the original and distributed SHA-256 digests. Twelve files are unchanged. [compat.patch](compat.patch) records all four changed files, including their change notices.

| File | Local change for 4.37.1 |
|---|---|
| Limit/BoundedFamilies.lean | Replace one unused binder with an underscore. |
| Limit/TameDivisors.lean | Give the type parameter of the conjugation equivalence explicitly. |
| HodgeSign/ComplexClasses.lean | Mark the definition of gen noncomputable. |
| HodgeSign/PolarisationCost.lean | Mark the definition of admissibleProducts noncomputable. |

The upstream snapshot used Lean 4.34.1. The Lake library setting allowNonModules preserves the original import style. The distribution includes no compiled objects. Use this subset as a standalone project. Its GaussianModel module names coincide with the corresponding upstream names.
