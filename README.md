# Polarization steps in Lean

**Lean 4.37.1** · **Mathlib [58f6e1ab](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf)** · **[Apache-2.0](LICENSE)**

This project answers two questions about a high-rank orthogonality argument in [constantterm/gln](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451).

1. **Which exponents work for a given number of steps?** A finite set of inequalities decides feasibility at any prescribed common scaling. The [Lean proof](Polarization/Scalar/Complete.lean) constructs weights whenever the test passes.
2. **Can four steps replace twelve in the upstream proof?** [Yes, at the level of this lemma.](Polarization/Geometry/Four.lean) We also checked the [actual Frame caller](integration/FrameFour.lean) with the old proof removed.

The four-step weights, common scaling and sharp four-step margin already appear in the [GLn Informalization Project’s v0.2 note](https://github.com/Kyf-eng/gln-informalization/releases/tag/v0.2). We make no priority claim. See [prior work](docs/PRIOR_ART.md) for the comparison with that note, Shunia’s five-step argument and the original Lean development.

## The finite test

Let $n$ be the number of transitions, $b>0$ the gap between the two class exponents, $k\ge 0$ the common scaling exponent and $g\ge 0$ the desired margin. We seek an exponent $a\ge 0$ and strictly increasing weights starting at $t_0=0$.

In the [termwise cost model](docs/MATHEMATICS.md), such weights exist **if and only if** $n\ge 2$, $g<b$ and, for $m=n-2$,

$$
2(b+g)\le (2^i-1)(b-g)+(m-i)(b+k)
\qquad\text{for every integer }0\le i\le m.
$$

The last two steps force a lower bound on where the first $m$ steps must arrive. Each choice of $i$ gives an upper bound on that same quantity. A recurrence realizes the minimum of the upper bounds.

| Case | Sharp condition | Lean declaration |
|---|---|---|
| Arbitrary length | All the inequalities above | [strict_frontier](Polarization/Scalar/Complete.lean) |
| Four steps | $5g\le b$ and $3g\le k$ | [scaled_four_iff](Polarization/Scalar/Scaled.lean) |
| Four steps at $b=5g$, $g>0$ | Increments $4g,8g,d,d$ with $8g\le d\le\min(16g,5g+k)$ and $a=6g+2d$ | [four_boundary](Polarization/Scalar/Complete.lean) |
| Six steps with $k=0$ | $5g\le 3b$ | [six_unscaled](Polarization/Scalar/Example.lean) |

Optimality is relative to the stated cost estimates. Other geometric arguments may admit different bounds.

## Four steps in the class algebra

The geometric proof uses $a=22$, $b=5$, $k=3$ and five levels $0,4,12,20,28$. The mixed term has exponent 11, every cost has exponent at least 12 and the remaining square has exponent 16.

Under the upstream algebra, divisor and approximation hypotheses, `Grand.HodgeSignConclusion.Four.orthogonal_of_steps` proves

$$
\operatorname{num}(\xi\,\xi^*)=0
\quad\Longrightarrow\quad
\operatorname{num}(\xi\,\zeta)=0
$$

using the recursive hypothesis only for $0\le j<4$. The [root module](Polarization.lean) checks that the concrete scalar and geometric schedules agree. The geometric theorem treats this specific schedule. The all-length result concerns the scalar inequalities.

### Three review questions

| Question from the GLn Informalization Project | What the Lean proof checks |
|---|---|
| [R09](https://github.com/Kyf-eng/gln-informalization/issues/9) | [One outer bound](Polarization/Geometry/R09.lean) works for both presentations before and after common scaling. |
| [R10](https://github.com/Kyf-eng/gln-informalization/issues/10) | [The three costs alone](Polarization/Scalar/R10.lean) imply the $1/5$ bound. Both extremal endpoints attain it. |
| [R11](https://github.com/Kyf-eng/gln-informalization/issues/11) | [Simultaneous choices and the final correction](Polarization/Geometry/R11.lean) preserve both classes’ earlier representations. |

See the [calculations](docs/REVIEW.md) and [Frame comparison](integration/README.md). The project checks a local implication under the stated hypotheses. It does not verify the full arithmetic development or claim a new proof of the Riemann hypothesis.

## Reproduce the checks

The quickest test needs Python 3.9+ and an installed Lean 4.37.1 toolchain. The six scalar modules use only the Lean distribution.

```sh
python3 scripts/check.py scalar --replay
```

The geometric proof uses the pinned Mathlib dependencies. These commands may download packages and compiled dependencies on a new machine.

```sh
lake exe cache get
lake build
python3 scripts/check.py all --replay
```

The [verification guide](docs/VERIFY.md) includes an offline path. The [local check record](docs/CHECKS.md) covers the 30-module build, the 22-module isolated build and two optional Frame tests. To cross-check the recorded Frame inventories without running Lean, use `python3 integration/audit_records.py`.

## Credits

The project grew from a human-directed investigation of the anonymous Lean library. ChatGPT and OpenAI Codex carried out substantial mathematical exploration, wrote and adapted proofs, ran checks and drafted the documentation. These are machine checks, with no claim of independent human peer review. The [notice](NOTICE), [vendor inventory](vendor/README.md) and [integration sources](integration/README.md) identify the upstream files and local changes.
