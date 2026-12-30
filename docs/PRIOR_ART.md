# Prior work and scope

Review date: 30 December 2026. The four-step construction and its sharp four-step margin have a direct public precedent. We make no priority claim.

## The closest comparisons

| Source | What overlaps | What this repository checks |
|---|---|---|
| [constantterm/gln, original proof](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/AllRanks/HodgeSign/DivisorPolynomials.lean#L144-L165) | The orthogonality conclusion, class algebra, divisor controls and proof architecture. The statement supplies a step hypothesis at all natural indices. Its proof uses twelve transitions. | We retain the ambient interface and prove a version assuming the step hypothesis only at indices 0 through 3. |
| [Joseph M. Shunia, *The anonymous proof of the Grand Riemann hypothesis*, Proposition 9.5 and the following paragraph](https://hexagonmath.org/pdf/2612.11294v1#page=30) | Five equal increments of four, retaining the degree factor of the scaled effective divisor. The minimality observation is restricted to the equal-spacing comparison. | Variable increments and a prescribed common scaling are allowed. |
| [GLn Informalization Project, *Four steps for an asymmetric orthogonality test*, v0.2](https://github.com/Kyf-eng/gln-informalization/releases/tag/v0.2) | Theorem 3 gives a schedule for every length at least four. Lemma 5 and its example give the same common scaling, four increments and cost table. Proposition 6 gives the sharp four-step margin and the equality family. | We check a concrete four-step proof in the upstream Lean interface, formalize the boundary with a fixed scaling budget, and solve the feasibility question for every length and prescribed scaling. |

The v0.2 note was released on 30 December 2026 at [commit 908fef56](https://github.com/Kyf-eng/gln-informalization/commit/908fef56a17157a1b1a22891505a4787992245bb). Its [review](https://github.com/Kyf-eng/gln-informalization/blob/v0.2/review/four-steps.md) describes its checks. The [v0.3 candidate](https://github.com/Kyf-eng/gln-informalization/releases/tag/v0.3) concerns a separate question about partial Euler products.

## Matching notation and quantifiers

In the v0.2 [polarization argument](https://github.com/Kyf-eng/gln-informalization/blob/v0.2/paper/tr/polarisation.tex) the letter $k$ denotes length. We use $n$ for that quantity. Their $w$ is our $b$, their $\delta$ is our $g$, and their maximum jump $m$ is distinct from our $n-2$. In our model $k$ denotes the exponent of the common scaling.

- The [scaling example](https://github.com/Kyf-eng/gln-informalization/blob/v0.2/paper/v02/scaling.tex) has $a=22$, $b=5$, $k=3$ and successive increments $4,8,8,8$. Both treatments obtain the same five levels and the same powers for the mixed term, the error budget and the pure square.
- Their [margin proof](https://github.com/Kyf-eng/gln-informalization/blob/v0.2/paper/v02/certificate.tex) gives $5g\le b$ and a lower bound of $3g$ on the excess of the maximum increment over $b$. With a prescribed cap this already implies $3g\le k$. The fixed-scale four-step inequalities are very close to this calculation.
- A witness valid at each length does not classify every feasible choice of $(n,b,g,k)$. The additional question here asks for necessity and sufficiency with all four parameters fixed. We did not locate the exact all-length cut test or this Lean implementation in the sources reviewed. This is a bounded search result.
- The recurrence is elementary. With $A(x)=2x+c$ and $B(x)=x+u$, one has $B(A(x))\le A(B(x))$ for $u\ge0$. Sorting a fixed number of uses of each map already explains the form of a cut. Related work on ordering compositions includes [Kawase, Makino and Seimi](https://arxiv.org/abs/1601.05480) and [Kubo, Makino and Sakamoto](https://arxiv.org/abs/2402.10451). We do not claim the exchange principle as a new algorithm.

## What is formalized

The four-step geometric theorem is an adaptation of [PolarisationCost](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/AllRanks/HodgeSign/PolarisationCost.lean) and DivisorPolynomials. It works with the Lean premises of those modules. We have not formalized every premise or argument of the GLn Informalization note. The R09 supplement proves the common-scaling transport for an arbitrary polynomially bounded inner cap in the upstream algebra. The R11 supplement takes the output form of Frame.step as input. The rest of the book and its arithmetic applications are outside this project.

The standalone scalar proof and the concrete geometric argument originated in an AI-assisted research project. During comparison we added the strict-increment theorem, the four-step equality-family check following v0.2 Proposition 6, the six-step specialization and the schedule identity. No text or code from the GLn Informalization project is vendored.
