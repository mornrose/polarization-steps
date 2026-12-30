# Checks on the four-step argument

These are local, AI-assisted checks of [GLn Informalization Project v0.2](https://github.com/Kyf-eng/gln-informalization/releases/tag/v0.2), using the abstract class algebra of [constantterm/gln](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451). We read the note and the public review before preparing this comparison. In particular R10 is not a blind derivation.

## [R09](https://github.com/Kyf-eng/gln-informalization/issues/9) · Common scaling

**Yes. The original bound on length and outer coefficients still works.** In [Lemma 5](https://github.com/Kyf-eng/gln-informalization/blob/v0.2/paper/v02/scaling.tex), set $u=1/K$ pointwise, with $1\le K$ polynomially bounded. For finite approximants
$x=\sum\beta_j V_j$ and $y=\sum\beta'_j\alpha_j[D_j]U_j$, use

$$
ux=\sum (u\beta_j)V_j,\qquad
uy=\sum \beta'_j(u\alpha_j)[D_j]U_j.
$$

In the first presentation the outer coefficients shrink. In the second the outer coefficients and summands' divisor data stay fixed. The inner coefficients now satisfy $|u\alpha_j|\le1$ and their costs are at most $u^2\gamma$. Both index sets stay fixed. The new inverse threshold is $K^2/\gamma$. The two approximation residuals are multiplied by $u$. Writing $A=[H]$, the two errors used internally by [sign_within](../vendor/GaussianModel/AllRanks/HodgeSign/ComplexClasses.lean) satisfy

$$
A(ux)-uy=u(Ax-y),\qquad
(uX)(uX)^*-(ux)(ux)^*=u^2(XX^*-xx^*).
$$

Negligibility follows by bounded scalar multiplication. This avoids treating the size on classes as an ordinary homogeneous complex norm. The sign estimate for $uX$ cancels by $u^2>0$, preserving both the outer bound and the exponent of that bound.

[Lean R09](../Polarization/Geometry/R09.lean) proves this in `presentations`, `inverse_bound`, `negligible_defects`, `extend` and `sign_within_cap`. The general argument takes the same fixed polynomial bound on the two original presentations as an assumption. The separate theorem `uniform` proves its availability for the actual four-step construction, starting from `Four.Ladder` and the two `Four.Climbs` assumptions.

Here $X=\xi+\varepsilon^5\lambda\zeta^*$ and $Y=\varepsilon^3 X$. Take $K=\varepsilon^{-3}$ and $\gamma=d\varepsilon^6$. The effective inner exponents $1,-3,-3,-3$ become $4,0,0,0$. The new threshold is $d\varepsilon^{12}$. The order of quantifiers in `uniform` is important. First choose one $B$ and one degree majorant $d$, then allow any $0<\varepsilon_i\le1$ with polynomially bounded reciprocal and any phases $|\lambda_i|\le1$. All four presentations share $B$. The proof uses a direct representation of unscaled $X$, so it never attempts to enlarge the outer coefficients of a scaled approximation by $K$.

## [R10](https://github.com/Kyf-eng/gln-informalization/issues/10) · The sharp relative margin

**No. The three cost bounds alone force $5\delta\le w$.** Write $d_j=t_{j+1}-t_j$ and $t_0=0$. The first cost bound applied at the last two jumps gives $d_2+d_3\le a-w-\delta$. The terminal condition therefore gives $t_2\ge 2(w+\delta)$. The second cost bound gives $t_1\le w-\delta$ and $t_2\le 2t_1+w-\delta$. Consequently

$$
2(w+\delta)\le t_2\le3(w-\delta).
$$

This also forces $d_1\ge w+3\delta$. Equality in the margin bound forces $t_1=4\delta$, $t_2=12\delta$ and $d_2=d_3=m$. The first cost at $d_1$ and the second cost at $d_2$ then give $8\delta\le m\le16\delta$. Conversely all these choices work with $a=6\delta+2m$.

For the normalization $w=5$, $\delta=1$ the endpoints are as follows.

| $m$ | $a$ | Weights | Minimum common scaling exponent if the unit cap is also imposed |
|---:|---:|---|---:|
| 8 | 22 | 0, 4, 12, 20, 28 | 3 |
| 16 | 38 | 0, 4, 12, 28, 44 | 11 |

Both rows have minimum unscaled cost exponent 6. The upper endpoint meets the three costs but cannot use the lower endpoint's common factor $\varepsilon^3$. This distinguishes [Proposition 6](https://github.com/Kyf-eng/gln-informalization/blob/v0.2/paper/v02/certificate.tex) from the [fixed-cap boundary](../Polarization/Scalar/Complete.lean).

[Lean R10](../Polarization/Scalar/R10.lean) defines exactly the three families of cost bounds, imposing the first one pointwise on jumps. It contains no additional coefficient constraint. See `sandwich`, `sharp`, `required_jump`, `boundary` and `endpoints`. [The real-number corollary](../Polarization.lean) checks $\delta/w\le1/5$ for positive $w$. This concerns the stated estimates only.

## [R11](https://github.com/Kyf-eng/gln-informalization/issues/11) · Simultaneous selection and the last divisor

**The earlier representations survive.** Truncation alone gives no sign for the new final divisor. Keep $K_0,\ldots,K_3$ fixed and put

$$
M_i=\sup_p\frac{|K_{4,i}(p)|}{h(p)},\qquad L_{4,i}=K_{4,i}+M_i h.
$$

The positive majorant $h$ and the original size bound make the supremum finite and polynomially bounded in $i$. Then $L_{4,i}\ge0$ pointwise. The difference $L_{4,i}-K_{4,i}$ is convex, so any earlier domination survives. Pointwise positivity by itself would not imply the required convex domination.

| Part of the construction | Effect of the final correction |
|---|---|
| Initial representations | The same $K_0$ is used for both classes. |
| Steps 0, 1, 2 | Neither the input nor the next divisor changes. |
| Step 3 | The input is still $K_3$. The allowed target sets for both product labels grow by inclusion. The same sums, coefficient bounds and errors work. |
| Terminal contribution | The corrected $L_4$ is used in the polarization and the terminal cost estimate. It is convex, size-controlled and nonnegative. No fifth transition requires it to be standard. |

This keeps the *step* presentations intact. The combined polarization does change, and its degree bounds are established with the corrected divisor.

[Lean R11](../Polarization/Geometry/R11.lean) gives two ways to enter the proof. `Prefix.finish` uses only the first five controlled divisors and the four representations. `simultaneous` constructs a shared prefix from the two outputs of [Frame.step](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/AllRanks/HodgeSign/Primitive.lean#L39-L48). It first picks common levels, then intersects all four requirements on the initial divisor, then selects each next divisor for both classes while preserving domination of the initial one. `products` and `keep_within` justify the inclusion and preservation of a preassigned outer bound. `from_steps` completes orthogonality.

The [optional integration test](../integration/README.md) applies this theorem to the actual Frame.step outputs and checks the old and new Frame theorem types. This verifies the selection and repair argument in the precise Lean setting. It does not identify every hypothesis of the [prose version of Proposition 6.1.11](https://github.com/Kyf-eng/gln-informalization/blob/v0.2/paper/tr/frame.tex) with a Lean declaration or derive the local formulas from an automorphic construction.
