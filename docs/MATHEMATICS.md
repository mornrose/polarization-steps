# The finite feasibility test

Fix an integer $n\ge 0$, a separation $b>0$, a common scaling exponent $k\ge0$ and a target margin $g\ge0$. Write $t_0=0$ and $d_j=t_{j+1}-t_j$. The singular exponent $a$ and the weights $t_j$ are unknown. The geometric example uses

$$
H=\varepsilon^{-a}z+\sum_{j=0}^n\varepsilon^{t_j}L_j,
\qquad X=\varepsilon^k\xi+\varepsilon^{k+b}\zeta,
\qquad 0<\varepsilon\le1.
$$

Here $n$ counts changes of divisor. In the geometric Lean files, the binder named `n` instead denotes the ambient rank. The general theorem below is scalar. Only one choice of parameters is implemented in the geometric proof.

## From costs to inequalities

After the isotropic term vanishes, the mixed term has exponent $2k+b$ and the other square has exponent $2k+2b$. To gain a margin $g$, each error term should have exponent at least $2k+b+g$. The pure square then asks for $g\le b$.

The first type of product contains the fibre. Its smaller inner coefficient exponent is $k+a-d_j$, and the degree costs a factor $\varepsilon^{-a}$. The second type is available only to the second class. Its coefficient exponent is $k+b-d_j$, and the scaled divisor contributes $\varepsilon^{t_{j+1}}$ to the degree. The terminal degree is bounded by a constant times $\varepsilon^{-a}$. Thus the five constraints are

$$
\begin{aligned}
d_j &\le a+k, & d_j &\le b+k,\\
a-2d_j &\ge b+g, & 2b+t_j-d_j &\ge b+g,\\
t_n &\ge a+b+g.
\end{aligned}
$$

The first line enforces the unit bound on inner coefficients. The common factor shifts all quadratic exponents by $2k$, so the last three inequalities do not depend on $k$. See [Scaled](../Polarization/Scalar/Scaled.lean) for the original exponents and the two directions of this algebraic reduction.

## Eliminating the free exponent

For zero steps the terminal inequality contradicts $t_0=0$. For one step, $t_1\ge a+b+g$ contradicts $2t_1\le a-b-g$. Now put $n=m+2$ and

$$
c=b-g,\qquad u=b+k,\qquad z_0=2(b+g).
$$

**Necessity.** The last two increments sum to at most $a-b-g$. Subtract this from the terminal requirement to get $t_m\ge z_0$. Each earlier increment is constrained by

$$
t_{j+1}\le 2t_j+c,\qquad t_{j+1}\le t_j+u.
$$

After using the first bound $i$ times and the second $m-i$ times, one obtains

$$
z_0\le (2^i-1)c+(m-i)u\quad(0\le i\le m).
$$

Strict increase at the first step gives $c>0$.

**Sufficiency.** Suppose all cuts hold and $c>0$. Set $v=\min(u,z_0)$. Substituting $v$ for $u$ preserves every cut. If the cap was lowered, each cut with $i<m$ already contains at least one copy of $z_0$. The last cut is unchanged. Choose

$$
x_0=0,\qquad x_{j+1}=\min(2x_j+c,x_j+v).
$$

Its successive increments are $\min(2^j c,v)$. They double until they hit the cap and then stay there. Equivalently, $x_m$ is the minimum of the cuts with cap $v$. Indeed, all cuts bound $x_m$ from above and changing rules at the first capped increment realizes one of them. Consequently $x_m\ge z_0\ge v$ and the next two increments are both $v$.

Take $t_j=x_j$ and $a=b+g+2v$. The bound $d_j\le v$ handles the first-type cost and both coefficient caps. The recurrence handles the second-type cost and $x_{m+2}\ge z_0+2v$ handles the terminal term. Since $c,v>0$, all increments are positive.

The Lean proof works without division. [min_formula and realize](../Polarization/Scalar/Frontier.lean) prove the cut identity and construct the weights. [strict_frontier](../Polarization/Scalar/Complete.lean) includes the short lengths. The earlier [frontier](../Polarization/Scalar/Frontier.lean) only requires nonnegative weights and assumes $g\le b$. At $g=b$ its last cut is impossible. Hence insisting on strict increase does not reduce the feasible region on this domain.

## Four and six steps

At four steps the three right sides are $2u$, $c+u$, $3c$. Comparing them with $z_0$ gives $5g\le b$ and $3g\le k$. The first cut follows from the other two. In particular, a positive margin at four steps requires nonzero scaling.

For $g>0$ and $b=5g$, the full boundary family has increments $(4g,8g,d,d)$, singular exponent $a=6g+2d$ and

$$
8g\le d\le\min(16g,5g+k).
$$

[The four-step note, Proposition 6](https://github.com/Kyf-eng/gln-informalization/blob/v0.2/paper/v02/certificate.tex) describes the family before imposing a fixed scaling budget. The additional ceiling $d\le 5g+k$ comes from the unit cap. The Lean statement [four_boundary](../Polarization/Scalar/Complete.lean) checks both directions. At $g=1$ and $k=3$ only $d=8$ survives.

At six steps set $k=0$. The cut $i=2$ reads $2(b+g)\le3(b-g)+2b$, hence $5g\le3b$. This inequality implies every other cut. [six_unscaled](../Polarization/Scalar/Example.lean) verifies the equivalence. At $b=5$, $g=3$ one witness is $a=18$ and $t=(0,2,6,11,16,21,26)$.

## The geometric instance

For the concrete four-step construction the two classes keep upstream product labels $0$ and $3$, which control which products they may use. Their actual amplitude exponents are $3$ and $8$. These are different roles. See [the product definition](../vendor/GaussianModel/AllRanks/HodgeSign/PolarisationCost.lean) and [the four-step bounds](../Polarization/Geometry/FourStep.lean).

The proof assumes the upstream class algebra and divisor hypotheses, including the square-zero fibre, vanishing against the fibre, polynomial generation, the four transition hypotheses and a zero self-pairing for the first class. [FourCost](../Polarization/Geometry/FourCost.lean) uses the square-zero relation to control degrees. [FourEnd](../Polarization/Geometry/FourEnd.lean) applies the sign estimate, compares exponents $11,12,16$ and varies the conjugated second class to force the pairing to vanish. [Four](../Polarization/Geometry/Four.lean) chooses the five divisors and corrects the last one by a majorant. The geometric input consists of hypotheses to the theorem. This repository contains no proof that a particular automorphic representation supplies them.
