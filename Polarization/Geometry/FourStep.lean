-- SPDX-License-Identifier: Apache-2.0
-- Derived from constantterm/gln at 9924a353b78b. Modified for the four-step proof.
import GaussianModel.AllRanks.HodgeSign.PolarisationCost

/-!
Modified from constantterm/gln, GaussianModel/AllRanks/HodgeSign/PolarisationCost.lean
at 9924a353b78b2920c20fdf585ae0e302d6206451, especially `smul_mem_terms`.
We keep the original admissible product tags and the original unit bound on
the scalar. The weights of the two classes are now ε³ and ε⁸.
-/

namespace Grand.HodgeSignConclusion.Four

open Limit Pointwise Filter ComplexConjugate Finset

variable {n j w : ℕ} {P : Type} [Classes n P] {z H H₀ H' : P → ℝ} {y : Class P} {ε d : ℝ}

/-- The five successive exponents are 0, 4, 12, 20, 28. -/
def t (j : ℕ) : ℕ := if j = 0 then 0 else 8 * j - 4

theorem smul_mem_terms {q : ℕ} (hw : (w = 0 ∧ q = 3) ∨ (w = 3 ∧ q = 8)) (hj : j < 4)
    (hn : n ≠ 0) (hz : IsConvex z) (z0 : ∀ p, 0 ≤ z p) (ε0 : 0 < ε) (ε1 : ε ≤ 1)
    (d0 : 0 ≤ d) (hd : deg H z ≤ d)
    (a : IsConvex fun p => H p - ε⁻¹ ^ 22 * z p)
    (b : IsConvex fun p => H p - H₀ p)
    (c : IsConvex fun p => H p - ε ^ t (j + 1) * H' p)
    (h : y ∈ admissibleProducts z w H₀ H') :
    ((ε ^ q * ε ^ t j : ℝ) : ℂ) • y ∈ terms H (d * ε ^ 12) := by
  have le (k : ℕ) : |ε ^ k| ≤ 1 := (abs_of_pos (pow_pos ε0 k)).trans_le (pow_le_one₀ ε0.le ε1)
  have tz := tame_of_dominates hz.dominates
  have step : t (j + 1) ≤ t j + 8 := by unfold t; split_ifs <;> omega
  rcases h with ⟨_, rfl, _, ⟨_, ⟨u, hu, rfl⟩, y, hy, rfl⟩, rfl⟩ | ⟨_, ⟨D, ⟨rfl, hD, l⟩, rfl⟩, y, hy, rfl⟩
  · -- The square of the coefficient pays for the ε⁻²² factor in the degree.
    let A := q + 22 + t j - t (j + 1)
    have ha : 17 ≤ A := by unfold A; omega
    have he : ε ^ q * ε ^ t j = ε ^ A * (ε⁻¹ ^ 22 * ε ^ t (j + 1)) := by
      have eq : q + t j + 22 = A + t (j + 1) := by unfold A; omega
      rw [inv_pow, ← mul_assoc, ← div_eq_mul_inv, div_mul_eq_mul_div,
        eq_div_iff (by positivity), ← pow_add, ← pow_add, ← pow_add, eq]
    refine ⟨ε ^ A, fun p => ε⁻¹ ^ 22 * z p, (cls fun p => ε ^ t (j + 1) * u p) * y,
      ?_, le _, fun p => mul_nonneg (by positivity) (z0 p),
      (hz.const_mul (by positivity)).dominates.mono a, ?_, ?_⟩
    · rw [← mul_pow_sub_one hn]
      exact Set.mul_mem_mul ⟨_, (Dominates.const_mul hu (by positivity)).mono c, rfl⟩ (gen_pow_mono b _ hy)
    · grw [deg_smul tz, hd, pow_le_pow_of_le_one ε0.le ε1 ha]
      exact le_of_eq (by field_simp)
    · rw [he]
      simp only [cl_smul tz, cl_smul (tame_of_dominates hu), smul_mul_assoc, mul_smul_comm]
      match_scalars; ring
  · -- Retain the full factor ε^(t (j+1)) in the comparison divisor.
    have hq : q = 8 := by omega
    let B := q + t j - t (j + 1)
    have hb : 12 ≤ B * 2 + t (j + 1) := by unfold B t; split_ifs <;> omega
    have he : ε ^ q * ε ^ t j = ε ^ B * ε ^ t (j + 1) := by
      have eq : q + t j = B + t (j + 1) := by unfold B; omega
      rw [← pow_add, ← pow_add, eq]
    have hpos : 0 ≤ ε ^ t (j + 1) := by positivity
    have dD := (hD.const_mul hpos).mono c
    have dz := (hz.const_mul hpos).dominates
    refine ⟨ε ^ B, _, y, gen_pow_mono b _ hy, le _, fun p => mul_nonneg hpos (l p).1, dD, ?_, ?_⟩
    · grw [deg_mono dD dz fun p => mul_le_mul_of_nonneg_left (l p).2 hpos, deg_smul tz, hd]
      rw [← pow_mul, ← mul_assoc, ← pow_add, mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ε0.le ε1 hb) d0
    · rw [he]
      simp only [cl_smul (tame_of_dominates hD), smul_mul_assoc]
      match_scalars; ring

end Grand.HodgeSignConclusion.Four

#print axioms Grand.HodgeSignConclusion.Four.smul_mem_terms
