-- SPDX-License-Identifier: Apache-2.0
-- Derived from constantterm/gln at 9924a353b78b. Modified for the four-step proof.
-- Modified from HodgeSign/PolarisationCost.lean for the four-step ladder.
import Polarization.Geometry.FourCost

namespace Grand.HodgeSignConclusion.Four

open Limit Pointwise Filter ComplexConjugate Finset

variable {n : ℕ} {P : Type} [Classes n P] {z : P → ℝ}
  {L : ℕ → ℕ → P → ℝ} {ξ ζ : Class P}

namespace Ladder

variable (h : Ladder z L)
include h

-- The cross term carries exponent 3 + 8 = 11, one order below the cost.
-- The isotropic term vanishes, and 2 * 8 = 16 gives room for the last square.
theorem cross_nonneg (a : Climbs z L 0 ξ) (b : Climbs z L 3 ζ) (iso : num (ξ * star ξ) = 0) : 0 ≤ (-1) ^ n * (num (ξ * star ζ)).re := by
  by_contra! neg
  obtain ⟨c, hc⟩ := sign_within P
  obtain ⟨d, bd, d1, hd⟩ := h.degrees
  obtain ⟨N, bN, hN⟩ := h.cost (q := 3) (Or.inl ⟨rfl, rfl⟩) a
  obtain ⟨N', bN', hN'⟩ := h.cost (q := 8) (Or.inr ⟨rfl, rfl⟩) b
  set x := (-1) ^ n * (num (ξ * star ζ)).re with hx
  obtain ⟨y, hy⟩ : ∃ y, y = (-1) ^ n * (num (ζ * star ζ)).re := ⟨_, rfl⟩
  obtain ⟨ε, hε, bi, small⟩ : ∃ ε : ℕ → ℝ, (∀ i, ε i ∈ Set.Ioc 0 1) ∧ (Bounded nat fun i => (ε i)⁻¹) ∧ ∀ i, ((big (N i + N' i) ^ c + 1) * d i + |y|) * ε i ≤ -x := by
    refine ⟨fun i => (big (((big (N i + N' i) ^ c + 1) * d i + |y|) / -x))⁻¹, fun i => ⟨inv_pos.2 (big_pos _), inv_le_one_of_one_le₀ (one_le_big _)⟩, ?_, fun i => ?_⟩
    · simp only [inv_inv]; fun_prop
    · rw [mul_inv_le_iff₀ (big_pos _), ← div_le_iff₀' (neg_pos.2 neg)]
      exact le_big _
  have ε0 (i) := (hε i).1
  have d0 (i) := zero_lt_one.trans_le (d1 i)
  have bε : Bounded nat ε := .of_le_const 1 fun i => (abs_of_pos (ε0 i)).trans_le (hε i).2
  obtain ⟨a1, a2⟩ := hN ε d hε (fun i => (d0 i).le) fun i => hd i _ (hε i)
  obtain ⟨b1, b2⟩ := hN' ε d hε (fun i => (d0 i).le) fun i => hd i _ (hε i)
  have sized (k) : Sized nat fun i p => ∑ j ∈ range k, ε i ^ (t j) * L i j p := by
    induction k with
    | zero => exact .zero
    | succ k ih => simpa only [sum_range_succ] using ih.add ((h.sized k).smul (bε.pow (t k)))
  obtain ⟨i, hi⟩ := (hc (fun i => h.convex_pol (ε0 i) i) (((mild_const (tame_of_dominates h.fibre.dominates)).sized.smul (bi.pow 22)).add (sized 5))
    ((bounded_smul (bε.pow 3).ofReal (.const ξ)).add (bounded_smul (bε.pow 8).ofReal (.const ζ))) (bN.add bN').big (fun _ => two_le_big _)
    (by simpa only [mul_inv, inv_pow] using (Bounded.inv_of_le zero_lt_one d1).mul (bi.pow 12)) (fun i => mul_pos (d0 i) (pow_pos (ε0 i) 12))
    ((a1.add b1).mono (fun _ => le_big _) fun _ => subset_rfl) (((a2.add b2).mono (fun _ => le_big _) fun _ => subset_rfl).congr fun _ => mul_add ..)).exists
  have swap : (num (ζ * star ξ)).re = (num (ξ * star ζ)).re := by rw [← star_star ζ, ← star_mul, num_star]; simp
  simp only [star_add, star_smul, Complex.star_def, Complex.conj_ofReal, mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
    map_add, map_smul, iso, smul_eq_mul, mul_zero, Complex.add_re, Complex.re_ofReal_mul, swap, zero_add] at hi
  have p := ε0 i
  have h1 := mul_le_mul_of_nonneg_left (small i) (pow_pos p 11).le
  have h2 : ε i ^ 16 * y ≤ ε i ^ 12 * |y| := by grw [← pow_le_pow_of_le_one p.le (hε i).2 (show 12 ≤ 16 by simp), ← le_abs_self]
  have h3 := mul_neg_of_pos_of_neg (pow_pos p 11) neg
  rw [hx] at h1 h3
  nth_rw 1 [hy] at h2
  linarith

theorem orthogonal (a : Climbs z L 0 ξ) (b : Climbs z L 3 ζ) (iso : num (ξ * star ξ) = 0) : num (ξ * ζ) = 0 := by
  have (c : ℂ) := h.cross_nonneg a (b.conj (star c)) iso
  simp only [star_smul, star_star, mul_smul_comm, map_smul, smul_eq_mul] at this
  by_contra ne
  have h1 := this (1 / num (ξ * ζ))
  have h2 := this (-1 / num (ξ * ζ))
  rw [div_mul_cancel₀ _ ne] at h1 h2
  rcases neg_one_pow_eq_or ℝ n with e | e
  · norm_num [e] at h2
  · norm_num [e] at h1

end Ladder

end Grand.HodgeSignConclusion.Four

#print axioms Grand.HodgeSignConclusion.Four.Ladder.orthogonal
