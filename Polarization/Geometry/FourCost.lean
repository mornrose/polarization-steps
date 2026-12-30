-- SPDX-License-Identifier: Apache-2.0
-- Derived from constantterm/gln at 9924a353b78b. Modified for the four-step proof.
import Polarization.Geometry.FourStep
/- Adapted from constantterm/gln, HodgeSign/PolarisationCost.lean (Apache-2.0).
   Four instead of twelve transitions. The admissible label w and the
   actual scaling exponent q play different roles. See also FourStep. -/
namespace Grand.HodgeSignConclusion.Four
open Limit Pointwise Filter ComplexConjugate Finset
variable {n j w : ℕ} {P : Type} [Classes n P] {z H H₀ H₁ H' H'' : P → ℝ} {y : Class P} {ε e d : ℝ}

noncomputable def pol (z : P → ℝ) (L : ℕ → P → ℝ) (ε : ℝ) (p : P) : ℝ := ε⁻¹ ^ 22 * z p + ∑ j ∈ range 5, ε ^ t j * L j p

structure Ladder (z : P → ℝ) (L : ℕ → ℕ → P → ℝ) : Prop where
  dim : n ≠ 0
  fibre : IsConvex z
  nonneg (p) : 0 ≤ z p
  square : cls z * cls z = 0
  convex (i j : ℕ) : IsConvex (L i j)
  sized (j : ℕ) : Sized nat fun i => L i j
  last (i p) : 0 ≤ L i 4 p

structure Climbs (z : P → ℝ) (L : ℕ → ℕ → P → ℝ) (w : ℕ) (ξ : Class P) : Prop where
  fibre : cls z * ξ = 0
  first : Spans nat (fun i => gen (L i 0) ^ n) fun _ => ξ
  step : ∀ j ∈ range 4, Spans nat (fun i => admissibleProducts z w (L i 0) (L i (j + 1))) fun i => cls (L i j) * ξ

variable {L : ℕ → ℕ → P → ℝ} {ξ ζ : Class P}

theorem Climbs.conj (h : Climbs z L w ξ) (c : ℂ) : Climbs z L w (c • star ξ) where
  fibre := by rw [mul_smul_comm, ← star_cl, ← star_mul', h.1, star_zero, smul_zero]
  first := (h.2.star fun _ _ => star_of_mem_gen_pow).smul (.const c)
  step j hj := (((h.3 j hj).star fun _ _ => star_eq_self_of_mem_polarisationSet).smul (.const c)).congr fun i => by rw [mul_smul_comm, star_mul', star_cl]

namespace Ladder

variable (h : Ladder z L)
include h

theorem convex_sum (ε0 : 0 < ε) (i s) : IsConvex fun p => ∑ j ∈ s, ε ^ t j * L i j p := .sum fun j _ => (h.convex i j).const_mul (by positivity)

theorem convex_pol (ε0 : 0 < ε) (i) : IsConvex (pol z (L i) ε) := (h.fibre.const_mul (by positivity)).add (h.convex_sum ε0 i _)

theorem convex_sub (ε0 : 0 < ε) (i) (hj : j ≤ 4) : IsConvex fun p => pol z (L i) ε p - ε ^ t j * L i j p :=
  ((h.fibre.const_mul (c := ε⁻¹ ^ 22) (by positivity)).add (h.convex_sum ε0 i ((range 5).erase j))).congr fun p => by
    rw [sum_erase_eq_sub (mem_range_succ_iff.2 hj), pol, add_sub_assoc]

theorem degrees : ∃ d : ℕ → ℝ, Bounded nat d ∧ (∀ i, 1 ≤ d i) ∧
    ∀ i, ∀ ε ∈ Set.Ioc 0 1, deg (pol z (L i) ε) z ≤ d i ∧ ε ^ 22 * deg (pol z (L i) ε) (L i 4) ≤ d i := by
  let R (a : ℕ × Set.Ioc (0 : ℝ) 1) := nat a.1
  have bL (j) : Bounded R fun a => cls (L a.1 j) :=
    (Std.reg (𝓢 := thin nat all fun _ => majorant) ⟨(h.convex · j), h.sized j, h.sized j⟩).mild.bounded.comp Prod.fst
  have bε : Bounded R fun a => a.2.1 := .of_le_const 1 fun a => (abs_of_pos a.2.2.1).trans_le a.2.2.2
  obtain ⟨b, bb, eb⟩ : ∃ b, Bounded R b ∧ ∀ a, cls (pol z (L a.1) a.2.1) = ((a.2.1⁻¹ ^ 22 : ℝ) : ℂ) • cls z + b a := by
    refine ⟨_, .sum (s := range 5) fun j _ => bounded_smul (bε.pow (t j)).ofReal (bL j), fun ⟨i, ε, ε0, _⟩ => ?_⟩
    have tame {u : P → ℝ} (h : IsConvex u) := tame_of_dominates h.dominates
    unfold pol
    rw [cl_add (tame (h.fibre.const_mul (by positivity))) (tame (h.convex_sum ε0 i _)), cl_smul (tame h.fibre), cl_sum fun j => tame ((h.convex i j).const_mul (by positivity))]
    simp only [cl_smul (tame (h.convex _ _))]
  have pow (c : ℂ) (b : Class P) (k : ℕ) : (c • cls z + b) ^ (k + 1) = b ^ (k + 1) + c • (cls z * ((k + 1) * b ^ k)) := by
    induction k with
    | zero => simp [add_comm]
    | succ k ih =>
      rw [pow_succ, ih]
      simp only [Algebra.smul_def, Nat.cast_succ]
      linear_combination algebraMap ℂ _ c ^ 2 * (k + 1) * b ^ k * h.square
  obtain ⟨k, hk⟩ : ∃ k, 2 * n - 1 = k + 1 := ⟨2 * n - 2, by have := h.dim; omega⟩
  have h1 : Bounded R fun a => cls z * cls (pol z (L a.1) a.2.1) ^ (2 * n - 1) := by
    simp only [eb, hk, pow, mul_add, mul_smul_comm, ← mul_assoc, h.square, zero_mul, smul_zero, add_zero]
    fun_prop
  have h2 : Bounded R fun a => ((a.2.1 ^ 22 : ℝ) : ℂ) • (cls (L a.1 4) * cls (pol z (L a.1) a.2.1) ^ (2 * n - 1)) := by
    have (a : Set.Ioc (0 : ℝ) 1) : a.1 * a.1⁻¹ = 1 := mul_inv_cancel₀ a.2.1.ne'
    simp only [eb, hk, pow, mul_add, mul_smul_comm, smul_add, smul_smul, ← Complex.ofReal_mul, ← mul_pow, this]
    exact (bounded_smul (bε.pow 22).ofReal (by fun_prop)).add (bounded_smul (.const _) (by fun_prop))
  obtain ⟨C, hC⟩ := ((bounded_num h1).norm.max (bounded_num h2).norm).exists_le
  refine ⟨_, Bounded.self.big.pow C, fun i => one_le_pow₀ (one_le_big _), fun i ε hε => ?_⟩
  obtain ⟨a, b⟩ := max_le_iff.1 (hC ⟨i, ε, hε⟩)
  exact ⟨(Complex.re_le_norm _).trans a, by simpa only [map_smul, smul_eq_mul, Complex.re_ofReal_mul, deg] using (Complex.re_le_norm _).trans b⟩

theorem cost {q : ℕ} (hw : (w = 0 ∧ q = 3) ∨ (w = 3 ∧ q = 8)) (c : Climbs z L w ξ) : ∃ N, Bounded nat N ∧ ∀ ε d : ℕ → ℝ, (∀ i, ε i ∈ Set.Ioc 0 1) → (∀ i, 0 ≤ d i) →
    (∀ i, deg (pol z (L i) (ε i)) z ≤ d i ∧ ε i ^ 22 * deg (pol z (L i) (ε i)) (L i 4) ≤ d i) →
    (Within nat N (fun i => gen (pol z (L i) (ε i)) ^ n) fun i => ((ε i ^ q : ℝ) : ℂ) • ξ) ∧
    Within nat N (fun i => terms (pol z (L i) (ε i)) (d i * ε i ^ 12)) fun i => cls (pol z (L i) (ε i)) * ((ε i ^ q : ℝ) : ℂ) • ξ := by
  obtain ⟨N₀, b₀, w₀⟩ := c.first.out
  choose! N bN wN using fun j hj => (c.step j hj).out
  refine ⟨_, b₀.max ((Bounded.sum bN).add b₀), fun ε d hε d0 hd => ?_⟩
  have ε0 (i) := (hε i).1
  have le (i) (k : ℕ) := pow_le_one₀ (n := k) (ε0 i).le (hε i).2
  have bε : Bounded nat ε := .of_le_const 1 fun i => (abs_of_pos (ε0 i)).trans_le (hε i).2
  have above (i) : IsConvex fun p => pol z (L i) (ε i) p - L i 0 p := by simpa [t] using h.convex_sub (ε0 i) i (Nat.zero_le 4)
  have tame {u : P → ℝ} (h : IsConvex u) := tame_of_dominates h.dominates
  constructor
  · refine (w₀.smul_left (bε.pow q).ofReal fun i y hy => ?_).mono (fun _ => le_max_left _ _) fun i => gen_pow_mono (above i) n
    rw [← mul_pow_sub_one h.dim] at hy ⊢
    obtain ⟨_, ⟨u, hu, rfl⟩, y, hy, rfl⟩ := hy
    rw [← smul_mul_assoc, ← cl_smul (tame_of_dominates hu)]
    exact Set.mul_mem_mul ⟨_, Dominates.shrink hu ((abs_of_pos (pow_pos (ε0 i) q)).trans_le (le i q)), rfl⟩ hy
  refine (Within.mono (.add (.sum fun j hj => (wN j hj).smul_left ((bε.pow q).mul (bε.pow (t j))).ofReal fun i y hy => ?_)
    (w₀.mul_left (X' := fun i => ((ε i ^ q * ε i ^ 28 : ℝ) : ℂ) • cls (L i 4)) ?_ fun i y hy => ?_)) (fun _ => le_max_right _ _) fun _ => subset_rfl).congr fun i => ?_
  · exact smul_mem_terms hw (mem_range.1 hj) h.dim h.fibre h.nonneg (ε0 i) (hε i).2 (d0 i) (hd i).1
      ((h.convex_sum (ε0 i) i (range 5)).congr fun p => by simp only [pol, add_sub_cancel_left]) (above i) (h.convex_sub (ε0 i) i (mem_range.1 hj)) hy
  · exact bounded_smul ((bε.pow q).mul (bε.pow 28)).ofReal (Std.reg (𝓢 := thin nat all fun _ => majorant) ⟨(h.convex · 4), h.sized 4, h.sized 4⟩).mild.bounded
  · have p := ε0 i
    refine ⟨ε i ^ q, fun p => ε i ^ 28 * L i 4 p, y, gen_pow_mono (above i) n hy, (abs_of_pos (pow_pos p q)).trans_le (le i q),
      fun p => mul_nonneg (by positivity) (h.last i p), ((h.convex i 4).const_mul (by positivity)).dominates.mono (show IsConvex (fun a => pol z (L i) (ε i) a - ε i ^ 28 * L i 4 a) from h.convex_sub p i (le_refl 4)), ?_, ?_⟩
    · have := d0 i
      have hq : 3 ≤ q := by omega
      have ge : ε i ^ q ≤ ε i ^ 3 := pow_le_pow_of_le_one (ε0 i).le (hε i).2 hq
      calc _ = (ε i ^ q) ^ 2 * ε i ^ 6 * (ε i ^ 22 * deg (pol z (L i) (ε i)) (L i 4)) := by rw [deg_smul (tame (h.convex i 4))]; ring
           _ ≤ (ε i ^ 3) ^ 2 * ε i ^ 6 * d i := by grw [(hd i).2, ge]
           _ = _ := by ring
    · simp only [cl_smul (tame (h.convex i 4)), smul_mul_assoc, Complex.ofReal_mul, mul_smul]
  · have p := ε0 i
    unfold pol
    rw [cl_add (tame (h.fibre.const_mul (by positivity))) (tame (h.convex_sum p i _)), cl_smul (tame h.fibre), cl_sum fun j => tame ((h.convex i j).const_mul (by positivity)),
      sum_range_succ _ 4, mul_smul_comm]
    simp only [cl_smul (tame (h.convex _ _)), add_mul, sum_mul, smul_mul_assoc, c.fibre, smul_zero, zero_add, smul_add, smul_sum, Complex.ofReal_mul, mul_smul]
    rfl

end Ladder
end Grand.HodgeSignConclusion.Four
#print axioms Grand.HodgeSignConclusion.Four.Ladder.cost
