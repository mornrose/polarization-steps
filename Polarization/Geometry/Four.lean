-- SPDX-License-Identifier: Apache-2.0
-- Derived from constantterm/gln at 9924a353b78b. Modified for the four-step proof.
/-
Adapted from constantterm/gln, GaussianModel/AllRanks/HodgeSign/DivisorPolynomials.lean.
Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modification: use the four-step ladder and require the step premise only for j < 4.
-/
import Polarization.Geometry.FourEnd
import GaussianModel.AllRanks.HodgeSign.DivisorPolynomials

namespace Grand.HodgeSignConclusion.Four

open Limit Pointwise Filter

variable {n : ℕ} {P : Type} [Classes n P] {z : P → ℝ}

theorem orthogonal_of_steps (hn : n ≠ 0) (hz : IsConvex z) (z0 : ∀ p, 0 ≤ z p) (zz : cls z * cls z = 0) (𝓢 : ℕ → Space P nat) {ξ ζ : Class P}
    (zξ : cls z * ξ = 0) (zζ : cls z * ζ = 0) (pξ : Poly (𝓢 0) n fun _ => ξ) (pζ : Poly (𝓢 0) n fun _ => ζ)
    (step : ∀ j, j < 4 → ∀ᶠ H₀ in large (𝓢 0), ∀ H, Std (𝓢 j) H →
      (StandardDivisorBound z 0 H₀ (𝓢 (j + 1)) fun i => cls (H i) * ξ) ∧ StandardDivisorBound z 3 H₀ (𝓢 (j + 1)) fun i => cls (H i) * ζ)
    (iso : num (ξ * star ξ) = 0) : num (ξ * ζ) = 0 := by
  obtain ⟨H₀, s₀, pξ, pζ, step⟩ := exists_std (Eventually.and pξ (Eventually.and pζ ((Finset.range 4).eventually_all.2 fun j hj => step j (Finset.mem_range.1 hj))))
  have next (j) (hj : j ∈ Finset.range 4) (H) (s : Std (𝓢 j) H) : ∃ H', Std (𝓢 (j + 1)) H' ∧ _ := Eventually.and (step j hj H s).1 (step j hj H s).2
  choose! f sf hf using next
  let K (j : ℕ) : ℕ → P → ℝ := j.rec H₀ f
  have sK (j) (hj : j ≤ 4) : Std (𝓢 j) (K j) := by
    induction j with
    | zero => exact s₀
    | succ j ih => exact sf j (Finset.mem_range.2 hj) _ (ih (by omega))
  obtain ⟨M, bM, hM⟩ := thin_majorant_iff.1 (sK 4 le_rfl).2
  let L (i j) : P → ℝ := if j < 4 then K j i else fun p => K 4 i p + M i * majorant p
  have eL {j} (hj : j < 4) (i) : L i j = K j i := by simp [L, hj]
  have above {j} (hj : j ≤ 4) (i) : IsConvex fun p => L i j p - K j i p := by
    rcases hj.lt_or_eq with h | rfl
    · simpa [eL h] using IsConvex.zero
    · simpa [L] using isConvex_majorant.const_mul (hM i).nonneg
  have hL (j) (hj : j ∈ Finset.range 4) := hf j hj _ (sK j (Finset.mem_range.1 hj).le) (fun i => L i (j + 1)) (above (Finset.mem_range.1 hj))
  refine Grand.HodgeSignConclusion.Four.Ladder.orthogonal (L := L) ⟨hn, hz, z0, zz, fun i j => ?_, fun j => ?_, fun i p => ?_⟩
    ⟨zξ, pξ, fun j hj => (hL j hj).1.congr fun i => by rw [eL (Finset.mem_range.1 hj)]⟩
    ⟨zζ, pζ, fun j hj => (hL j hj).2.congr fun i => by rw [eL (Finset.mem_range.1 hj)]⟩ iso
  · unfold L; split_ifs with h
    exacts [(sK j h.le).1 i, ((sK 4 le_rfl).1 i).add (isConvex_majorant.const_mul (hM i).nonneg)]
  · unfold L; split_ifs with h
    exacts [(sK j h.le).2, (sK 4 le_rfl).2.add (Thin.refl.smul bM)]
  · exact neg_le_iff_add_nonneg.1 ((hM i).neg_le p)

/-- The old API follows by restriction to four steps, without the old proof. -/
theorem original_interface (hn : n ≠ 0) (hz : IsConvex z) (z0 : ∀ p, 0 ≤ z p) (zz : cls z * cls z = 0) (𝓢 : ℕ → Space P nat) {ξ ζ : Class P}
    (zξ : cls z * ξ = 0) (zζ : cls z * ζ = 0) (pξ : Poly (𝓢 0) n fun _ => ξ) (pζ : Poly (𝓢 0) n fun _ => ζ)
    (step : ∀ j, ∀ᶠ H₀ in large (𝓢 0), ∀ H, Std (𝓢 j) H →
      (StandardDivisorBound z 0 H₀ (𝓢 (j + 1)) fun i => cls (H i) * ξ) ∧ StandardDivisorBound z 3 H₀ (𝓢 (j + 1)) fun i => cls (H i) * ζ)
    (iso : num (ξ * star ξ) = 0) : num (ξ * ζ) = 0 :=
  Grand.HodgeSignConclusion.Four.orthogonal_of_steps hn hz z0 zz 𝓢 zξ zζ pξ pζ
    (fun j _ => step j) iso

end Grand.HodgeSignConclusion.Four

#check Grand.HodgeSignConclusion.Four.orthogonal_of_steps
#print axioms Grand.HodgeSignConclusion.Four.orthogonal_of_steps
#print axioms Grand.HodgeSignConclusion.Four.original_interface
