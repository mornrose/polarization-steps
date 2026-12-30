-- SPDX-License-Identifier: Apache-2.0
-- Adapted from constantterm/gln at 9924a353b78b, HodgeSign/Primitive.lean.
-- Keep the Frame.orthogonal interface and feed both Frame.step outputs
-- into the simultaneous four-step construction with weighted repair.
import GaussianModel.AllRanks.HodgeSign.Primitive
import Polarization.Geometry.R11

namespace Grand.HodgeSignConclusion.Frame
open Limit Filter
variable {n : ℕ} [HasField n] {P : Type} [Setting n P] {F : Frame P} {ζ : Class P}

theorem orthogonal_four (zz : cls (z : P → ℝ) * cls (z : P → ℝ) = 0)
    (exact : ∀ᶠ T₀ in atTop, ∀ T, ∃ y, Reg (F.std 1 T₀ nat) y ∧ F.Exact nat T y)
    (zξ : cls (z : P → ℝ) * F.ξ = 0) (zζ : cls (z : P → ℝ) * ζ = 0)
    (pξ : Poly (F.standard 1 nat) (frank n) fun _ => F.ξ)
    (pζ : Poly (F.standard 1 nat) (frank n) fun _ => ζ)
    (lξ : F.Local nat (frank n - 1) F.ξ) (aξ : F.Serves 0 F.ξ F.x)
    (bξ : F.Serves 0 F.ξ fun p => F.x (mirror p)) (rξ : F.Rest 0 F.ξ)
    (lζ : F.Local nat (frank n - 1) ζ) (aζ : F.Serves 3 ζ F.x)
    (bζ : F.Serves 3 ζ fun p => F.x (mirror p)) (rζ : F.Rest 3 ζ)
    (iso : num (F.ξ * star F.ξ) = 0) : num (F.ξ * ζ) = 0 := by
  have hn : frank n ≠ 0 := by have := Setting.two_le P; omega
  exact R11.from_steps (𝓢 := fun T => F.std 1 T nat) hn convex_z z_nonneg zz zξ zζ
    (fun {_ _} h => std_mono h) (large_out pξ) (large_out pζ)
    (step exact lξ aξ bξ rξ) (step exact lζ aζ bζ rζ) iso

end Grand.HodgeSignConclusion.Frame

#print axioms Grand.HodgeSignConclusion.Frame.orthogonal_four
