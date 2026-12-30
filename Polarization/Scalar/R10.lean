import Std

/-!
R10 of the GLn Informalization Project. Compare their v0.2, Proposition 6.
This proof uses only the displayed costs. In particular, there is no
inner-coefficient cap and no prescribed common scaling.
-/

namespace Polarization.R10
open Std Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- The first cost bound is imposed at every increment. For positive length
this is equivalent to imposing it at the maximum increment. -/
structure Costs (n : Nat) (w δ a : R) (t : Nat → R) : Prop where
  zero : t 0 = 0
  first : ∀ j, j < n → w + δ ≤ a - 2*(t (j+1) - t j)
  second : ∀ j, j < n → w + δ ≤ 2*w + 2*t j - t (j+1)
  last : a + w + δ ≤ t n

variable {w δ a : R} {t : Nat → R}

/-- The middle level fits between two bounds from disjoint pairs of steps. -/
theorem sandwich (h : Costs 4 w δ a t) :
    2*(w+δ) ≤ t 2 ∧ t 2 ≤ 3*(w-δ) := by
  have b := h.second 0 (by decide)
  have c := h.second 1 (by decide)
  have d := h.first 2 (by decide)
  have e := h.first 3 (by decide)
  have f := h.last
  have z := h.zero
  grind

theorem sharp (h : Costs 4 w δ a t) : 5*δ ≤ w := by
  obtain ⟨_, _⟩ := sandwich h
  grind

/-- Applies to any upper bound on jumps, in particular their maximum. -/
theorem required_jump (h : Costs 4 w δ a t) {M : R}
    (hu : ∀ j, j < 4 → t (j+1) - t j ≤ M) : w + 3*δ ≤ M := by
  have lo := (sandwich h).1
  have b := h.second 0 (by decide)
  have z := h.zero
  have u := hu 1 (by decide)
  grind

/-- Positive margin at positive separation is impossible below four steps. -/
theorem minimum {n : Nat} (h : Costs n w δ a t) (hw : 0 < w) (hδ : 0 < δ)
    (ha : 0 ≤ a) : 4 ≤ n := by
  have z := h.zero
  have last := h.last
  apply Classical.byContradiction
  intro hn
  have : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
  rcases this with rfl|rfl|rfl|rfl
  · grind
  · have := h.second 0 (by decide)
    grind
  · have := h.first 0 (by decide)
    have := h.first 1 (by decide)
    grind
  · have := h.second 0 (by decide)
    have := h.first 1 (by decide)
    have := h.first 2 (by decide)
    grind

/-- All maximizers, in arbitrary units. The fixed-cap version in
WeilFrontier.four_boundary adds the extra test d ≤ 5δ + k. -/
theorem boundary (hδ : 0 < δ) :
    Costs 4 (5*δ) δ a t ↔
    ∃ d, 8*δ ≤ d ∧ d ≤ 16*δ ∧ a = 6*δ+2*d ∧
      t 0 = 0 ∧ t 1 = 4*δ ∧ t 2 = 12*δ ∧ t 3 = 12*δ+d ∧ t 4 = 12*δ+2*d := by
  constructor
  · intro h
    have z := h.zero
    have b := h.second 0 (by decide)
    have c := h.second 1 (by decide)
    have e := h.second 2 (by decide)
    have g := h.first 1 (by decide)
    have i := h.first 2 (by decide)
    have j := h.first 3 (by decide)
    have l := h.last
    refine ⟨t 3-t 2, ?_⟩
    grind
  · rintro ⟨d,_,_,_,z,_,_,_,_⟩
    refine ⟨z, ?_, ?_, by grind⟩
    all_goals
      intro j hj
      have : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
      rcases this with rfl|rfl|rfl|rfl <;> grind

def schedule (d : Int) : Nat → Int
  | 0 => 0
  | 1 => 4
  | 2 => 12
  | 3 => 12+d
  | _ => 12+2*d

theorem endpoints : Costs 4 (5 : Int) 1 22 (schedule 8) ∧
    Costs 4 (5 : Int) 1 38 (schedule 16) := by
  constructor
  · apply (boundary (δ := (1 : Int)) (by decide)).mpr
    exact ⟨8, by decide, by decide, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · apply (boundary (δ := (1 : Int)) (by decide)).mpr
    exact ⟨16, by decide, by decide, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Polarization.R10
#print axioms Polarization.R10.sharp
#print axioms Polarization.R10.required_jump
#print axioms Polarization.R10.minimum
#print axioms Polarization.R10.boundary
#print axioms Polarization.R10.endpoints
