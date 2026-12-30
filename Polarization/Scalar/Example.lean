import Polarization.Scalar.Complete

/-! A sharp test of the general criterion away from the four-step case. -/

namespace WeilFrontier
open Std Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- At six transitions without common scaling the binding cut has index 2. -/
theorem six_unscaled {b g : R} (hb : 0 < b) (hg : 0 ≤ g) :
    StrictFeasible 6 b g 0 ↔ 5*g ≤ 3*b := by
  rw [strict_frontier 6 hb hg (by grind)]
  constructor
  · rintro ⟨_,_,cuts⟩
    have q := cuts 2 (by decide)
    simp [cut,geom] at q
    grind
  · intro h
    refine ⟨by decide,by grind,?_⟩
    intro i hi
    have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl <;> simp [cut,geom] <;> grind

end WeilFrontier
#print axioms WeilFrontier.six_unscaled
