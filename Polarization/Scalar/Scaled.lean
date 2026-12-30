import Polarization.Scalar.Polar
/-!
The additional weight k is applied to the entire class X, not to H.
Thus a linear coefficient gains k in its exponent and a quadratic cost gains 2k.
This offsets the coefficient growth while retaining the unit bound.
-/
namespace WeilScaled
open Std Lean.Grind WeilPolar
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

structure Scaled (n : Nat) (a b g k : R) (t : Nat → R) : Prop where
  start : t 0 = 0
  alphaA : ∀ j, j < n → 0 ≤ k+a+t j-t (j+1)
  alphaB : ∀ j, j < n → 0 ≤ k+b+t j-t (j+1)
  A : ∀ j, j < n → 2*k+b+g ≤ 2*(k+a+t j-t (j+1))-a
  B : ∀ j, j < n → 2*k+b+g ≤ 2*(k+b+t j-t (j+1))+t (j+1)
  T : 2*k+b+g ≤ 2*k+t n-a
variable {n : Nat} {a b g k : R} {t : Nat → R}

theorem rescale (h : Budget n a b g k t) : Scaled n a b g k t := by
  refine ⟨h.start, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj; have := h.capFirst j hj; grind
  · intro j hj; have := h.capSecond j hj; grind
  · intro j hj; have := h.first j hj; grind
  · intro j hj; have := h.second j hj; grind
  · have := h.terminal; grind

theorem unscale (h : Scaled n a b g k t) (hb : 0 < b) (ha : 0 ≤ a) (hk : 0 ≤ k)
    (ht : ∀ j, j ≤ n → 0 ≤ t j) : Budget n a b g k t := by
  refine ⟨h.start,hb,ha,hk,ht,?_,?_,?_,?_,?_⟩
  · intro j hj; have := h.A j hj; grind
  · intro j hj; have := h.B j hj; grind
  · intro j hj; have := h.alphaA j hj; grind
  · intro j hj; have := h.alphaB j hj; grind
  · have := h.T; grind

theorem scaled_four_iff (hb : 0 < b) (hg : 0 ≤ g) (hk : 0 ≤ k) :
    (∃ a t, 0 ≤ a ∧ (∀ j, j ≤ 4 → 0 ≤ t j) ∧ Scaled 4 a b g k t)
    ↔ 5*g ≤ b ∧ 3*g ≤ k := by
  rw [← fourIff hb hg]
  constructor
  · rintro ⟨_,_,ha,ht,h⟩
    exact ⟨_,_, unscale h hb ha hk ht⟩
  · rintro ⟨_,_,h⟩
    exact ⟨_,_,h.large,h.nonneg,rescale h⟩

theorem example_4 : Scaled 4 (22:Int) 5 1 3 (fourSample 5 1) := by
  exact rescale (fourSufficient (b := (5 : Int)) (g := 1) (w := 3) (by decide) (by decide) (by decide) (by decide))
end WeilScaled
#print axioms WeilScaled.scaled_four_iff
#print axioms WeilScaled.example_4
