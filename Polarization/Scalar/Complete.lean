import Polarization.Scalar.Frontier

/-!
Strict exponents and the boundary of the four-step region.

The short note of the GLn Informalization Project (v0.2, Proposition 6)
uses positive increments. Here the scale k is prescribed in advance.
The order assumptions below are those of Lean's bundled Std.
-/

namespace WeilFrontier
open Std Lean.Grind WeilScaled
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- A strictly increasing sequence on the n transitions, with the unit cap. -/
def StrictFeasible (n : Nat) (b g k : R) : Prop :=
  ∃ (a : R) (t : Nat → R), 0 ≤ a ∧ (∀ j, j ≤ n → 0 ≤ t j) ∧
    Scaled n a b g k t ∧ ∀ j, j < n → t j < t (j+1)

/-- The first n-2 steps must reach the threshold left by the last two. -/
def Criterion (n : Nat) (b g k : R) : Prop :=
  2 ≤ n ∧ g < b ∧ ∀ i, i ≤ n-2 → 2*(b+g) ≤ cut (b-g) (b+k) (n-2) i

theorem run_increases {c u : R} (hc : 0 < c) (hu : 0 < u) (j : Nat) :
    run c u j < run c u (j+1) := by
  have hn := (shape (show 0 ≤ c by grind) (show 0 ≤ u by grind) j).1
  rw [run]
  split <;> grind

/-- The criterion covers all lengths, including the impossible lengths zero and one. -/
theorem strict_frontier (n : Nat) {b g k : R} (hb : 0 < b) (hg : 0 ≤ g) (hk : 0 ≤ k) :
    StrictFeasible n b g k ↔ Criterion n b g k := by
  constructor
  · rintro ⟨a,t,ha,ht,h,inc⟩
    have h0 := h.start
    obtain _ | n := n
    · have := h.T
      grind
    have h1 := inc 0 (by omega)
    have B := h.B 0 (by omega)
    have gb : g < b := by grind
    obtain _ | m := n
    · have := h.T
      have := h.A 0 (by omega)
      grind
    exact ⟨by omega,gb,(frontier m hb hg hk (by grind)).mp ⟨a,t,ha,ht,h⟩⟩
  · rintro ⟨hn,gb,cuts⟩
    obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
    have hc : 0 ≤ b-g := by grind
    obtain ⟨v,hv,hk',hv',peak⟩ := shrink hc (by grind) (by grind) m cuts
    have vp : 0 < v := by
      have q := (min_formula hc hv m (2*(b+g))).mp peak 0 (by omega)
      by_cases h : v = 0
      · simp only [cut,geom,Semiring.pow_zero,h] at q
        grind
      · grind
    exact ⟨b+g+2*v,run (b-g) v,by grind,fun j _ => (shape hc hv j).1,
      realize hb hg hk hc hv hk' hv' peak, fun j _ => run_increases (by grind) vp j⟩

/-- All weights at relative margin 1/5. The final inequality records
the available common scaling. Compare GLn Informalization v0.2, Prop. 6. -/
theorem four_boundary {g k a : R} (hg : 0 < g) (hk : 0 ≤ k) (t : Nat → R) :
    (0 ≤ a ∧ (∀ j, j ≤ 4 → 0 ≤ t j) ∧ Scaled 4 a (5*g) g k t) ↔
    ∃ d, 8*g ≤ d ∧ d ≤ 16*g ∧ d ≤ 5*g+k ∧ a = 6*g+2*d ∧
      t 0 = 0 ∧ t 1 = 4*g ∧ t 2 = 12*g ∧ t 3 = 12*g+d ∧ t 4 = 12*g+2*d := by
  constructor
  · rintro ⟨ha,ht,h⟩
    have s := unscale h (by grind) ha hk ht
    have h0 := s.start
    have x0 := s.second 0 (by decide)
    have x1 := s.second 1 (by decide)
    have x2 := s.second 2 (by decide)
    have y1 := s.first 1 (by decide)
    have y2 := s.first 2 (by decide)
    have y3 := s.first 3 (by decide)
    have z := s.terminal
    have u := s.capSecond 2 (by decide)
    refine ⟨t 3 - t 2, ?_⟩
    grind
  · rintro ⟨d,_,_,_,_,h0,_,_,_,_⟩
    have cases4 (j : Nat) (hj : j < 4) : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    refine ⟨by grind, ?_, h0, ?_, ?_, ?_, ?_, by grind⟩
    · intro j hj
      have : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
      grind
    all_goals
      intro j hj
      rcases cases4 j hj with rfl|rfl|rfl|rfl <;> grind

end WeilFrontier

#print axioms WeilFrontier.strict_frontier
#print axioms WeilFrontier.four_boundary
