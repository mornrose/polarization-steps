import Std

/-!
A certificate for the scalar inequalities in a termwise polarization estimate.
Only the real-linear inequalities on exponents are represented. This file is
independent of the geometric argument and does not assume any zeta theorem.

Write 0 < ε < 1. Let ε^(-a) weight Z, ε^b weight the reflected class and
ε^(t j) weight H_j. The error per mixed term is at most a constant times ε^g
when each of the two step inequalities and the terminal inequality below holds.
The additional cap corresponds to |α| ≤ ε^(-w). Taking w = 0 recovers
the unit cap in Grand.HodgeSignConclusion.terms. For the second type of term the exponent of
α is b + t j - t (j+1). For the first type it is a + t j - t (j+1).
The only imported library is Lean's bundled Std.
-/

namespace WeilPolar
open Std Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- A termwise scalar certificate, with internal coefficients bounded by ε^(-w). -/
structure Budget (n : Nat) (a b g w : R) (t : Nat → R) : Prop where
  start : t 0 = 0
  positive : 0 < b
  large : 0 ≤ a
  relax : 0 ≤ w
  nonneg (j : Nat) (hj : j ≤ n) : 0 ≤ t j
  first (j : Nat) (hj : j < n) : b + g ≤ a + 2*t j - 2*t (j+1)
  second (j : Nat) (hj : j < n) : b + g ≤ 2*b + 2*t j - t (j+1)
  capFirst (j : Nat) (hj : j < n) : t (j+1) ≤ a + t j + w
  capSecond (j : Nat) (hj : j < n) : t (j+1) ≤ b + t j + w
  terminal : a + b + g ≤ t n

abbrev Capped (n : Nat) (a b g : R) (t : Nat → R) := Budget n a b g 0 t

variable {n : Nat} {a b g w : R} {t : Nat → R}

/-- At step zero the second cost bounds the increment by b-g.
Each later increment is at most b+w. -/
theorem prefixBound (h : Budget n a b g w t) (k : Nat) (hk : k+1 ≤ n) :
    t (k+1) + g ≤ (k : R)*(b+w) + b := by
  induction k with
  | zero =>
    have hs := h.start
    have h0 := h.second 0 hk
    grind
  | succ k ih =>
    have prev := ih (by omega)
    have inc := h.capSecond (k+1) hk
    rw [Semiring.natCast_succ]
    grind

/-- The final two first-type estimates remove the singular scale a. -/
theorem suffix (h : Budget (n+2) a b g w t) : 2*b + 2*g ≤ t n := by
  have h₀ := h.first n (by omega)
  have h₁ := h.first (n+1) (by omega)
  have h₂ := h.terminal
  grind

/-- For L = k+3, the largest possible exponent gain satisfies
3g ≤ (L-4)b + (L-3)w. This works also for nonuniform exponents. -/
theorem bound (h : Budget (n+3) a b g w t) : 3*g ≤ (n : R)*(b+w) - b := by
  have left := prefixBound h n (by omega)
  have right := suffix (n := n+1) h
  grind

/-- A strictly positive gain needs at least five transitions under the cap. -/
theorem atLeastFive (h : Capped n a b g t) (hg : 0 < g) : 5 ≤ n := by
  have hb := h.positive
  apply Classical.byContradiction
  intro hf
  have hn : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases hn with h0|h1|h2|h3|h4
  · subst n
    have h0 := h.start
    have h1 := h.terminal
    have h2 := h.large
    grind
  · subst n
    have h0 := h.start
    have h1 := h.terminal
    have h2 := h.large
    have h3 := h.capSecond 0 (by decide)
    grind
  · subst n
    have h0 := h.start
    have h1 := suffix (n := 0) h
    grind
  · subst n
    have h3 := bound (n := 0) h
    grind
  · subst n
    have h4 := bound (n := 1) h
    grind

/-- At five steps the normalized margin cannot exceed one third. -/
theorem fiveBound (h : Capped 5 a b g t) : 3*g ≤ b := by
  have hb := bound (n := 2) h
  grind

/-- Five-step nonuniform weights. Only indices 0 through 5 are used. -/
def sample (s : R) : Nat → R
  | 0 => 0
  | 1 => 2*s
  | 2 => 5*s
  | 3 => 8*s
  | 4 => 11*s
  | _ => 14*s

theorem fiveAttained {s : R} (hs : 0 < s) :
    Capped 5 (10*s) (3*s) s (sample s) := by
  constructor
  · rfl
  · grind
  · grind
  · grind
  · intro j hj
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [sample] <;> grind
  · intro j hj
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl <;> simp only [sample] <;> grind
  · intro j hj
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl <;> simp only [sample] <;> grind
  · intro j hj
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl <;> simp only [sample] <;> grind
  · intro j hj
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl <;> simp only [sample] <;> grind
  · simp only [sample]
    grind

/-- Under a relaxed cap, the exact four-step gain region is
5g ≤ b and 3g ≤ w. Both obstructions remain necessary for arbitrary weights. -/
theorem fourNecessary (h : Budget 4 a b g w t) : 5*g ≤ b ∧ 3*g ≤ w := by
  have hl := suffix (n := 2) h
  have h₀ := h.start
  have h₁ := h.second 0 (by decide)
  have h₂ := h.second 1 (by decide)
  have hw := bound (n := 1) h
  grind

def fourSample (b g : R) : Nat → R
  | 0 => 0
  | 1 => b - g
  | 2 => 2*b + 2*g
  | 3 => 3*b + 5*g
  | _ => 4*b + 8*g

theorem fourSufficient (hb : 0 < b) (hg : 0 ≤ g) (h₁ : 5*g ≤ b) (h₂ : 3*g ≤ w) :
    Budget 4 (3*b + 7*g) b g w (fourSample b g) := by
  constructor
  · rfl
  · exact hb
  · grind
  · grind
  · intro j hj
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl <;> simp only [fourSample] <;> grind
  · intro j hj
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> simp only [fourSample] <;> grind
  · intro j hj
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> simp only [fourSample] <;> grind
  · intro j hj
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> simp only [fourSample] <;> grind
  · intro j hj
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> simp only [fourSample] <;> grind
  · simp only [fourSample]
    grind

theorem fourIff (hb : 0 < b) (hg : 0 ≤ g) :
    (∃ a t, Budget 4 a b g w t) ↔ (5*g ≤ b ∧ 3*g ≤ w) := by
  constructor
  · rintro ⟨_, _, h⟩
    exact fourNecessary h
  · rintro ⟨h₁, h₂⟩
    exact ⟨_, _, fourSufficient hb hg h₁ h₂⟩

#print axioms WeilPolar.atLeastFive
#print axioms WeilPolar.fiveBound
#print axioms WeilPolar.fiveAttained
#print axioms WeilPolar.fourIff
end WeilPolar
