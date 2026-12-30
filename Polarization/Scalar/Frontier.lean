import Polarization.Scalar.Scaled
/-! Complete tradeoff for a rescaled test class, with two final steps. -/
namespace WeilFrontier
open Std Lean.Grind WeilScaled
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def geom (c : R) (j : Nat) := ((2:R)^j-1)*c
def cut (c u : R) (j i : Nat) := geom c i + ((j-i:Nat):R)*u
open scoped Classical
noncomputable def run (c u : R) : Nat → R
  | 0 => 0
  | j+1 => if run c u j+c ≤ u then 2*run c u j+c else run c u j+u

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem recG (c : R) (j : Nat) : geom c (j+1) = 2*geom c j + c := by
  unfold geom; rw [Semiring.pow_succ]; grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem recC (c u : R) {i j : Nat} (h : i ≤ j) :
    cut c u (j+1) i = cut c u j i + u := by
  unfold cut; rw [show j+1-i = (j-i)+1 by omega, Semiring.natCast_succ]; grind

theorem upper {t : Nat → R} {c u : R} (h0 : t 0 = 0) (j : Nat)
    (hg : ∀ k, k < j → t (k+1) ≤ 2*t k+c)
    (hu : ∀ k, k < j → t (k+1) ≤ t k+u) :
    ∀ i, i ≤ j → t j ≤ cut c u j i := by
  induction j with
  | zero =>
    intro i hi
    rw [show i=0 by omega, h0]
    simp only [cut,geom,Nat.sub_self,Semiring.pow_zero,Semiring.natCast_zero]
    grind
  | succ j ih =>
    intro i hi
    have prev := ih (fun k hk => hg k (by omega)) (fun k hk => hu k (by omega))
    by_cases h : i ≤ j
    · rw [recC c u h]
      have := prev i h
      have := hu j (by omega)
      grind
    · rw [show i=j+1 by omega]
      have g := hg j (by omega)
      have p := prev j (by omega)
      simp only [cut,Nat.sub_self,Semiring.natCast_zero] at p ⊢
      rw [recG]
      grind

theorem shape {c u : R} (hc : 0 ≤ c) (hu : 0 ≤ u) (j : Nat) :
    0 ≤ run c u j ∧ (∃ i, i ≤ j ∧ cut c u j i ≤ run c u j) ∧
    (run c u j+c ≤ u → geom c j ≤ run c u j) := by
  induction j with
  | zero =>
    refine ⟨by rw [run]; grind, ⟨0,by omega,?_⟩,?_⟩
    · simp only [run,cut,geom,Nat.sub_self,Semiring.natCast_zero,Semiring.pow_zero]; grind
    · simp only [run,geom,Semiring.pow_zero]; grind
  | succ j ih =>
    obtain ⟨hn,⟨i,hi,hv⟩,hlin⟩ := ih
    rw [run,recG]
    split
    · refine ⟨by grind, ⟨j+1,by omega,?_⟩,by grind⟩
      simp only [cut, Nat.sub_self,Semiring.natCast_zero,recG]; grind
    · refine ⟨by grind,⟨i,by omega,?_⟩,by grind⟩
      rw [recC c u hi]; grind

theorem steps {c u : R} (j : Nat) :
    run c u (j+1) ≤ 2*run c u j+c ∧ run c u (j+1) ≤ run c u j+u := by
  rw [run]; split <;> grind

theorem min_formula {c u : R} (hc : 0 ≤ c) (hu : 0 ≤ u) (j : Nat) (v : R) :
    v ≤ run c u j ↔ ∀ i, i ≤ j → v ≤ cut c u j i := by
  constructor
  · intro hv i hi
    have up := upper (t := run c u) (c := c) (u := u) (by rw [run]) j
      (fun k _ => (steps k).1) (fun k _ => (steps k).2) i hi
    grind
  · intro hv
    obtain ⟨i,hi,hv'⟩ := (shape hc hu j).2.1
    have := hv i hi
    grind

theorem nonneg {c : R} (hc : 0 ≤ c) (i : Nat) : 0 ≤ geom c i := by
  induction i with
  | zero => unfold geom; rw [Semiring.pow_zero]; grind
  | succ i ih => rw [recG]; grind

theorem shrink {c u z : R} (hc : 0 ≤ c) (hz : 0 ≤ z) (hu : 0 ≤ u)
    (m : Nat) (cuts : ∀ i, i ≤ m → z ≤ cut c u m i) :
    ∃ v, 0 ≤ v ∧ v ≤ u ∧ v ≤ z ∧ z ≤ run c v m := by
  by_cases h : u ≤ z
  · exact ⟨u,hu,by grind,h,(min_formula hc hu m z).mpr cuts⟩
  refine ⟨z,hz,by grind,by grind,(min_formula hc hz m z).mpr ?_⟩
  intro i hi
  by_cases eq : i=m
  · subst i
    have q := cuts m (by omega)
    simp only [cut,Nat.sub_self,Semiring.natCast_zero] at q ⊢
    grind
  · have a := nonneg hc i
    have b := OrderedRing.natCast_le_natCast_of_le (R := R) 1 (m-i) (by omega)
    rw [Semiring.natCast_one] at b
    have f := OrderedRing.mul_le_mul_of_nonneg_right b hz
    unfold cut
    grind

theorem finish {c v : R} (hc : 0 ≤ c) (hv : 0 ≤ v)
    (m : Nat) (endpt : v ≤ run c v m) :
    run c v (m+2) = run c v m + 2*v := by
  have h : run c v (m+1) = run c v m + v := by rw [run]; split <;> grind
  rw [run,h]; split <;> grind

/-- If the first m steps reach the target with cap v, take two final
increments v. This constructs the singular exponent and all the weights. -/
theorem realize {m : Nat} {b g k v : R} (hb : 0 < b) (hg : 0 ≤ g) (hk : 0 ≤ k)
    (hc : 0 ≤ b-g) (hv : 0 ≤ v) (hu : v ≤ b+k) (hz : v ≤ 2*(b+g))
    (peak : 2*(b+g) ≤ run (b-g) v m) :
    Scaled (m+2) (b+g+2*v) b g k (run (b-g) v) := by
  have final := finish hc hv m (by grind)
  apply rescale
  refine ⟨by rw [run],hb,by grind,hk,fun j _ => (shape hc hv j).1,?_,?_,?_,?_,?_⟩
  · intro j _; have := (steps (c := b-g) (u := v) j).2; grind
  · intro j _; have := (steps (c := b-g) (u := v) j).1; grind
  · intro j _; have := (steps (c := b-g) (u := v) j).2; grind
  · intro j _; have := (steps (c := b-g) (u := v) j).2; grind
  · grind

/-- Sharp at every number of steps. The bound g ≤ b is natural since the
    discarded pure square has order ε^b after division by the mixed term. -/
theorem frontier (m : Nat) {b g k : R} (hb : 0 < b) (hg : 0 ≤ g) (hk : 0 ≤ k)
    (hgb : g ≤ b) :
    (∃ a t, 0 ≤ a ∧ (∀ j, j ≤ m+2 → 0 ≤ t j) ∧ Scaled (m+2) a b g k t)
      ↔ ∀ i, i ≤ m → 2*(b+g) ≤ cut (b-g) (b+k) m i := by
  constructor
  · rintro ⟨a,t,ha,ht,h⟩ i hi
    have v := unscale h hb ha hk ht
    have last := WeilPolar.suffix v
    have mid := upper (c := b-g) (u := b+k) v.start m
      (fun j hj => by have := v.second j (by omega); grind)
      (fun j hj => by have := v.capSecond j (by omega); grind) i hi
    grind
  · intro cuts
    have hc : 0 ≤ b-g := by grind
    obtain ⟨v,hv,hk',hv',peak⟩ := shrink hc (by grind) (by grind) m cuts
    exact ⟨b+g+2*v,run (b-g) v,by grind,fun j _ => (shape hc hv j).1,
      realize hb hg hk hc hv hk' hv' peak⟩
end WeilFrontier
#print axioms WeilFrontier.min_formula
#print axioms WeilFrontier.frontier
