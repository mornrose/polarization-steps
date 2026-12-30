import Polarization.Geometry.FourCost

/-!
R09. Common scaling in the upstream class algebra.
The two representations keep exactly the same outer budget. This file
also transports the eventual sign inequality without changing its exponent.
-/

namespace Grand.HodgeSignConclusion.R09

open Limit Pointwise Filter

variable {n : ℕ} {P : Type} [Classes n P]
variable {H : ℕ → P → ℝ} {X : ℕ → Class P} {N K γ : ℕ → ℝ}

/-- The upstream set of terms with the inner cap 1 replaced by K. -/
def capped (H : P → ℝ) (γ K : ℝ) : Set (Class P) :=
  {x | ∃ (α : ℝ) (D : P → ℝ), ∃ y ∈ gen H ^ n, |α| ≤ K ∧ (∀ p, 0 ≤ D p) ∧
    Dominates H D ∧ α ^ 2 * deg H D ≤ γ ∧ x = (α : ℂ) • (cls D * y)}

theorem unit (h : P → ℝ) (r : ℝ) : capped h r 1 = terms h r := rfl

/-- Shrink only the outer coefficients, retaining the same index type. -/
theorem outer {S : Set (Class P)} {x : Class P} {B : ℝ} {u : ℂ}
    (h : Comb B S x) (hu : ‖u‖ ≤ 1) : Comb B S (u • x) := by
  obtain ⟨A, _, β, y, card, hb, hy, rfl⟩ := h
  refine ⟨A, _, fun j => u * β j, y, card, fun j => ?_, hy, ?_⟩
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans (hb j)
  · simp only [Finset.smul_sum, mul_smul]

/-- A contractive scalar family preserves both the outer bound and the
negligible remainder. It need not be constant in the approximation index. -/
theorem outer_within {S : ℕ → Set (Class P)} {u : ℕ → ℂ}
    (h : Within nat N S X) (hu : ∀ i, ‖u i‖ ≤ 1) :
    Within nat N S fun i => u i • X i := by
  obtain ⟨Y, a, e⟩ := h
  have b : Bounded nat u := .of_le_const 1 hu
  exact ⟨fun i => u i • Y i, fun i => outer (a i) (hu i),
    (negligible_smul b e).congr fun i => smul_sub _ _ _⟩

/-- In the second presentation, change the inner scalar and leave the
complex outer coefficient alone. The same D and y witness the new term. -/
theorem inner {h : P → ℝ} {r k : ℝ} {x : Class P}
    (hk : 1 ≤ k) (hx : x ∈ capped h r k) :
    (↑k⁻¹ : ℂ) • x ∈ terms h ((k⁻¹)^2 * r) := by
  have p : 0 < k := zero_lt_one.trans_le hk
  obtain ⟨α,D,y,hy,hα,pos,dom,cost,rfl⟩ := hx
  refine ⟨k⁻¹ * α,D,y,hy,?_,pos,dom,?_,?_⟩
  · rw [abs_mul, abs_of_pos (inv_pos.mpr p), inv_mul_le_iff₀ p, mul_one]
    exact hα
  · rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left cost (sq_nonneg _)
  · rw [Complex.ofReal_mul, mul_smul]

theorem inverse_bound (bK : Bounded nat K) (bγ : Bounded nat fun i => (γ i)⁻¹) :
    Bounded nat fun i => ((K i)⁻¹ ^ 2 * γ i)⁻¹ := by
  simpa only [mul_inv, inv_pow, inv_inv] using (bK.pow 2).mul bγ

theorem presentations (hk : ∀ i, 1 ≤ K i)
    (x : Within nat N (fun i => gen (H i) ^ n) X)
    (y : Within nat N (fun i => capped (H i) (γ i) (K i)) fun i => cls (H i) * X i) :
    (Within nat N (fun i => gen (H i) ^ n) fun i => (((K i)⁻¹ : ℝ) : ℂ) • X i) ∧
    (Within nat N (fun i => terms (H i) ((K i)⁻¹ ^ 2 * γ i))
      fun i => cls (H i) * ((((K i)⁻¹ : ℝ) : ℂ) • X i)) := by
  have bu := (Bounded.inv_of_le (R := nat) zero_lt_one hk).ofReal
  constructor
  · apply outer_within x
    intro i
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le (hk i)))]
    exact inv_le_one_of_one_le₀ (hk i)
  · refine (y.smul_left (S' := fun i => terms (H i) ((K i)⁻¹ ^ 2 * γ i))
      bu (fun i _ hx => inner (hk i) hx)).congr ?_
    intro i
    rw [mul_smul_comm]

/-- The two defects inside the upstream sign_within proof transform
linearly and quadratically. Here x and y are the two finite approximants. -/
theorem defects (u : ℝ) (A X x y : Class P) :
    A * ((u : ℂ) • x) - (u : ℂ) • y = (u : ℂ) • (A * x - y) ∧
    ((u : ℂ) • X) * star ((u : ℂ) • X) - ((u : ℂ) • x) * star ((u : ℂ) • x) =
      ((u ^ 2 : ℝ) : ℂ) • (X * star X - x * star x) := by
  constructor
  · rw [mul_smul_comm, smul_sub]
  · simp only [star_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc,
      mul_smul_comm, smul_sub, Complex.ofReal_mul, sq, mul_smul]

theorem negligible_defects {A x y : ℕ → Class P} {u : ℕ → ℝ}
    (bu : Bounded nat u)
    (h₁ : Negligible nat fun i => A i * x i - y i)
    (h₂ : Negligible nat fun i => X i * star (X i) - x i * star (x i)) :
    (Negligible nat fun i => A i * ((u i : ℂ) • x i) - (u i : ℂ) • y i) ∧
    (Negligible nat fun i => ((u i : ℂ) • X i) * star ((u i : ℂ) • X i) -
      ((u i : ℂ) • x i) * star ((u i : ℂ) • x i)) :=
  ⟨(negligible_smul bu.ofReal h₁).congr fun i => (defects (u i) (A i) (X i) (x i) (y i)).1.symm,
   (negligible_smul (bu.pow 2).ofReal h₂).congr fun i =>
      (defects (u i) (A i) (X i) (x i) (y i)).2.symm⟩

/-- Same N and same exponent c in the sign estimate. -/
def UnitSign (P : Type) [Classes n P] (c : ℕ) : Prop :=
  ∀ {H : ℕ → P → ℝ} {X : ℕ → Class P} {N γ : ℕ → ℝ},
    (∀ i, IsConvex (H i)) → Sized nat H → Bounded nat X →
    Bounded nat N → (∀ i, 2 ≤ N i) → (Bounded nat fun i => (γ i)⁻¹) → (∀ i, 0 < γ i) →
    Within nat N (fun i => gen (H i) ^ n) X →
    (Within nat N (fun i => terms (H i) (γ i)) fun i => cls (H i) * X i) →
    ∀ᶠ i in atTop, -((N i ^ c + 1) * γ i) ≤ (-1) ^ n * (num (X i * star (X i))).re

def VariableSign (P : Type) [Classes n P] (c : ℕ) : Prop :=
  ∀ {H : ℕ → P → ℝ} {X : ℕ → Class P} {N γ K : ℕ → ℝ},
    (∀ i, IsConvex (H i)) → Sized nat H → Bounded nat X →
    Bounded nat N → (∀ i, 2 ≤ N i) → (Bounded nat fun i => (γ i)⁻¹) → (∀ i, 0 < γ i) →
    Bounded nat K → (∀ i, 1 ≤ K i) →
    Within nat N (fun i => gen (H i) ^ n) X →
    (Within nat N (fun i => capped (H i) (γ i) (K i)) fun i => cls (H i) * X i) →
    ∀ᶠ i in atTop, -((N i ^ c + 1) * γ i) ≤ (-1) ^ n * (num (X i * star (X i))).re

theorem extend {c : ℕ} (h : UnitSign P c) : VariableSign P c := by
  intro H X N γ K hH sH bX bN hN bγ hγ bK hk x y
  have bu := (Bounded.inv_of_le (R := nat) zero_lt_one hk).ofReal
  obtain ⟨hx,hy⟩ := presentations hk x y
  have p (i) := inv_pos.mpr (zero_lt_one.trans_le (hk i))
  filter_upwards [h hH sH (bounded_smul bu bX) bN hN (inverse_bound bK bγ)
    (fun i => mul_pos (pow_pos (p i) 2) (hγ i)) hx hy] with i hi
  apply le_of_mul_le_mul_left _ (pow_pos (p i) 2)
  simp only [star_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc,
    mul_smul_comm, map_smul, smul_eq_mul, Complex.re_ofReal_mul] at hi
  convert hi using 1 <;> ring

theorem sign_within_cap (P : Type) [Classes n P] : ∃ c, VariableSign P c := by
  obtain ⟨c,hc⟩ := sign_within P
  exact ⟨c, extend (P := P) hc⟩

section FourSteps
variable {z : P → ℝ} {L : ℕ → ℕ → P → ℝ} {ξ ζ : Class P}

def test (ξ ζ : Class P) (e : ℝ) (l : ℂ) : Class P :=
  ξ + l • (((e ^ 5 : ℝ) : ℂ) • star ζ)

def scaled (ξ ζ : Class P) (e : ℝ) (l : ℂ) : Class P :=
  ((e ^ 3 : ℝ) : ℂ) • ξ + l • (((e ^ 8 : ℝ) : ℂ) • star ζ)

theorem factor (e : ℝ) (l : ℂ) :
    scaled ξ ζ e l = ((e ^ 3 : ℝ) : ℂ) • test ξ ζ e l := by
  unfold scaled test
  rw [smul_add, smul_comm _ l, ← mul_smul ((e ^ 3 : ℝ) : ℂ) ((e ^ 5 : ℝ) : ℂ), ← Complex.ofReal_mul, ← pow_add]

theorem undo {e : ℝ} (he : 0 < e) (l : ℂ) :
    ((e⁻¹ ^ 3 : ℝ) : ℂ) • scaled ξ ζ e l = test ξ ζ e l := by
  rw [factor, ← mul_smul, ← Complex.ofReal_mul, ← mul_pow, inv_mul_cancel₀ he.ne', one_pow,
    Complex.ofReal_one, one_smul]

theorem undo_inner {h : P → ℝ} {e d : ℝ} {x : Class P} (he : 0 < e)
    (hx : x ∈ terms h (d * e ^ 12)) :
    ((e⁻¹ ^ 3 : ℝ) : ℂ) • x ∈ capped h (d * e ^ 6) (e⁻¹ ^ 3) := by
  obtain ⟨α,D,y,hy,hα,pos,dom,cost,rfl⟩ := hx
  refine ⟨e⁻¹ ^ 3 * α,D,y,hy,?_,pos,dom,?_,?_⟩
  · rw [abs_mul, abs_of_pos (show 0 < e⁻¹ ^ 3 by positivity)]
    exact mul_le_of_le_one_right (by positivity) hα
  · rw [mul_pow, mul_assoc]
    refine (mul_le_mul_of_nonneg_left cost (sq_nonneg _)).trans_eq ?_
    field_simp
  · rw [Complex.ofReal_mul, mul_smul]

/-- One B and one degree majorant d work for both presentations of both X
and Y. They are chosen before the perturbation and even before the phases.
The unscaled [H]X has cap e⁻³. The scaled [H]Y has unit cap. -/
theorem uniform (h : Four.Ladder z L) (a : Four.Climbs z L 0 ξ) (b : Four.Climbs z L 3 ζ) :
    ∃ B d : ℕ → ℝ, Bounded nat B ∧ (∀ i, 2 ≤ B i) ∧ Bounded nat d ∧ (∀ i, 1 ≤ d i) ∧
    ∀ (ε : ℕ → ℝ) (l : ℕ → ℂ), (∀ i, ε i ∈ Set.Ioc 0 1) →
    (Bounded nat fun i => (ε i)⁻¹) → (∀ i, ‖l i‖ ≤ 1) →
    let H := fun i => Four.pol z (L i) (ε i)
    let X := fun i => test ξ ζ (ε i) (l i)
    let Y := fun i => scaled ξ ζ (ε i) (l i)
    (Within nat B (fun i => gen (H i) ^ n) X) ∧
    (Within nat B (fun i => capped (H i) (d i * ε i ^ 6) ((ε i)⁻¹ ^ 3))
      fun i => cls (H i) * X i) ∧
    (Within nat B (fun i => gen (H i) ^ n) Y) ∧
    (Within nat B (fun i => terms (H i) (d i * ε i ^ 12))
      fun i => cls (H i) * Y i) ∧
    (Bounded nat fun i => (d i * ε i ^ 12)⁻¹) ∧
    (∀ i, 0 < d i * ε i ^ 12) := by
  have bs : Four.Climbs z L 3 (star ζ) := by simpa only [one_smul] using b.conj 1
  obtain ⟨d,bd,d1,hd⟩ := h.degrees
  obtain ⟨N,bN,q⟩ := h.cost (q := 3) (Or.inl ⟨rfl,rfl⟩) a
  obtain ⟨M,bM,r⟩ := h.cost (q := 8) (Or.inr ⟨rfl,rfl⟩) bs
  obtain ⟨A,bA,w⟩ := a.first.out
  obtain ⟨C,bC,w'⟩ := bs.first.out
  let B i := big (max (N i + M i) (A i + C i))
  refine ⟨B,d,((bN.add bM).max (bA.add bC)).big,fun _ => two_le_big _,bd,d1,?_⟩
  intro ε l he bi hl
  have hp i := (he i).1
  have d0 i := zero_lt_one.trans_le (d1 i)
  have x := q ε d he (fun i => (d0 i).le) (fun i => hd i _ (he i))
  have y := r ε d he (fun i => (d0 i).le) (fun i => hd i _ (he i))
  have top i : N i + M i ≤ B i := (le_max_left _ _).trans (le_big _)
  have wY := (x.1.add (outer_within y.1 hl)).mono top (fun _ => subset_rfl)
  have wHY : Within nat B (fun i => terms (Four.pol z (L i) (ε i)) (d i * ε i ^ 12))
      (fun i => cls (Four.pol z (L i) (ε i)) * scaled ξ ζ (ε i) (l i)) :=
    ((x.2.add (outer_within y.2 hl)).mono top (fun _ => subset_rfl)).congr
      fun i => by rw [scaled, mul_add, mul_smul_comm (l i)]
  refine ⟨?_,?_,wY,wHY,?_,fun i => mul_pos (d0 i) (pow_pos (hp i) _)⟩
  · have small (i) : ‖((ε i ^ 5 : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (pow_pos (hp i) _)]
      exact pow_le_one₀ (hp i).le (he i).2
    refine (w.add (outer_within (outer_within w' small) hl)).mono
      (fun i => (le_max_right _ _).trans (le_big _)) fun i => gen_pow_mono ?_ n
    simpa [Four.t] using h.convex_sub (hp i) i (Nat.zero_le 4)
  · refine (wHY.smul_left (S' := fun i => capped (Four.pol z (L i) (ε i)) (d i * ε i ^ 6)
      ((ε i)⁻¹ ^ 3)) (bi.pow 3).ofReal (fun i _ m => undo_inner (hp i) m)).congr ?_
    intro i
    rw [← mul_smul_comm, undo (hp i)]
  · simpa only [mul_inv, inv_pow] using (Bounded.inv_of_le zero_lt_one d1).mul (bi.pow 12)

end FourSteps

end Grand.HodgeSignConclusion.R09

#print axioms Grand.HodgeSignConclusion.R09.presentations
#print axioms Grand.HodgeSignConclusion.R09.inverse_bound
#print axioms Grand.HodgeSignConclusion.R09.extend
#print axioms Grand.HodgeSignConclusion.R09.sign_within_cap
#print axioms Grand.HodgeSignConclusion.R09.uniform
#print axioms Grand.HodgeSignConclusion.R09.negligible_defects
