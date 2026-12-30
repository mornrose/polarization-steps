-- SPDX-License-Identifier: Apache-2.0
-- Adapted from DivisorPolynomials.lean and Primitive.lean in constantterm/gln
-- at 9924a353b78b. Simultaneous choice, weighted supremum and reuse of witnesses.
import Polarization.Geometry.Four

/-!
R11. Separate selection of four transitions from repair of the last divisor.
The output of the choice step is standard at all five levels. No standardness
is imposed on the enlarged last divisor.
-/

namespace Grand.HodgeSignConclusion.R11
open Limit Pointwise Filter

abbrev Family (P : Type) := ℕ → P → ℝ

section Radius
variable {P : Type} [Divisors P]

/-- The coefficient |u|_h from the note. Finiteness is proved under SizeLE. -/
noncomputable def radius (u : P → ℝ) : ℝ := ⨆ p, |u p| / majorant p

theorem radius_spec {u : P → ℝ} {M : ℝ} (h : SizeLE u M) :
    SizeLE u (radius u) ∧ radius u ≤ M := by
  let := Divisors.nonempty P
  have le (p : P) : |u p| / majorant p ≤ M := (div_le_iff₀ (majorant_pos p)).2 (h p)
  have hb : BddAbove (Set.range fun p => |u p| / majorant p) :=
    ⟨M, Set.forall_mem_range.2 le⟩
  exact ⟨fun p => (div_le_iff₀ (majorant_pos p)).1 (le_ciSup hb p), ciSup_le le⟩

theorem radius_family {u : Family P} (h : Sized nat u) :
    Bounded nat (fun i => radius (u i)) ∧ ∀ i, SizeLE (u i) (radius (u i)) := by
  obtain ⟨M,bM,hM⟩ := thin_majorant_iff.1 h
  have size i := (radius_spec (hM i)).1
  refine ⟨bM.of_le fun i => ?_, size⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (size i).nonneg]
  exact (radius_spec (hM i)).2

/-- The first index of K is the step. The first index of L is the approximation
index, as in Four.Ladder. Only levels 0 through 4 are used. -/
noncomputable def repair (K : ℕ → Family P) (i j : ℕ) : P → ℝ :=
  if j < 4 then K j i else fun p => K 4 i p + radius (K 4 i) * majorant p

theorem unchanged (K : ℕ → Family P) {j : ℕ} (hj : j < 4) (i : ℕ) :
    repair K i j = K j i := by simp [repair,hj]

theorem final_nonneg {K : ℕ → Family P} (h : Sized nat (K 4)) (i : ℕ) (p : P) :
    0 ≤ repair K i 4 p := by
  simpa [repair] using
    neg_le_iff_add_nonneg.1 (((radius_family h).2 i).neg_le p)

theorem above {K : ℕ → Family P} (h : Sized nat (K 4)) {j : ℕ} (hj : j ≤ 4) (i : ℕ) :
    IsConvex fun p => repair K i j p - K j i p := by
  rcases hj.lt_or_eq with small | rfl
  · simpa [unchanged K small] using (IsConvex.zero (P := P))
  · simpa [repair] using isConvex_majorant.const_mul ((radius_family h).2 i).nonneg

theorem final_size {K : ℕ → Family P} (h : Sized nat (K 4)) :
    Sized nat fun i => repair K i 4 := by
  simpa [repair] using h.add (Thin.refl.smul (radius_family h).1)

end Radius

variable {n : ℕ} {P : Type} [Classes n P] {z : P → ℝ} {ξ ζ : Class P}
variable {K : ℕ → Family P} {j w : ℕ} {B : ℕ → ℝ}

/-- The source factor at every retained transition is identical. The set
of targets grows by convex domination, even at the last transition. -/
theorem products (h : Sized nat (K 4)) (hj : j < 4) (i : ℕ) :
    admissibleProducts z w (K 0 i) (K (j+1) i) ⊆
      admissibleProducts z w (repair K i 0) (repair K i (j+1)) :=
  auxiliary_mono (above h (Nat.zero_le _) i) (above h hj i)

/-- Transport a fixed approximation with the same witnesses. The error
vector, the index set, and the outer coefficients are all unchanged. -/
theorem keep_within {X : ℕ → Class P} (h : Sized nat (K 4)) (hj : j < 4)
    (old : Within nat B (fun i => admissibleProducts z w (K 0 i) (K (j+1) i)) X) :
    Within nat B (fun i => admissibleProducts z w (repair K i 0) (repair K i (j+1))) X :=
  old.mono (fun _ => le_rfl) (products h hj)

/-- This hypothesis has the quantifier order of Frame.step. In particular,
T' is available before H₀ and the current divisor H are selected. -/
def Step (𝓢 : ℕ → Space P nat) (z : P → ℝ) (w : ℕ) (X : Class P) : Prop :=
  ∀ᶠ T₀ in (atTop : Filter ℕ), ∀ T, ∀ᶠ T' in (atTop : Filter ℕ),
    ∀ᶠ H₀ in large (𝓢 T₀), ∀ H, Std (𝓢 T) H →
      StandardDivisorBound z w H₀ (𝓢 T') fun i => cls (H i) * X

/-- Only the first five convex, size-controlled divisors and the four
representations are required. No level membership or sign at level 4 is
assumed. This also covers a prefix extracted from a longer list. -/
structure Prefix (z : P → ℝ) (ξ ζ : Class P) (K : ℕ → Family P) : Prop where
  control : ∀ j, j ≤ 4 → (∀ i, IsConvex (K j i)) ∧ Sized nat (K j)
  firstξ : Spans nat (fun i => gen (K 0 i) ^ n) fun _ => ξ
  firstζ : Spans nat (fun i => gen (K 0 i) ^ n) fun _ => ζ
  both : ∀ j, j < 4 →
    (Spans nat (fun i => admissibleProducts z 0 (K 0 i) (K (j+1) i)) fun i => cls (K j i) * ξ) ∧
    (Spans nat (fun i => admissibleProducts z 3 (K 0 i) (K (j+1) i)) fun i => cls (K j i) * ζ)

structure Chosen (𝓢 : ℕ → Space P nat) (z : P → ℝ) (ξ ζ : Class P)
    (K : ℕ → Family P) : Prop where
  standard : ∀ j, j ≤ 4 → Std (𝓢 j) (K j)
  above_base : ∀ j, j ≤ 4 → ∀ i, IsConvex fun p => K j i p - K 0 i p
  data : Prefix z ξ ζ K

variable {𝓢 : ℕ → Space P nat}

/-- Choose common levels, intersect all finitely many requirements on H₀
and only then build the divisors. Each new choice works for both classes. -/
theorem simultaneous
    (inc : ∀ {i j}, i ≤ j → 𝓢 i ≤ 𝓢 j)
    (pξ : ∀ᶠ T in atTop, Poly (𝓢 T) n fun _ => ξ)
    (pζ : ∀ᶠ T in atTop, Poly (𝓢 T) n fun _ => ζ)
    (a : Step 𝓢 z 0 ξ) (b : Step 𝓢 z 3 ζ) :
    ∃ t : ℕ → ℕ, Monotone t ∧ ∃ K, Chosen (fun j => 𝓢 (t j)) z ξ ζ K := by
  obtain ⟨T₀,hx,hy,ax,ay⟩ := (pξ.and (pζ.and (a.and b))).exists
  choose f up left right using fun T => ((eventually_ge_atTop T).and ((ax T).and (ay T))).exists
  let t (j : ℕ) : ℕ := j.rec T₀ (fun _ => f)
  have ht : Monotone t := monotone_nat_of_le_succ fun j => up (t j)
  have both j := (left (t j)).and (right (t j))
  obtain ⟨H₀,s₀,x,y,pairs⟩ := exists_std
    (hx.and (hy.and ((Finset.range 4).eventually_all.2 fun j _ => both j)))
  have next (j) (hj : j ∈ Finset.range 4) (H) (s : Std (𝓢 (t j)) H) : ∃ H',
      Std (𝓢 (t (j+1))) H' ∧ (∀ i, IsConvex fun p => H' i p - H₀ i p) ∧
      (Spans nat (fun i => admissibleProducts z 0 (H₀ i) (H' i)) fun i => cls (H i) * ξ) ∧
      (Spans nat (fun i => admissibleProducts z 3 (H₀ i) (H' i)) fun i => cls (H i) * ζ) := by
    have base : Std (𝓢 (t (j+1))) H₀ := s₀.mono (inc (ht (Nat.zero_le (j+1))))
    exact exists_std (base.eventually.and (((pairs j hj).1 H s).and ((pairs j hj).2 H s)))
  choose! g sg hg using next
  let K (j : ℕ) : Family P := j.rec H₀ g
  have hK (j) (hj : j ≤ 4) : Std (𝓢 (t j)) (K j) := by
    induction j with
    | zero => exact s₀
    | succ j ih => exact sg j (Finset.mem_range.2 hj) _ (ih (by omega))
  refine ⟨t,ht,K,hK,?_,⟨fun j hj => ⟨(hK j hj).1,(hK j hj).2⟩,x,y,?_⟩⟩
  · intro j hj
    cases j with
    | zero => intro i; simp [IsConvex.zero]
    | succ j => exact (hg j (Finset.mem_range.2 hj) _ (hK j (by omega))).1
  · intro j hj
    exact (hg j (Finset.mem_range.2 hj) _ (hK j hj.le)).2

/-- The corrected final level still dominates the original first divisor. -/
theorem Chosen.repaired_above_base (q : Chosen 𝓢 z ξ ζ K) (hj : j ≤ 4) (i : ℕ) :
    IsConvex fun p => repair K i j p - K 0 i p :=
  ((above (q.standard 4 le_rfl).2 hj i).add (q.above_base j hj i)).congr
    fun p => by ring

/-- Both original classes climb the repaired ladder. The final level need
not belong to its original space, since it never becomes a step input. -/
theorem Prefix.finish (q : Prefix z ξ ζ K)
    (hn : n ≠ 0) (hz : IsConvex z) (z0 : ∀ p, 0 ≤ z p) (zz : cls z * cls z = 0)
    (zξ : cls z * ξ = 0) (zζ : cls z * ζ = 0) :
    Four.Ladder z (repair K) ∧ Four.Climbs z (repair K) 0 ξ ∧ Four.Climbs z (repair K) 3 ζ := by
  have h4 := (q.control 4 le_rfl).2
  have carry {w : ℕ} {X : Class P} {j : ℕ} (hj : j < 4)
      (h : Spans nat (fun i => admissibleProducts z w (K 0 i) (K (j+1) i))
        fun i => cls (K j i) * X) :
      Spans nat (fun i => admissibleProducts z w (repair K i 0) (repair K i (j+1)))
        fun i => cls (repair K i j) * X :=
    (h.mono (products h4 hj)).congr fun i => by rw [unchanged K hj]
  refine ⟨⟨hn,hz,z0,zz,?_,?_,final_nonneg h4⟩,
    ⟨zξ,q.firstξ,fun j hj => carry (Finset.mem_range.mp hj) (q.both j (Finset.mem_range.mp hj)).1⟩,
    ⟨zζ,q.firstζ,fun j hj => carry (Finset.mem_range.mp hj) (q.both j (Finset.mem_range.mp hj)).2⟩⟩
  · intro i j
    by_cases small : j < 4
    · rw [unchanged K small]
      exact (q.control j small.le).1 i
    · simpa [repair,small] using ((q.control 4 le_rfl).1 i).add
        (isConvex_majorant.const_mul ((radius_family h4).2 i).nonneg)
  · intro j
    by_cases small : j < 4
    · simpa only [unchanged K small] using (q.control j small.le).2
    · simpa [repair,small] using final_size h4

/-- Close the argument from the two step outputs, without using the
upstream orthogonality theorem or any fifth transition. -/
theorem from_steps
    (hn : n ≠ 0) (hz : IsConvex z) (z0 : ∀ p, 0 ≤ z p) (zz : cls z * cls z = 0)
    (zξ : cls z * ξ = 0) (zζ : cls z * ζ = 0)
    (inc : ∀ {i j}, i ≤ j → 𝓢 i ≤ 𝓢 j)
    (pξ : ∀ᶠ T in atTop, Poly (𝓢 T) n fun _ => ξ)
    (pζ : ∀ᶠ T in atTop, Poly (𝓢 T) n fun _ => ζ)
    (a : Step 𝓢 z 0 ξ) (b : Step 𝓢 z 3 ζ)
    (iso : num (ξ * star ξ) = 0) : num (ξ * ζ) = 0 := by
  obtain ⟨_,_,_,q⟩ := simultaneous inc pξ pζ a b
  obtain ⟨lad,x,y⟩ := q.data.finish hn hz z0 zz zξ zζ
  exact lad.orthogonal x y iso

end Grand.HodgeSignConclusion.R11

#print axioms Grand.HodgeSignConclusion.R11.radius_spec
#print axioms Grand.HodgeSignConclusion.R11.keep_within
#print axioms Grand.HodgeSignConclusion.R11.simultaneous
#print axioms Grand.HodgeSignConclusion.R11.Chosen.repaired_above_base
#print axioms Grand.HodgeSignConclusion.R11.Prefix.finish
#print axioms Grand.HodgeSignConclusion.R11.from_steps
