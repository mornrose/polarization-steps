import Polarization.Scalar.Example
import Polarization.Geometry.FourType
import Polarization.Scalar.R10
import Polarization.Geometry.R09
import Polarization.Geometry.R11

/-!
The scalar theorem and the geometric proof are independent. The following
identity checks their concrete exponents on precisely the five levels used.
-/
namespace Polarization

theorem same_schedule (j : ℕ) (hj : j ≤ 4) :
    (Grand.HodgeSignConclusion.Four.t j : ℤ) = WeilPolar.fourSample (5 : ℤ) 1 j := by
  interval_cases j <;> rfl

end Polarization
#print axioms Polarization.same_schedule

/-- R10 over the real numbers, using exactly the uncapped cost assumptions. -/
theorem Polarization.R10.ratio {w δ a : ℝ} {t : ℕ → ℝ}
    (hw : 0 < w) (h : Polarization.R10.Costs 4 w δ a t) : δ / w ≤ 1 / 5 := by
  rw [div_le_div_iff₀ hw (by norm_num : (0 : ℝ) < 5)]
  linarith [Polarization.R10.sharp h]

#print axioms Polarization.R10.ratio
