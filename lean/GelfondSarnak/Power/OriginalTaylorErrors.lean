import GelfondSarnak.Power.PolynomialModels
import GelfondSarnak.Power.OriginalRowScales
import GelfondSarnak.Power.FixedPositivePowerBounds
import GelfondSarnak.Parameters.PowerBudgets

/-! # Actual Taylor errors of the original power models

The original phase, multiplier, center, position and full real
displacement are retained. The one-group model uses its actual combined
shift. The two-group model first expands in the actual position and
then uses each actual supplied inner Taylor order.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Filter
open scoped BigOperators

namespace GelfondSarnak.PowerTransfer

/-- Paper: b:sp-pbox. The explicit genuine Taylor error constant
is nonnegative for every exponent and every actual order. -/
theorem taylorRemainderConstant_nonneg (c : ℝ) (degree : ℕ) :
    0 ≤ taylorRemainderConstant c degree := by
  unfold taylorRemainderConstant
  positivity

/-- Paper: b:sp-pbox. The true one-group model error follows
from the actual power Taylor remainder on the whole real displacement
box. No error estimate or replacement polynomial is an input. -/
theorem powerTypeI_original_error (c scale : ℝ) (degree : ℕ)
    {Y center multiplier position z : ℝ} (hY : 0 < Y) (hmultiplier : 0 < multiplier)
    (hcenterLow : Y ≤ center) (hcenterHigh : center ≤ 3 * Y)
    (hshift : |z + position / multiplier| ≤ Y / 2) :
    |scale * (multiplier * (center + z) + position) ^ c -
      (powerTypeIPolynomial c scale degree center multiplier position).eval z| ≤
      |scale| * multiplier ^ c *
        (taylorRemainderConstant c degree * Y ^ (c - (degree + 1 : ℕ)) *
          |z + position / multiplier| ^ (degree + 1)) := by
  have hcombined : 0 < center + (z + position / multiplier) := by
    have hlo := (abs_le.mp hshift).1
    linarith
  have hargument : multiplier * (center + z) + position =
      multiplier * (center + (z + position / multiplier)) := by
    field_simp [hmultiplier.ne']
    <;> ring
  have hactual := powerTaylor_remainder_bound (c := c) degree hY
    hcenterLow hcenterHigh hshift
  calc
    _ = |scale| * multiplier ^ c *
        |(center + (z + position / multiplier)) ^ c -
          powerTaylor c degree center (z + position / multiplier)| := by
      rw [hargument, Real.mul_rpow hmultiplier.le hcombined.le,
        powerTypeIPolynomial_eval]
      rw [← mul_assoc, ← mul_sub, abs_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg hmultiplier.le _)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hactual
      (mul_nonneg (abs_nonneg scale) (Real.rpow_nonneg hmultiplier.le _))

/-- The actual first Taylor expansion in the original position variable. -/
def powerPositionTaylor (c scale : ℝ) (cutoff : ℕ)
    (center multiplier position z : ℝ) : ℝ :=
  scale * powerTaylor c cutoff (multiplier * (center + z)) position

/-- Paper: b:sp-pbox. Expanding first in the actual position
has precisely the original h coefficients and original multiplier powers. -/
theorem powerPositionTaylor_eq (c scale : ℝ) (cutoff : ℕ)
    {center multiplier position z : ℝ} (hmultiplier : 0 ≤ multiplier)
    (hcenter : 0 ≤ center + z) :
    powerPositionTaylor c scale cutoff center multiplier position z =
      ∑ h ∈ Finset.range (cutoff + 1),
        position ^ h * scale * powerBinomial c h * multiplier ^ (c - (h : ℝ)) *
          (center + z) ^ (c - (h : ℝ)) := by
  unfold powerPositionTaylor powerTaylor
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [Real.mul_rpow hmultiplier hcenter]
  ring

/-- Paper: b:sp-pbox. The actual first position expansion has
its genuine Lagrange error at the original product center. -/
theorem powerPositionTaylor_error (c scale : ℝ) (cutoff : ℕ)
    {center multiplier position z : ℝ}
    (hproduct : 0 < multiplier * (center + z))
    (hposition : |position| ≤ (multiplier * (center + z)) / 2) :
    |scale * (multiplier * (center + z) + position) ^ c -
      powerPositionTaylor c scale cutoff center multiplier position z| ≤
      |scale| * (taylorRemainderConstant c cutoff *
        (multiplier * (center + z)) ^ (c - (cutoff + 1 : ℕ)) * |position| ^ (cutoff + 1)) := by
  have hactual := powerTaylor_remainder_bound (c := c) cutoff hproduct le_rfl
    (by linarith : multiplier * (center + z) ≤ 3 * (multiplier * (center + z))) hposition
  unfold powerPositionTaylor
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left hactual (abs_nonneg scale)

/-- Paper: b:sp-pbox. The actual position expansion minus the
original two-group model is exactly the sum of the genuine inner remainders. -/
theorem powerTypeII_inner_error_identity (c scale : ℝ) (cutoff : ℕ) (order : ℕ → ℕ)
    {center multiplier position z : ℝ} (hmultiplier : 0 ≤ multiplier)
    (hcenter : 0 ≤ center + z) :
    powerPositionTaylor c scale cutoff center multiplier position z -
      (powerTypeIIPolynomial c scale cutoff order center multiplier position).eval z =
      ∑ h ∈ Finset.range (cutoff + 1),
        (position ^ h * scale * powerBinomial c h * multiplier ^ (c - (h : ℝ))) *
          ((center + z) ^ (c - (h : ℝ)) - powerTaylor (c - (h : ℝ)) (order h) center z) := by
  rw [powerPositionTaylor_eq c scale cutoff hmultiplier hcenter,
    powerTypeIIPolynomial_eval, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro h _
  ring

/-- Paper: b:sp-pbox. The original two-group polynomial has the
sum of its actual outer position error and actual inner order errors.
All positions and all real displacements in the supplied box are retained. -/
theorem powerTypeII_original_error (c scale : ℝ) (cutoff : ℕ) (order : ℕ → ℕ)
    {Y center multiplier position z : ℝ} (hY : 0 < Y) (hmultiplier : 0 < multiplier)
    (hcenterLow : Y ≤ center) (hcenterHigh : center ≤ 3 * Y)
    (hz : |z| ≤ Y / 2)
    (hposition : |position| ≤ (multiplier * (center + z)) / 2) :
    |scale * (multiplier * (center + z) + position) ^ c -
      (powerTypeIIPolynomial c scale cutoff order center multiplier position).eval z| ≤
      |scale| * (taylorRemainderConstant c cutoff *
        (multiplier * (center + z)) ^ (c - (cutoff + 1 : ℕ)) * |position| ^ (cutoff + 1)) +
      ∑ h ∈ Finset.range (cutoff + 1),
        |position| ^ h * |scale| * |powerBinomial c h| * multiplier ^ (c - (h : ℝ)) *
          (taylorRemainderConstant (c - (h : ℝ)) (order h) *
            Y ^ (c - (h : ℝ) - (order h + 1 : ℕ)) * |z| ^ (order h + 1)) := by
  have hcenter : 0 < center + z := by
    have hlo := (abs_le.mp hz).1
    linarith
  have hproduct : 0 < multiplier * (center + z) := mul_pos hmultiplier hcenter
  have houter := powerPositionTaylor_error c scale cutoff hproduct hposition
  have hinner :
      |powerPositionTaylor c scale cutoff center multiplier position z -
        (powerTypeIIPolynomial c scale cutoff order center multiplier position).eval z| ≤
      ∑ h ∈ Finset.range (cutoff + 1),
        |position| ^ h * |scale| * |powerBinomial c h| * multiplier ^ (c - (h : ℝ)) *
          (taylorRemainderConstant (c - (h : ℝ)) (order h) *
            Y ^ (c - (h : ℝ) - (order h + 1 : ℕ)) * |z| ^ (order h + 1)) := by
    rw [powerTypeII_inner_error_identity c scale cutoff order hmultiplier.le hcenter.le]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro h _
    rw [abs_mul]
    have hactual := powerTaylor_remainder_bound (c := c - (h : ℝ)) (order h)
      hY hcenterLow hcenterHigh hz
    have hscaled := mul_le_mul_of_nonneg_left hactual
      (abs_nonneg (position ^ h * scale * powerBinomial c h * multiplier ^ (c - (h : ℝ))))
    simpa only [abs_mul, abs_pow,
      abs_of_nonneg (Real.rpow_nonneg hmultiplier.le (c - (h : ℝ)))] using hscaled
  exact (abs_sub_le _ (powerPositionTaylor c scale cutoff center multiplier position z) _).trans
    (add_le_add houter hinner)

end GelfondSarnak.PowerTransfer
