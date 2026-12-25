module

public import GelfondSarnak.Recurrence.Counting
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-! # The continuous periodic tent and its two affine pieces -/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory Complex
open scoped Interval

namespace GelfondSarnak.Fourier

/-- Paper: Fourier tools, b:sp-upperdraw, b:sp-lowerdraw. -/
def circleTent (r : ℝ) (x : UnitAddCircle) : ℝ := max 0 (1 - ‖x‖ / r)

/-- Paper: a:weyl-inverse. The circle and real periodic-tent conventions agree. -/
theorem circleTent_real (r x : ℝ) :
    circleTent r (x : UnitAddCircle) = Recurrence.periodicTent r x := rfl

/-- Paper: Fourier tools. -/
theorem continuous_circleTent (r : ℝ) : Continuous (circleTent r) :=
  continuous_const.max (continuous_const.sub (continuous_norm.div_const r))

/-- Paper: Fourier tools. -/
theorem circleTent_nonneg (r : ℝ) (x : UnitAddCircle) : 0 ≤ circleTent r x := le_max_left _ _

/-- Paper: Fourier tools. -/
theorem circleTent_le_one {r : ℝ} (hr : 0 < r) (x : UnitAddCircle) : circleTent r x ≤ 1 := by
  exact max_le (by norm_num) (sub_le_self _ (div_nonneg (norm_nonneg _) hr.le))

/-- Paper: Fourier tools. -/
theorem circleTent_eq_zero_of_le_norm {r : ℝ} (hr : 0 < r) (x : UnitAddCircle)
    (hx : r ≤ ‖x‖) : circleTent r x = 0 := by
  apply max_eq_left
  have hdiv : 1 ≤ ‖x‖ / r := (le_div_iff₀ hr).mpr (by simpa using hx)
  linarith

/-- Paper: Fourier tools. -/
theorem circleTent_zero {r : ℝ} (hr : 0 < r) : circleTent r 0 = 1 := by
  simp [circleTent]

/-- Paper: Fourier tools. -/
theorem circleTent_neg (r : ℝ) (x : UnitAddCircle) : circleTent r (-x) = circleTent r x := by
  simp [circleTent]

private theorem circle_norm_real_half (x : ℝ) (hx : |x| ≤ 1 / 2) :
    ‖(x : UnitAddCircle)‖ = |x| := by
  exact (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by simpa using hx)

/-- Paper: Fourier tools. The left affine piece includes both endpoints. -/
theorem circleTent_left_piece {r x : ℝ} (hr : 0 < r) (hrhalf : r ≤ 1 / 2)
    (hx : x ∈ Icc (-r) 0) : circleTent r (x : UnitAddCircle) = 1 + x / r := by
  have hnorm := circle_norm_real_half x (by rw [abs_of_nonpos hx.2]; linarith [hx.1])
  have hnonneg : 0 ≤ 1 + x / r := by
    have h := (le_div_iff₀ hr).mpr (show -1 * r ≤ x by linarith [hx.1])
    linarith
  simp only [circleTent, hnorm, abs_of_nonpos hx.2, neg_div, sub_neg_eq_add,
    max_eq_right hnonneg]

/-- Paper: Fourier tools. The right affine piece includes both endpoints. -/
theorem circleTent_right_piece {r x : ℝ} (hr : 0 < r) (hrhalf : r ≤ 1 / 2)
    (hx : x ∈ Icc 0 r) : circleTent r (x : UnitAddCircle) = 1 - x / r := by
  have hnorm := circle_norm_real_half x (by rw [abs_of_nonneg hx.1]; exact hx.2.trans hrhalf)
  have hnonneg : 0 ≤ 1 - x / r := by
    have h := (div_le_iff₀ hr).mpr (show x ≤ 1 * r by simpa using hx.2)
    linarith
  simp only [circleTent, hnorm, abs_of_nonneg hx.1, max_eq_right hnonneg]

/-- Paper: Fourier tools. A tent-weighted circle integral is exactly
the sum of its two affine real integrals; the complementary pieces vanish. -/
theorem integral_circleTent_mul {r : ℝ} (hr : 0 < r) (hrhalf : r ≤ 1 / 2)
    (f : UnitAddCircle → ℂ) (hf : Continuous f) :
    (∫ x : UnitAddCircle, f x * (circleTent r x : ℂ)) =
      (∫ x in -r..0, f (x : UnitAddCircle) * (1 + x / r : ℝ)) +
      (∫ x in 0..r, f (x : UnitAddCircle) * (1 - x / r : ℝ)) := by
  let g : ℝ → ℂ := fun x => f (x : UnitAddCircle) * (circleTent r (x : UnitAddCircle) : ℂ)
  have hg : Continuous g :=
    (hf.comp (AddCircle.continuous_mk' (1 : ℝ))).mul
      (Complex.continuous_ofReal.comp ((continuous_circleTent r).comp (AddCircle.continuous_mk' (1 : ℝ))))
  have hint (a b : ℝ) : IntervalIntegrable g volume a b := hg.intervalIntegrable a b
  have hleft : (∫ x in (-1 / 2 : ℝ)..(-r), g x) = 0 := by
    rw [← intervalIntegral.integral_zero (a := (-1 / 2 : ℝ)) (b := -r)]
    apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
    intro x hx
    have hxneg : x < 0 := by linarith [hx.2]
    have hnorm := circle_norm_real_half x (by rw [abs_of_neg hxneg]; linarith [hx.1])
    have hfar : r ≤ ‖(x : UnitAddCircle)‖ := by rw [hnorm, abs_of_neg hxneg]; linarith [hx.2]
    simp only [g, circleTent_eq_zero_of_le_norm hr _ hfar, Complex.ofReal_zero, mul_zero]
  have hright : (∫ x in r..(1 / 2 : ℝ), g x) = 0 := by
    rw [← intervalIntegral.integral_zero (a := r) (b := (1 / 2 : ℝ))]
    apply intervalIntegral.integral_congr_Ioo_of_le hrhalf
    intro x hx
    have hxpos : 0 < x := hr.trans hx.1
    have hnorm := circle_norm_real_half x (by rw [abs_of_pos hxpos]; exact hx.2.le)
    have hfar : r ≤ ‖(x : UnitAddCircle)‖ := by rw [hnorm, abs_of_pos hxpos]; exact hx.1.le
    simp only [g, circleTent_eq_zero_of_le_norm hr _ hfar, Complex.ofReal_zero, mul_zero]
  have hmidleft : (∫ x in -r..0, g x) =
      ∫ x in -r..0, f (x : UnitAddCircle) * (1 + x / r : ℝ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith : -r ≤ 0)] at hx
    simp only [g, circleTent_left_piece hr hrhalf hx]
  have hmidright : (∫ x in 0..r, g x) =
      ∫ x in 0..r, f (x : UnitAddCircle) * (1 - x / r : ℝ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hr.le] at hx
    simp only [g, circleTent_right_piece hr hrhalf hx]
  have hpre := UnitAddCircle.intervalIntegral_preimage (-1 / 2)
    (fun x : UnitAddCircle => f x * (circleTent r x : ℂ))
  have hpre' : (∫ x : UnitAddCircle, f x * (circleTent r x : ℂ)) =
      ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), g x := by
    convert hpre.symm using 1 <;> norm_num [g]
  rw [hpre', ← intervalIntegral.integral_add_adjacent_intervals (hint (-1 / 2) (-r))
      (hint (-r) (1 / 2)),
    ← intervalIntegral.integral_add_adjacent_intervals (hint (-r) 0) (hint 0 (1 / 2)),
    ← intervalIntegral.integral_add_adjacent_intervals (hint 0 r) (hint r (1 / 2)),
    hleft, hright, hmidleft, hmidright]
  ring

end GelfondSarnak.Fourier
