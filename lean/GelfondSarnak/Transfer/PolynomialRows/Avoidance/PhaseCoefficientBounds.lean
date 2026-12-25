module

public import GelfondSarnak.Transfer.PolynomialRows.Multibase.RationalReduction

@[expose] public section

/-! Explicit rational coefficient sizes for the three single-base choices,
with a general exponent calculation reusable by the multibase argument. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Filter Parameters

/-- Fixed factors are paid by a strict exponent margin; all variable
numerators and denominators remain universally quantified. -/
theorem eventually_three_factor_quotient {constant aPower bPower cPower denominatorPower decay : ℝ}
    (hmargin : aPower + bPower + cPower - denominatorPower < -decay) :
    ∀ᶠ N : ℝ in atTop, ∀ a b c R : ℝ,
      |a| ≤ N ^ aPower → |b| ≤ N ^ bPower → |c| ≤ N ^ cPower →
      N ^ denominatorPower ≤ R →
      |constant * a * b * c / R| ≤ N ^ (-decay) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_const_mul_rpow_le |constant| hmargin] with N hN hbudget
  intro a b c R ha hb hc hR
  have hRpos : 0 < R := (Real.rpow_pos_of_pos hN _).trans_le hR
  have hprod : |a| * |b| * |c| ≤ N ^ (aPower + bPower + cPower) := by
    calc
      _ ≤ N ^ aPower * N ^ bPower * N ^ cPower :=
        mul_le_mul (mul_le_mul ha hb (abs_nonneg _) (Real.rpow_nonneg hN.le _)) hc
          (abs_nonneg _) (by positivity)
      _ = _ := by rw [Real.rpow_add hN, Real.rpow_add hN]
  rw [abs_div, abs_of_pos hRpos, abs_mul, abs_mul, abs_mul]
  calc
    _ = |constant| * (|a| * |b| * |c|) / R := by ring
    _ ≤ |constant| * N ^ (aPower + bPower + cPower) / R :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (abs_nonneg _)) hRpos.le
    _ ≤ |constant| * N ^ (aPower + bPower + cPower) / N ^ denominatorPower :=
      div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hN _) hR
    _ = |constant| * N ^ (aPower + bPower + cPower - denominatorPower) := by
      rw [Real.rpow_sub hN]
      ring
    _ ≤ _ := hbudget

/-- The selected original slack is small enough for all three rational
phase numerators, including the integer multiplier in the low case. -/
theorem rational_phase_exponent_margins {degree : ℕ} (hdegree : 1 ≤ degree) :
    10 * rowOmega degree + 30 * rowOmega degree ^ 4 - 1 / 10 < -(2 / 25 : ℝ) ∧
    1 / 10 + 10 * rowOmega degree + 30 * rowOmega degree ^ 4 - 1 / 4 < -(2 / 25 : ℝ) ∧
    10 * rowOmega degree + 31 * rowOmega degree ^ 4 - 1 / 4 < -(2 / 25 : ℝ) := by
  have ho := (rowOmega_bounds hdegree).1
  have hone := (rowOmega_bounds hdegree).2
  have hsmall := rowOmega_le_tiny hdegree
  have hfour : rowOmega degree ^ 4 ≤ rowOmega degree := by
    have hcube := pow_le_one₀ ho.le hone (n := 3)
    nlinarith [mul_le_mul_of_nonneg_right hcube ho.le]
  constructor
  · linarith
  constructor <;> linarith

/-- Paper: b:sp-avoid, b:sp-scalar.
The high-height scalar has each of its two actual rational coefficients
bounded by `N^(-0.08)`, uniformly in the signed test frequencies. -/
theorem eventually_high_phase_coefficient {degree : ℕ} (hdegree : 1 ≤ degree) :
    ∀ᶠ N : ℝ in atTop, ∀ z k R : ℝ,
      |z| ≤ N ^ (10 * rowOmega degree) →
      |k| ≤ N ^ (30 * rowOmega degree ^ 4) →
      N ^ (1 / 10 : ℝ) ≤ R → |(degree : ℝ) * z * k / R| ≤ N ^ (-(2 / 25 : ℝ)) := by
  have h := eventually_three_factor_quotient (constant := (degree : ℝ))
    (aPower := 10 * rowOmega degree) (bPower := 30 * rowOmega degree ^ 4)
    (cPower := 0) (denominatorPower := 1 / 10) (decay := 2 / 25)
    (by simpa only [add_zero] using (rational_phase_exponent_margins hdegree).1)
  filter_upwards [h] with N hN
  intro z k R hz hk hR
  simpa only [abs_one, Real.rpow_zero, mul_one] using hN z k 1 R hz hk (by simp) hR

/-- Paper: b:sp-avoid, b:sp-scalar.
The actual low-height integer multiplier still leaves the retained-row
rational coefficient within `N^(-0.08)`. -/
theorem eventually_low_phase_coefficient {degree : ℕ} (hdegree : 1 ≤ degree) :
    ∀ᶠ N : ℝ in atTop, ∀ w z l R : ℝ,
      |w| ≤ N ^ (1 / 10 : ℝ) → |z| ≤ N ^ (10 * rowOmega degree) →
      |l| ≤ N ^ (30 * rowOmega degree ^ 4) →
      N ^ (1 / 4 : ℝ) ≤ R → |(degree : ℝ) * w * z * l / R| ≤ N ^ (-(2 / 25 : ℝ)) :=
  eventually_three_factor_quotient (rational_phase_exponent_margins hdegree).2.1

/-- Paper: b:sp-avoid, b:sp-scalar.
The position difference is retained in the actual rational coefficient
and is paid by exactly one additional `ω^4` exponent. -/
theorem eventually_difference_phase_coefficient {degree : ℕ} (hdegree : 1 ≤ degree) :
    ∀ᶠ N : ℝ in atTop, ∀ z l positionDifference R : ℝ,
      |z| ≤ N ^ (10 * rowOmega degree) →
      |l| ≤ N ^ (30 * rowOmega degree ^ 4) →
      |positionDifference| ≤ N ^ (rowOmega degree ^ 4) →
      N ^ (1 / 4 : ℝ) ≤ R →
      |(-(degree : ℝ) * (degree - 1 : ℕ)) * z * l * positionDifference / R| ≤ N ^ (-(2 / 25 : ℝ)) := by
  apply eventually_three_factor_quotient
  have h := (rational_phase_exponent_margins hdegree).2.2
  linarith

end
end GelfondSarnak.Transfer.PolynomialRows
