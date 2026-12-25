module

public import GelfondSarnak.Transfer.PolynomialRows.Slopes.Normalization
public import GelfondSarnak.Parameters.SelectionBudgets

@[expose] public section

/-! The exact Fourier truncation and normalization budget for slope samples. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Filter Parameters

/-- Paper: b:sp-lin, a:fejer.
The paper's cutoff `N^(8ω)` yields the full `N^(-4ω)` discrepancy,
including both floor and normalization losses. -/
theorem eventually_slope_discrepancy_budget {degree B : ℕ}
    (hdegree : 1 ≤ degree) (hB : degree + 10 ≤ B) :
    ∀ᶠ N : ℝ in atTop,
      0 < ⌊N ^ (8 * rowOmega degree)⌋₊ ∧
      2 * N ^ (-(10 * (weightG degree B : ℝ))) ≤ 1 / 2 ∧
      2 / Real.sqrt (⌊N ^ (8 * rowOmega degree)⌋₊ : ℝ) +
        (⌊N ^ (8 * rowOmega degree)⌋₊ : ℝ) *
          (4 * N ^ (-(10 * (weightG degree B : ℝ)))) ≤
        5 * N ^ (-(4 * rowOmega degree)) := by
  have ho := rowOmega_bounds hdegree
  have hoPos : 0 < rowOmega degree := ho.1
  have hoSmall := rowOmega_le_small hdegree
  have hGnat : 1 ≤ weightG degree B := (weight_parameters_pos hdegree hB).2.1
  have hG : (1 : ℝ) ≤ weightG degree B := by exact_mod_cast hGnat
  have hgap : 8 * rowOmega degree - 10 * (weightG degree B : ℝ) < -(4 * rowOmega degree) := by
    linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_floor_rpow_bounds (show 0 < 8 * rowOmega degree by positivity),
    eventually_const_mul_rpow_le 4 (show -(10 * (weightG degree B : ℝ)) < 0 by linarith),
    eventually_const_mul_rpow_le 4 hgap] with N hN hfloor hmean hmode
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hsqrt := sqrt_floor_rpow_lower hNpos hfloor.2.1
  have hsqrt' : N ^ (4 * rowOmega degree) / 2 ≤
      Real.sqrt (⌊N ^ (8 * rowOmega degree)⌋₊ : ℝ) := by
    simpa only [show 8 * rowOmega degree / 2 = 4 * rowOmega degree by ring] using hsqrt
  have hfirst : 2 / Real.sqrt (⌊N ^ (8 * rowOmega degree)⌋₊ : ℝ) ≤
      4 * N ^ (-(4 * rowOmega degree)) := by
    calc
      _ ≤ 2 / (N ^ (4 * rowOmega degree) / 2) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrt'
      _ = _ := by rw [Real.rpow_neg hNpos.le]; ring
  have hsecond : (⌊N ^ (8 * rowOmega degree)⌋₊ : ℝ) *
      (4 * N ^ (-(10 * (weightG degree B : ℝ)))) ≤ N ^ (-(4 * rowOmega degree)) := by
    calc
      _ ≤ N ^ (8 * rowOmega degree) * (4 * N ^ (-(10 * (weightG degree B : ℝ)))) :=
        mul_le_mul_of_nonneg_right hfloor.2.2 (by positivity)
      _ = 4 * N ^ (8 * rowOmega degree - 10 * (weightG degree B : ℝ)) := by
        rw [mul_left_comm, ← Real.rpow_add hNpos]
        congr 1
      _ ≤ _ := hmode
  simp only [Real.rpow_zero] at hmean
  exact ⟨hfloor.1, by linarith, by linarith⟩

end
end GelfondSarnak.Transfer.PolynomialRows
