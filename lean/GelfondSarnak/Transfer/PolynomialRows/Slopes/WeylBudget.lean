module

public import GelfondSarnak.Transfer.PolynomialRows.Slopes.Exceptions
public import GelfondSarnak.Parameters.FrequencyBounds

@[expose] public section

/-! Explicit constants preserve the complete paper exponent through the
Weyl root; no asymptotic loss is hidden in the differencing exponent. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Filter Parameters

/-- A degree-only constant for the explicit slope Weyl estimate. -/
def slopeWeylConstant (degree : ℕ) : ℝ := 2 * degree + 12 * (2 : ℝ) ^ degree + 1

/-- The explicit Weyl constant is at least one, in every degree. -/
theorem slopeWeylConstant_one_le (degree : ℕ) : 1 ≤ slopeWeylConstant degree := by
  unfold slopeWeylConstant
  have hd : (0 : ℝ) ≤ degree := Nat.cast_nonneg _
  have hp : (0 : ℝ) ≤ 2 ^ degree := by positivity
  linarith

/-- Paper: a:weyl, b:sp-pol.
The exact two floor losses and all interval boundary terms fit the full
`N^(-a)` powered Weyl estimate on the actual interval of length `⌊N²⌋`. -/
theorem slope_weyl_budget_le (degree : ℕ) {N a : ℝ}
    (hN : 1 ≤ N) (ha : a ≤ 1) (hB : 2 ≤ N ^ a) (hL : 2 ≤ N ^ (2 : ℝ)) :
    weylBudget degree ⌊N ^ a⌋₊ ⌊N ^ (2 : ℝ)⌋₊ (N ^ (-(1 / 2 : ℝ))) ≤
      slopeWeylConstant degree * N ^ (-a) := by
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have h := weylBudget_floor_le degree hB hL (Real.rpow_pos_of_pos hNpos (-(1 / 2 : ℝ)))
  have hcoef : 0 ≤ 12 * ((2 : ℝ) ^ (degree - 1) - 1) := by
    have hh := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := degree - 1)
    positivity
  have hfirst : 2 * (degree - 1 : ℕ) / N ^ a = (2 * (degree - 1 : ℕ)) * N ^ (-a) := by
    rw [Real.rpow_neg hNpos.le]
    ring
  have hsecond : 12 * ((2 : ℝ) ^ (degree - 1) - 1) * N ^ a / N ^ (2 : ℝ) ≤
      12 * ((2 : ℝ) ^ (degree - 1) - 1) * N ^ (-a) := by
    rw [mul_div_assoc, ← Real.rpow_sub hNpos]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN (by linarith)) hcoef
  have hthird : 1 / (N ^ (2 : ℝ) * N ^ (-(1 / 2 : ℝ))) ≤ N ^ (-a) := by
    rw [← Real.rpow_add hNpos, one_div, ← Real.rpow_neg hNpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hdegree : ((degree - 1 : ℕ) : ℝ) ≤ degree := by exact_mod_cast Nat.sub_le degree 1
  have hpow : (2 : ℝ) ^ (degree - 1) ≤ 2 ^ degree :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le degree 1)
  rw [hfirst] at h
  have hmain := h.trans (add_le_add (add_le_add le_rfl hsecond) hthird)
  calc
    _ ≤ (2 * (degree - 1 : ℕ) + 12 * ((2 : ℝ) ^ (degree - 1) - 1) + 1) * N ^ (-a) := by
      convert hmain using 1 <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold slopeWeylConstant; linarith)
      (Real.rpow_nonneg hNpos.le _)

/-- Taking the Weyl root keeps its entire exponent and an explicit degree-only constant. -/
theorem slope_weyl_root {degree : ℕ} {N a value : ℝ} (hN : 0 < N) (hvalue : 0 ≤ value)
    (hbound : value ^ (2 ^ (degree - 1)) ≤ slopeWeylConstant degree * N ^ (-a)) :
    value ≤ slopeWeylConstant degree * N ^ (-a / ((2 ^ (degree - 1) : ℕ) : ℝ)) := by
  have hp : (0 : ℝ) < ((2 ^ (degree - 1) : ℕ) : ℝ) := by positivity
  have hC := slopeWeylConstant_one_le degree
  have hCp : slopeWeylConstant degree ≤ slopeWeylConstant degree ^ (2 ^ (degree - 1)) := by
    calc
      _ = slopeWeylConstant degree ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hC (Nat.one_le_pow' (degree - 1) 1)
  apply (pow_le_pow_iff_left₀ hvalue (by positivity) (show 2 ^ (degree - 1) ≠ 0 by positivity)).mp
  rw [mul_pow, rpow_nat_power hN.le]
  have he : (-a / ((2 ^ (degree - 1) : ℕ) : ℝ)) * ((2 ^ (degree - 1) : ℕ) : ℝ) = -a := by
    field_simp
  rw [he]
  exact hbound.trans (mul_le_mul_of_nonneg_right hCp (Real.rpow_nonneg hN.le _))

end
end GelfondSarnak.Transfer.PolynomialRows
