module

public import GelfondSarnak.Transfer.PolynomialRows.CoordinateChange

@[expose] public section

/-! The exact original radius hierarchy absorbs every binomial higher-return contribution to
movement. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters

/-- Positive degree gives ample room in the paper's radius exponent. -/
theorem weightH_large {degree : ℕ} (hdegree : 1 ≤ degree) : 1000 ≤ weightH degree := by
  have hd : 0 < degree := by omega
  have hCpos : 0 < weightC degree := by unfold weightC; positivity
  have hC : 1 ≤ weightC degree := by omega
  unfold weightH
  omega

/-- Each positive Taylor order has the same strictly smaller radius
factor; all binomial and shift losses are explicit. -/
theorem shiftReturnDelta_le {degree : ℕ} (hdegree : 1 ≤ degree)
    {N : ℝ} (hN : 1 ≤ N) (R₀ rowOrder l : ℕ) (hR₀ : (R₀ : ℝ) ≤ N)
    (hl : 1 ≤ l) (hldegree : l ≤ degree) :
    shiftReturnDelta degree N (N ^ 2) R₀ rowOrder l ≤
      ((degree : ℝ) + 1) * (2 : ℝ) ^ degree * N ^ (3 - (weightH degree : ℝ)) *
        N ^ (-((weightH degree * rowOrder : ℕ) : ℝ)) := by
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hH : (2 : ℝ) ≤ weightH degree := by exact_mod_cast (show 2 ≤ weightH degree by have := weightH_large hdegree; omega)
  have hlR : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hldR : (l : ℝ) ≤ degree := by exact_mod_cast hldegree
  have hcoeff : ((l : ℝ) + 1) * (2 : ℝ) ^ l ≤ ((degree : ℝ) + 1) * (2 : ℝ) ^ degree :=
    mul_le_mul (by linarith) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hldegree) (by positivity) (by positivity)
  have hpow : (N ^ (2 : ℕ)) ^ l = N ^ ((2 : ℝ) * l) := by
    rw [← Real.rpow_natCast N 2, rpow_nat_power hNpos.le]
    norm_num
  have hscale : (N ^ (2 : ℕ)) ^ l * R₀ * N ^ (-((weightH degree * (rowOrder + l) : ℕ) : ℝ)) ≤
      N ^ (3 - (weightH degree : ℝ)) * N ^ (-((weightH degree * rowOrder : ℕ) : ℝ)) := by
    calc
      _ ≤ (N ^ (2 : ℕ)) ^ l * N * N ^ (-((weightH degree * (rowOrder + l) : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR₀ (by positivity)) (by positivity)
      _ = N ^ ((2 : ℝ) * l + 1 - (weightH degree : ℝ) * (rowOrder + l)) := by
        rw [hpow]
        calc
          _ = N ^ ((2 : ℝ) * l) * N ^ (1 : ℝ) * N ^ (-((weightH degree * (rowOrder + l) : ℕ) : ℝ)) := by rw [Real.rpow_one]
          _ = _ := by
            rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
            congr 1
            push_cast
            ring
      _ ≤ N ^ (3 - (weightH degree : ℝ) - (weightH degree : ℝ) * rowOrder) := by
        apply Real.rpow_le_rpow_of_exponent_le hN
        nlinarith
      _ = _ := by
        rw [← Real.rpow_add hNpos]
        congr 1
        push_cast
        ring
  unfold shiftReturnDelta
  have hh := mul_le_mul hcoeff hscale (by positivity) (by positivity)
  convert hh using 1 <;> ring

/-- Summing all actual Taylor orders costs only the fixed degree factor. -/
theorem sum_shiftReturnDelta_le {degree : ℕ} (hdegree : 1 ≤ degree)
    {N : ℝ} (hN : 1 ≤ N) (R₀ rowOrder : ℕ) (hR₀ : (R₀ : ℝ) ≤ N) :
    (∑ i ∈ Finset.range degree, shiftReturnDelta degree N (N ^ 2) R₀ rowOrder (i + 1)) ≤
      (degree : ℝ) * ((degree : ℝ) + 1) * (2 : ℝ) ^ degree * N ^ (3 - (weightH degree : ℝ)) *
        N ^ (-((weightH degree * rowOrder : ℕ) : ℝ)) := by
  calc
    _ ≤ ∑ _i ∈ Finset.range degree, ((degree : ℝ) + 1) * (2 : ℝ) ^ degree * N ^ (3 - (weightH degree : ℝ)) *
        N ^ (-((weightH degree * rowOrder : ℕ) : ℝ)) := by
      apply Finset.sum_le_sum
      intro i hi
      exact shiftReturnDelta_le hdegree hN R₀ rowOrder (i + 1) hR₀ (by omega)
        (by have := Finset.mem_range.mp hi; omega)
    _ = _ := by simp; ring

/-- Paper: b:sp-move.
The full higher-return contribution is at most half the required
`N^(-3)` relative radius error, uniformly in the chosen original row order
and in every allowed `R₀`. -/
theorem eventually_movement_return_budget (degree B : ℕ) (hdegree : 1 ≤ degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (R₀ rowOrder : ℕ), (R₀ : ℝ) ≤ N →
      (B : ℝ) * N ^ (1 / 10 : ℝ) *
        (∑ i ∈ Finset.range degree, shiftReturnDelta degree N (N ^ 2) R₀ rowOrder (i + 1)) ≤
          (N ^ (-3 : ℝ) / 2) * N ^ (-((weightH degree * rowOrder : ℕ) : ℝ)) := by
  let constant := (B : ℝ) * degree * ((degree : ℝ) + 1) * (2 : ℝ) ^ degree
  have hH : (1000 : ℝ) ≤ weightH degree := by exact_mod_cast weightH_large hdegree
  have hexp : (1 / 10 : ℝ) + (3 - (weightH degree : ℝ)) < -3 := by linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_const_mul_rpow_le (2 * constant) hexp]
    with N hN hbudget
  intro R₀ rowOrder hR₀
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hhalf : constant * N ^ ((1 / 10 : ℝ) + (3 - (weightH degree : ℝ))) ≤ N ^ (-3 : ℝ) / 2 := by
    linarith
  calc
    _ ≤ (B : ℝ) * N ^ (1 / 10 : ℝ) *
        ((degree : ℝ) * ((degree : ℝ) + 1) * (2 : ℝ) ^ degree * N ^ (3 - (weightH degree : ℝ)) *
          N ^ (-((weightH degree * rowOrder : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left (sum_shiftReturnDelta_le hdegree hN R₀ rowOrder hR₀) (by positivity)
    _ = (constant * N ^ ((1 / 10 : ℝ) + (3 - (weightH degree : ℝ)))) *
        N ^ (-((weightH degree * rowOrder : ℕ) : ℝ)) := by
      rw [Real.rpow_add hNpos]
      dsimp only [constant]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hhalf (by positivity)

end
end GelfondSarnak.Transfer.PolynomialRows
