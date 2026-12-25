module

public import GelfondSarnak.Parameters.PowerBudgets

@[expose] public section

/-! # The normalization, truncation and finite-union budgets of step selection -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Parameters

open Filter

/-- Paper: `b:sp-inherit`, the square root of the rounded Fourier cutoff retains a factor-two lower
bound. -/
theorem sqrt_floor_rpow_lower {N a : ℝ} (hN : 0 < N)
    (hfloor : N ^ a / 2 ≤ (⌊N ^ a⌋₊ : ℝ)) :
    N ^ (a / 2) / 2 ≤ Real.sqrt (⌊N ^ a⌋₊ : ℝ) := by
  apply Real.le_sqrt_of_sq_le
  have heq : (N ^ (a / 2)) ^ 2 = N ^ a := by
    rw [rpow_nat_power hN.le]
    norm_num
  rw [div_pow, heq]
  norm_num
  have hp := Real.rpow_nonneg hN.le a
  linarith

/-- Paper: `b:sp-inherit`, Fejer error, inherited-frequency count and failure radius give total
failed probability below one. -/
theorem eventually_selection_failure_budget {a tau : ℝ} (ha : 0 < a) (htau : 0 < tau)
    (hsmall : tau ≤ a / 10000) (groups : ℕ) :
    ∀ᶠ N : ℝ in atTop,
      (groups : ℝ) * N ^ (tau / 10) *
        (2 * N ^ (-tau / 4) + 2 / Real.sqrt (⌊N ^ a⌋₊ : ℝ) +
          (⌊N ^ a⌋₊ : ℝ) * N ^ (-4 * a)) < 1 := by
  have he1 : tau / 10 - tau / 4 < 0 := by linarith
  have he2 : tau / 10 - a / 2 < 0 := by linarith
  have he3 : tau / 10 - 3 * a < 0 := by linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_floor_rpow_bounds ha,
    eventually_const_mul_rpow_le (8 * (groups : ℝ)) he1,
    eventually_const_mul_rpow_le (16 * (groups : ℝ)) he2,
    eventually_const_mul_rpow_le (4 * (groups : ℝ)) he3]
    with N hN hfloor h1 h2 h3
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  simp only [Real.rpow_zero] at h1 h2 h3
  have hsqrt := sqrt_floor_rpow_lower hNpos hfloor.2.1
  have hsqrtBound : 2 / Real.sqrt (⌊N ^ a⌋₊ : ℝ) ≤ 4 * N ^ (-a / 2) := by
    calc
      _ ≤ 2 / (N ^ (a / 2) / 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrt
      _ = 4 * N ^ (-a / 2) := by
        rw [show -a / 2 = -(a / 2) by ring, Real.rpow_neg hNpos.le]
        ring
  have hmode : (⌊N ^ a⌋₊ : ℝ) * N ^ (-4 * a) ≤ N ^ (-3 * a) := by
    calc
      _ ≤ N ^ a * N ^ (-4 * a) := mul_le_mul_of_nonneg_right hfloor.2.2 (by positivity)
      _ = _ := by rw [← Real.rpow_add hNpos]; congr 1; ring
  have hinner := add_le_add (add_le_add (le_refl (2 * N ^ (-tau / 4))) hsqrtBound) hmode
  have hmain := mul_le_mul_of_nonneg_left hinner
    (show 0 ≤ (groups : ℝ) * N ^ (tau / 10) by positivity)
  have hp1 : N ^ (tau / 10) * N ^ (-tau / 4) = N ^ (tau / 10 - tau / 4) := by
    rw [← Real.rpow_add hNpos]; congr 1; ring
  have hp2 : N ^ (tau / 10) * N ^ (-a / 2) = N ^ (tau / 10 - a / 2) := by
    rw [← Real.rpow_add hNpos]; congr 1; ring
  have hp3 : N ^ (tau / 10) * N ^ (-3 * a) = N ^ (tau / 10 - 3 * a) := by
    rw [← Real.rpow_add hNpos]; congr 1; ring
  have heq : (groups : ℝ) * N ^ (tau / 10) *
      (2 * N ^ (-tau / 4) + 4 * N ^ (-a / 2) + N ^ (-3 * a)) =
      2 * (groups : ℝ) * N ^ (tau / 10 - tau / 4) +
        4 * (groups : ℝ) * N ^ (tau / 10 - a / 2) +
        (groups : ℝ) * N ^ (tau / 10 - 3 * a) := by
    calc
      _ = 2 * (groups : ℝ) * (N ^ (tau / 10) * N ^ (-tau / 4)) +
        4 * (groups : ℝ) * (N ^ (tau / 10) * N ^ (-a / 2)) +
        (groups : ℝ) * (N ^ (tau / 10) * N ^ (-3 * a)) := by ring
      _ = _ := by rw [hp1, hp2, hp3]
  rw [heq] at hmain
  nlinarith

/-- Paper: `b:sp-inherit`, normalization of a nonroot Weyl mean leaves the paper's stated Fourier
decay. -/
theorem normalized_nonroot_budget {N a : ℝ} (hN : 1 ≤ N) (ha : 0 ≤ a) :
    (N ^ (-a / 400))⁻¹ * N ^ (-a) ≤ N ^ (-a / 25) := by
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  rw [← Real.rpow_neg hNpos.le, ← Real.rpow_add hNpos]
  exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)

/-- Paper: `b:sp-step`, the rounded root cutoff has exactly the required tail bound. -/
theorem root_tail_floor_bound {N a gamma : ℝ} (hN : 0 < N)
    (hfloor : N ^ (a / 20) / 2 ≤ (⌊N ^ (a / 20)⌋₊ : ℝ)) :
    2 / (N ^ (-gamma) * (⌊N ^ (a / 20)⌋₊ : ℝ)) ≤ 4 * N ^ (gamma - a / 20) := by
  calc
    _ ≤ 2 / (N ^ (-gamma) * (N ^ (a / 20) / 2)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left hfloor (by positivity))
    _ = 4 * N ^ (gamma - a / 20) := by
      rw [Real.rpow_sub hN, Real.rpow_neg hN.le]
      field_simp
      <;> norm_num

/-- Paper: `b:sp-inherit`, both the root Weyl mean and the genuine tent tail remain within
`J^(-κ/25)` after normalization. -/
theorem eventually_normalized_root_budget {a gamma : ℝ} (ha : 0 < a) (hgamma : gamma ≤ a / 1000) :
    ∀ᶠ N : ℝ in atTop,
      (N ^ (-a / 400))⁻¹ *
        (N ^ (-a) + 2 / (N ^ (-gamma) * (⌊N ^ (a / 20)⌋₊ : ℝ))) ≤ N ^ (-a / 25) := by
  have he1 : a / 400 - a < -a / 25 := by linarith
  have he2 : a / 400 + gamma - a / 20 < -a / 25 := by linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_floor_rpow_bounds (show 0 < a / 20 by positivity),
    eventually_const_mul_rpow_le 2 he1, eventually_const_mul_rpow_le 8 he2]
    with N hN hfloor h1 h2
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have ht := root_tail_floor_bound (gamma := gamma) hNpos hfloor.2.1
  have hmain := mul_le_mul_of_nonneg_left (add_le_add (le_refl (N ^ (-a))) ht)
    (show 0 ≤ (N ^ (-a / 400))⁻¹ by positivity)
  have heq : (N ^ (-a / 400))⁻¹ * (N ^ (-a) + 4 * N ^ (gamma - a / 20)) =
      N ^ (a / 400 - a) + 4 * N ^ (a / 400 + gamma - a / 20) := by
    rw [show -a / 400 = -(a / 400) by ring, Real.rpow_neg hNpos.le, inv_inv, mul_add]
    have hfirst : N ^ (a / 400) * N ^ (-a) = N ^ (a / 400 - a) := by
      rw [← Real.rpow_add hNpos]; congr 1
    have hsecond : N ^ (a / 400) * N ^ (gamma - a / 20) = N ^ (a / 400 + gamma - a / 20) := by
      rw [← Real.rpow_add hNpos]; congr 1; ring
    rw [hfirst, show N ^ (a / 400) * (4 * N ^ (gamma - a / 20)) =
      4 * (N ^ (a / 400) * N ^ (gamma - a / 20)) by ring, hsecond]
  rw [heq] at hmain
  linarith

end GelfondSarnak.Parameters
