module

public import GelfondSarnak.Parameters.PowerBudgets
public import GelfondSarnak.Parameters.MonomialWeyl

@[expose] public section

/-! # The complete floor and power budget in the node's Weyl estimate -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Parameters

open Filter Targets

/-- Paper: `b:sp-inherit`, the two integer floors cost only the displayed factors two. -/
theorem weylBudget_floor_le (s : ℕ) {x y gap : ℝ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hgap : 0 < gap) :
    weylBudget s ⌊x⌋₊ ⌊y⌋₊ gap ≤
      2 * (s - 1 : ℕ) / x +
        12 * ((2 : ℝ) ^ (s - 1) - 1) * x / y + 1 / (y * gap) := by
  have hxpos : 0 < x := by linarith
  have hypos : 0 < y := by linarith
  have hB := half_le_floor hx
  have hL := half_le_floor hy
  have hLpos : (0 : ℝ) < ⌊y⌋₊ := by linarith
  have hBupper : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hxpos.le
  have hcoef : 0 ≤ 6 * ((2 : ℝ) ^ (s - 1) - 1) := by
    have hh : (1 : ℝ) ≤ 2 ^ (s - 1) := one_le_pow₀ (by norm_num)
    positivity
  have hone : (s - 1 : ℕ) / (⌊x⌋₊ : ℝ) ≤ 2 * (s - 1 : ℕ) / x := by
    calc
      _ ≤ (s - 1 : ℕ) / (x / 2) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hB
      _ = _ := by ring
  have htwo : vdError (s - 1) ⌊x⌋₊ ⌊y⌋₊ ≤
      12 * ((2 : ℝ) ^ (s - 1) - 1) * x / y := by
    unfold vdError
    calc
      _ ≤ (6 * ((2 : ℝ) ^ (s - 1) - 1) * x) / (⌊y⌋₊ : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hBupper hcoef) hLpos.le
      _ ≤ (6 * ((2 : ℝ) ^ (s - 1) - 1) * x) / (y / 2) :=
        div_le_div_of_nonneg_left (mul_nonneg hcoef hxpos.le) (by positivity) hL
      _ = _ := by ring
  have hthree : 1 / (2 * (⌊y⌋₊ : ℝ) * gap) ≤ 1 / (y * gap) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith : y ≤ 2 * (⌊y⌋₊ : ℝ)) hgap.le
  exact add_le_add (add_le_add hone htwo) hthree

/-- Paper: `b:sp-inherit`, the three Weyl error terms have their exact real exponents. -/
theorem weylBudget_rpow_le (s : ℕ) {N nu lambda : ℝ} (hN : 0 < N)
    (hB : 2 ≤ N ^ (nu * lambda)) (hL : 2 ≤ N ^ nu) :
    weylBudget s ⌊N ^ (nu * lambda)⌋₊ ⌊N ^ nu⌋₊ (N ^ (-nu / 2)) ≤
      (2 * (s - 1 : ℕ)) * N ^ (-(nu * lambda)) +
        (12 * ((2 : ℝ) ^ (s - 1) - 1)) * N ^ (nu * lambda - nu) + N ^ (-nu / 2) := by
  have hh := weylBudget_floor_le s hB hL (Real.rpow_pos_of_pos hN (-nu / 2))
  convert hh using 1
  congr 1
  · congr 1
    · rw [Real.rpow_neg hN.le]
      ring
    · rw [Real.rpow_sub hN]
      ring
  · have heq : N ^ nu * N ^ (-nu / 2) = N ^ (nu / 2) := by
      rw [← Real.rpow_add hN]
      congr 1
      ring
    rw [heq]
    rw [show -nu / 2 = -(nu / 2) by ring, Real.rpow_neg hN.le]
    rw [one_div]

/-- Paper: `b:sp-inherit`, every strict exponent margin gives a uniform eventually valid Weyl
budget. -/
theorem eventually_weylBudget_le (s : ℕ) {nu lambda eta : ℝ}
    (hnu : 0 < nu) (hlambda : 0 < lambda)
    (hfirst : eta < lambda) (hsecond : eta < 1 - lambda) (hthird : eta < 1 / 2) :
    ∀ᶠ N : ℝ in atTop,
      weylBudget s ⌊N ^ (nu * lambda)⌋₊ ⌊N ^ nu⌋₊ (N ^ (-nu / 2)) ≤ N ^ (-(nu * eta)) := by
  have ha : -(nu * lambda) < -(nu * eta) := by nlinarith
  have hb : nu * lambda - nu < -(nu * eta) := by nlinarith
  have hc : -nu / 2 < -(nu * eta) := by nlinarith
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_constant_le_rpow (mul_pos hnu hlambda) 2,
    eventually_constant_le_rpow hnu 2,
    eventually_const_mul_rpow_le (3 * (2 * (s - 1 : ℕ))) ha,
    eventually_const_mul_rpow_le (3 * (12 * ((2 : ℝ) ^ (s - 1) - 1))) hb,
    eventually_const_mul_rpow_le 3 hc]
    with N hN hB hL hfirst' hsecond' hthird'
  have hh := weylBudget_rpow_le s (zero_lt_one.trans_le hN) hB hL
  nlinarith

/-- Paper: `b:window-tree`, the paper's differencing exponent is much smaller than one half. -/
theorem lambdaStar_lt_half {shape : LocalShape} (fixed : LocalFixed shape) : fixed.lambdaStar < 1 / 2 := by
  have hs : (1 : ℝ) ≤ shape.degree := by exact_mod_cast shape.degree_pos
  change fixed.testPower / (100 * (shape.degree : ℝ)) < 1 / 2
  apply (div_lt_iff₀ (by positivity)).2
  linarith [fixed.testPower_le]

/-- Paper: `b:window-tree`, the `2^(s-1)`th Weyl power leaves exactly half the differencing
exponent. -/
theorem kappa_weyl_power {shape : LocalShape} (fixed : LocalFixed shape) :
    fixed.kappa * ((2 ^ (shape.degree - 1) : ℕ) : ℝ) = fixed.lambdaStar / 2 := by
  have hpow : (2 : ℝ) ^ shape.degree = (2 : ℝ) ^ (shape.degree - 1) * 2 := by
    rw [← pow_succ]
    congr 1
    have := shape.degree_pos
    omega
  unfold LocalFixed.kappa
  push_cast
  rw [hpow]
  field_simp

/-- Paper: `b:sp-inherit`, the paper's chosen lengths give a uniform bound `J^(-κ)` after the Weyl
root. -/
theorem eventually_node_weylBudget {shape : LocalShape} (fixed : LocalFixed shape)
    {nu : ℝ} (hnu : 0 < nu) :
    ∀ᶠ N : ℝ in atTop,
      weylBudget shape.degree ⌊N ^ (nu * fixed.lambdaStar)⌋₊ ⌊N ^ nu⌋₊ (N ^ (-nu / 2)) ≤
        (N ^ (-(fixed.kappa * nu))) ^ (2 ^ (shape.degree - 1)) := by
  have hLam := lambdaStar_pos fixed
  have hLamHalf := lambdaStar_lt_half fixed
  have hm := kappa_weyl_power fixed
  have hfirst : fixed.kappa * ((2 ^ (shape.degree - 1) : ℕ) : ℝ) < fixed.lambdaStar := by linarith
  have hsecond : fixed.kappa * ((2 ^ (shape.degree - 1) : ℕ) : ℝ) < 1 - fixed.lambdaStar := by linarith
  have hthird : fixed.kappa * ((2 ^ (shape.degree - 1) : ℕ) : ℝ) < 1 / 2 := by linarith
  filter_upwards [eventually_weylBudget_le shape.degree hnu hLam hfirst hsecond hthird,
    eventually_ge_atTop (1 : ℝ)] with N hbudget hN
  rw [rpow_nat_power (zero_le_one.trans hN)]
  convert hbudget using 1
  congr 1
  ring

end GelfondSarnak.Parameters
