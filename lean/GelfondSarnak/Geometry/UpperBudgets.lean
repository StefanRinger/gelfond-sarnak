module

public import GelfondSarnak.Geometry.UpperCounting
public import GelfondSarnak.Parameters.PowerBudgets

@[expose] public section

/-! # Uniform eventual power budgets for the upper-test Fourier count -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.TestGeometry

open Filter

/-- Paper: b:mb-upper. The differencing floor loses at most a factor two; the interval length keeps
its full lower bound. -/
theorem upper_weyl_budget_of_scales (s : ℕ) {L : ℕ} {x y gap : ℝ}
    (hx : 2 ≤ x) (hy : 0 < y) (hL : y ≤ L) (hgap : 0 < gap) :
    (s - 1 : ℕ) / (⌊x⌋₊ : ℝ) + vdError (s - 1) ⌊x⌋₊ L + 1 / (2 * L * gap) ≤
      2 * (s - 1 : ℕ) / x +
        6 * ((2 : ℝ) ^ (s - 1) - 1) * x / y + 1 / (2 * y * gap) := by
  have hxpos : 0 < x := by linarith
  have hLpos : (0 : ℝ) < L := hy.trans_le hL
  have hfloor := Parameters.half_le_floor hx
  have hfloorup : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hxpos.le
  have hcoef : 0 ≤ 6 * ((2 : ℝ) ^ (s - 1) - 1) := by
    have h := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := s - 1)
    positivity
  have hfirst : (s - 1 : ℕ) / (⌊x⌋₊ : ℝ) ≤ 2 * (s - 1 : ℕ) / x := by
    calc
      _ ≤ (s - 1 : ℕ) / (x / 2) := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hfloor
      _ = _ := by ring
  have hsecond : vdError (s - 1) ⌊x⌋₊ L ≤ 6 * ((2 : ℝ) ^ (s - 1) - 1) * x / y := by
    unfold vdError
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfloorup hcoef) hLpos.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg hcoef hxpos.le) hy hL)
  have hthird : 1 / (2 * (L : ℝ) * gap) ≤ 1 / (2 * y * gap) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  exact add_le_add (add_le_add hfirst hsecond) hthird

/-- Paper: b:mb-upper. The three upper-test Weyl costs have their exact real exponents. -/
theorem upper_weyl_rpow_budget (s : ℕ) {N rho C K : ℝ} (hN : 0 < N)
    (hB : 2 ≤ N ^ (rho / 10)) {L : ℕ} (hL : N ^ K ≤ L) :
    (s - 1 : ℕ) / (⌊N ^ (rho / 10)⌋₊ : ℝ) + vdError (s - 1) ⌊N ^ (rho / 10)⌋₊ L +
      1 / (2 * L * N ^ (-2 * C)) ≤
        (2 * (s - 1 : ℕ)) * N ^ (-rho / 10) +
          (6 * ((2 : ℝ) ^ (s - 1) - 1)) * N ^ (rho / 10 - K) +
          (1 / 2 : ℝ) * N ^ (2 * C - K) := by
  have h := upper_weyl_budget_of_scales s hB (Real.rpow_pos_of_pos hN K) hL
    (Real.rpow_pos_of_pos hN (-2 * C))
  convert h using 1
  congr 1
  · congr 1
    · rw [show -rho / 10 = -(rho / 10) by ring, Real.rpow_neg hN.le]
      ring
    · rw [Real.rpow_sub hN]
      ring
  · have heq : N ^ (2 * C - K) = (N ^ K * N ^ (-2 * C))⁻¹ := by
      rw [← Real.rpow_add hN, ← Real.rpow_neg hN.le]
      congr 1
      ring
    rw [heq]
    ring

/-- Paper: b:mb-upper. Strict exponent margins yield a common Fourier error for every sufficiently
long interval. -/
theorem eventual_upper_weyl_error (s : ℕ) {rho nu C K : ℝ} (hrho : 0 < rho)
    (hfirst : 20 * nu * ((2 ^ (s - 1) : ℕ) : ℝ) < rho / 10)
    (hsecond : 20 * nu * ((2 ^ (s - 1) : ℕ) : ℝ) < K - rho / 10)
    (hthird : 20 * nu * ((2 ^ (s - 1) : ℕ) : ℝ) < K - 2 * C) :
    ∀ᶠ N : ℝ in atTop, ∀ L : ℕ, N ^ K ≤ L →
      (s - 1 : ℕ) / (⌊N ^ (rho / 10)⌋₊ : ℝ) + vdError (s - 1) ⌊N ^ (rho / 10)⌋₊ L +
        1 / (2 * L * N ^ (-2 * C)) ≤ (N ^ (-20 * nu)) ^ (2 ^ (s - 1)) := by
  have ha : -rho / 10 < -20 * nu * ((2 ^ (s - 1) : ℕ) : ℝ) := by linarith
  have hb : rho / 10 - K < -20 * nu * ((2 ^ (s - 1) : ℕ) : ℝ) := by linarith
  have hc : 2 * C - K < -20 * nu * ((2 ^ (s - 1) : ℕ) : ℝ) := by linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Parameters.eventually_constant_le_rpow (by positivity : 0 < rho / 10) 2,
    Parameters.eventually_const_mul_rpow_le (3 * (2 * (s - 1 : ℕ))) ha,
    Parameters.eventually_const_mul_rpow_le (3 * (6 * ((2 : ℝ) ^ (s - 1) - 1))) hb,
    Parameters.eventually_const_mul_rpow_le (3 * (1 / 2 : ℝ)) hc]
      with N hN hB hfirst' hsecond' hthird'
  intro L hL
  have h := upper_weyl_rpow_budget (C := C) s (zero_lt_one.trans_le hN) hB hL
  rw [Parameters.rpow_nat_power (zero_le_one.trans hN)]
  nlinarith only [h, hfirst', hsecond', hthird']

/-- Paper: b:mb-upper. The frequency and difference cutoffs keep every leading multiple inside the
central half interval. -/
theorem eventual_upper_multiplier_budget (s : ℕ) {rho nu : ℝ}
    (hmargin : 10 * nu + (s - 1 : ℕ) * rho / 10 - (s : ℝ) * rho / 2 < 0) :
    ∀ᶠ N : ℝ in atTop,
      (s.factorial : ℝ) * (⌊N ^ (10 * nu)⌋₊ : ℝ) * (⌊N ^ (rho / 10)⌋₊ : ℝ) ^ (s - 1) *
        N ^ (-((s : ℝ) * rho / 2)) ≤ 1 / 2 := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Parameters.eventually_const_mul_rpow_le (2 * (s.factorial : ℝ)) hmargin] with N hN hbound
  have hNpos := zero_lt_one.trans_le hN
  have hF : (⌊N ^ (10 * nu)⌋₊ : ℝ) ≤ N ^ (10 * nu) := Nat.floor_le (Real.rpow_nonneg hNpos.le _)
  have hB : (⌊N ^ (rho / 10)⌋₊ : ℝ) ≤ N ^ (rho / 10) := Nat.floor_le (Real.rpow_nonneg hNpos.le _)
  have hBpow := pow_le_pow_left₀ (Nat.cast_nonneg ⌊N ^ (rho / 10)⌋₊) hB (s - 1)
  have hprod := mul_le_mul hF hBpow (pow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hNpos.le _)
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg s.factorial))
    (Real.rpow_nonneg hNpos.le (-((s : ℝ) * rho / 2)))
  have heq : (N ^ (10 * nu) * (N ^ (rho / 10)) ^ (s - 1)) * N ^ (-((s : ℝ) * rho / 2)) =
      N ^ (10 * nu + (s - 1 : ℕ) * rho / 10 - (s : ℝ) * rho / 2) := by
    rw [Parameters.rpow_nat_power hNpos.le, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
    congr 1
    ring
  rw [Real.rpow_zero] at hbound
  have hrew : (s.factorial : ℝ) * (N ^ (10 * nu) * (N ^ (rho / 10)) ^ (s - 1)) *
      N ^ (-((s : ℝ) * rho / 2)) =
      (s.factorial : ℝ) * N ^ (10 * nu + (s - 1 : ℕ) * rho / 10 - (s : ℝ) * rho / 2) := by
    rw [mul_assoc, heq]
  rw [hrew] at h
  nlinarith only [h, hbound]

end GelfondSarnak.TestGeometry
