import GelfondSarnak.Power.SingleParameters

/-! # Exact power budgets for the finite higher derivative estimate -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PowerTransfer

open Filter

/-- Paper: b:power-phase-single. The small-draw probability, boundary error, and first derivative
term retain their exact powers after rounding the draw scale. -/
theorem higher_derivative_rpow_error (n : ℕ) {X h eps ell g C amplitude : ℝ}
    (hX : 0 < X) (hscale : 2 ≤ X ^ h) (hC : 0 < C) {L : ℕ}
    (hL : X ^ ell ≤ L) (hamplitude : X ^ (-(1 / 5 : ℝ)) ≤ |amplitude|) :
    n * ((2 * X ^ (h - eps) + 1) / (⌊X ^ h⌋₊ : ℝ)) + vdError n ⌊X ^ h⌋₊ L +
      1 / ((L : ℝ) * ((X ^ (h - eps)) ^ n * (|amplitude| * C * X ^ g))) ≤
        (4 * n) * X ^ (-eps) + (2 * n) * X ^ (-h) +
          (6 * ((2 : ℝ) ^ n - 1)) * X ^ (h - ell) +
          C⁻¹ * X ^ (-(ell + (h - eps) * n - 1 / 5 + g)) := by
  have hfloor := Parameters.half_le_floor hscale
  have hfloorup : (⌊X ^ h⌋₊ : ℝ) ≤ X ^ h := Nat.floor_le (Real.rpow_nonneg hX.le _)
  have hLpos : (0 : ℝ) < L := (Real.rpow_pos_of_pos hX _).trans_le hL
  have hfirst : n * ((2 * X ^ (h - eps) + 1) / (⌊X ^ h⌋₊ : ℝ)) ≤
      (4 * n) * X ^ (-eps) + (2 * n) * X ^ (-h) := by
    calc
      _ ≤ n * ((2 * X ^ (h - eps) + 1) / (X ^ h / 2)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) hfloor)
          (Nat.cast_nonneg n)
      _ = _ := by
        rw [Real.rpow_sub hX, Real.rpow_neg hX.le, Real.rpow_neg hX.le]
        field_simp
        ring
  have hcoef : 0 ≤ 6 * ((2 : ℝ) ^ n - 1) := by
    have hp := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)
    positivity
  have hsecond : vdError n ⌊X ^ h⌋₊ L ≤ (6 * ((2 : ℝ) ^ n - 1)) * X ^ (h - ell) := by
    unfold vdError
    calc
      _ ≤ (6 * ((2 : ℝ) ^ n - 1)) * X ^ h / X ^ ell :=
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfloorup hcoef) hLpos.le).trans
          (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hX _) hL)
      _ = _ := by rw [Real.rpow_sub hX]; ring
  have hbase : X ^ ell * ((X ^ (h - eps)) ^ n * (X ^ (-(1 / 5 : ℝ)) * C * X ^ g)) ≤
      (L : ℝ) * ((X ^ (h - eps)) ^ n * (|amplitude| * C * X ^ g)) := by
    apply mul_le_mul hL
    · apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Real.rpow_nonneg hX.le _) n)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hamplitude hC.le)
        (Real.rpow_nonneg hX.le _)
    · positivity
    · exact Nat.cast_nonneg L
  have hexact : X ^ ell * ((X ^ (h - eps)) ^ n * (X ^ (-(1 / 5 : ℝ)) * C * X ^ g)) =
      C * X ^ (ell + (h - eps) * n - 1 / 5 + g) := by
    calc
      _ = C * (X ^ ell * (X ^ (h - eps)) ^ n * X ^ (-(1 / 5 : ℝ)) * X ^ g) := by ring
      _ = _ := by
        rw [Parameters.rpow_nat_power hX.le, ← Real.rpow_add hX, ← Real.rpow_add hX,
          ← Real.rpow_add hX]
        congr 2
  have hthird : 1 / ((L : ℝ) * ((X ^ (h - eps)) ^ n * (|amplitude| * C * X ^ g))) ≤
      C⁻¹ * X ^ (-(ell + (h - eps) * n - 1 / 5 + g)) := by
    calc
      _ ≤ 1 / (X ^ ell * ((X ^ (h - eps)) ^ n * (X ^ (-(1 / 5 : ℝ)) * C * X ^ g))) :=
        one_div_le_one_div_of_le (by positivity) hbase
      _ = _ := by rw [hexact, Real.rpow_neg hX.le]; ring
  linarith

/-- Paper: b:power-phase-single. Strict exponent margins yield one threshold uniform in the
amplitude and in every sufficiently long subinterval. -/
theorem eventual_higher_derivative_error (n : ℕ) {h eps ell g C delta : ℝ}
    (hh : 0 < h) (hC : 0 < C)
    (hfirst : delta * ((2 ^ n : ℕ) : ℝ) < eps)
    (hsecond : delta * ((2 ^ n : ℕ) : ℝ) < h)
    (hthird : delta * ((2 ^ n : ℕ) : ℝ) < ell - h)
    (hfourth : delta * ((2 ^ n : ℕ) : ℝ) < ell + (h - eps) * n - 1 / 5 + g) :
    ∀ᶠ X : ℝ in atTop, ∀ (L : ℕ) (amplitude : ℝ),
      X ^ ell ≤ L → X ^ (-(1 / 5 : ℝ)) ≤ |amplitude| →
      n * ((2 * X ^ (h - eps) + 1) / (⌊X ^ h⌋₊ : ℝ)) + vdError n ⌊X ^ h⌋₊ L +
        1 / ((L : ℝ) * ((X ^ (h - eps)) ^ n * (|amplitude| * C * X ^ g))) ≤
          (X ^ (-delta)) ^ (2 ^ n) := by
  have he1 : -eps < -delta * ((2 ^ n : ℕ) : ℝ) := by linarith
  have he2 : -h < -delta * ((2 ^ n : ℕ) : ℝ) := by linarith
  have he3 : h - ell < -delta * ((2 ^ n : ℕ) : ℝ) := by linarith
  have he4 : -(ell + (h - eps) * n - 1 / 5 + g) < -delta * ((2 ^ n : ℕ) : ℝ) := by linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ), Parameters.eventually_constant_le_rpow hh 2,
    Parameters.eventually_const_mul_rpow_le (4 * (4 * (n : ℝ))) he1,
    Parameters.eventually_const_mul_rpow_le (4 * (2 * (n : ℝ))) he2,
    Parameters.eventually_const_mul_rpow_le (4 * (6 * ((2 : ℝ) ^ n - 1))) he3,
    Parameters.eventually_const_mul_rpow_le (4 * C⁻¹) he4]
      with X hX hscale h1 h2 h3 h4
  intro L amplitude hL hamp
  have h := higher_derivative_rpow_error (eps := eps) (g := g) n
    (zero_lt_one.trans_le hX) hscale hC hL hamp
  rw [Parameters.rpow_nat_power (zero_le_one.trans hX) (-delta) (2 ^ n)]
  nlinarith only [h, h1, h2, h3, h4]

end GelfondSarnak.PowerTransfer
