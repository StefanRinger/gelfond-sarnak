import GelfondSarnak.GRH.LinearMinorApproximation

/-! # Exact parameter budgets for the linear minor arcs -/

set_option autoImplicit false

namespace GelfondSarnak.GRH

noncomputable section

/-- Paper: a:linear-minor. The error supplied to the common weight transfer. -/
def linearMinorError (X R : ℝ) : ℝ :=
  Real.log (2 * X) ^ 2 * R ^ (-1 / 32 : ℝ)

/-- Paper: a:linear-minor. The dyadic logarithm is at least one. -/
theorem linear_minor_log_one_le {X : ℝ} (hX : 3 ≤ X) :
    1 ≤ Real.log (2 * X) := by
  have htwo := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  have hfour : 1 ≤ Real.log (4 : ℝ) := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    norm_num at htwo
    linarith
  exact hfour.trans (Real.log_le_log (by norm_num) (by linarith))

/-- Paper: a:linear-minor. The Type-I error is smaller than the common
Type-I/II error used in the arithmetic-weight transfer. -/
theorem linear_minor_inverse_le_error {X R : ℝ} (hX : 3 ≤ X) (hR : 1 ≤ R) :
    R⁻¹ ≤ linearMinorError X R := by
  have hlog := linear_minor_log_one_le hX
  have hpower : R⁻¹ ≤ R ^ (-1 / 32 : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
  apply hpower.trans
  exact le_mul_of_one_le_left (Real.rpow_nonneg (by linarith) _) (by nlinarith)

/-- Paper: a:linear-minor. The splitting parameter and common error
satisfy every lower-bound condition of the weight-transfer theorem. -/
theorem linear_minor_parameter_bounds {X R : ℝ} (hX : 3 ≤ X) (hR : 1 ≤ R)
    (hRX : R ≤ X) :
    1 ≤ R ^ (1 / 16 : ℝ) ∧
    R ^ (1 / 16 : ℝ) ≤ X ^ (1 / 4 : ℝ) ∧
    (R ^ (1 / 16 : ℝ)) ^ 2 ≤ R ∧
    X ^ (-1 / 4 : ℝ) ≤ linearMinorError X R := by
  have hXone : 1 ≤ X := by linarith
  have hRpos : 0 < R := by linarith
  have hUone : 1 ≤ R ^ (1 / 16 : ℝ) := Real.one_le_rpow hR (by norm_num)
  have hUX : R ^ (1 / 16 : ℝ) ≤ X ^ (1 / 4 : ℝ) :=
    (Real.rpow_le_rpow hRpos.le hRX (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le hXone (by norm_num))
  have hUsquare : (R ^ (1 / 16 : ℝ)) ^ 2 ≤ R := by
    rw [← Real.rpow_mul_natCast hRpos.le]
    norm_num only [Nat.cast_ofNat]
    calc
      R ^ (1 / 8 : ℝ) ≤ R ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
      _ = R := Real.rpow_one _
  have herror : X ^ (-1 / 4 : ℝ) ≤ linearMinorError X R := by
    have hlog := linear_minor_log_one_le hX
    calc
      X ^ (-1 / 4 : ℝ) ≤ X ^ (-1 / 32 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hXone (by norm_num)
      _ ≤ R ^ (-1 / 32 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hRpos hRX (by norm_num)
      _ ≤ linearMinorError X R := by
        exact le_mul_of_one_le_left (Real.rpow_nonneg hRpos.le _) (by nlinarith)
  exact ⟨hUone, hUX, hUsquare, herror⟩

/-- Paper: a:linear-minor. The genuine rational Type-II correlation
budget fits the square of the common error with an absolute factor 13. -/
theorem linear_minor_correlation_budget {X R r M Y : ℝ}
    (hX : 3 ≤ X) (hR : 1 ≤ R) (hr : R ≤ r) (hrupper : r ≤ 2 * X / R)
    (hM : R ^ (1 / 16 : ℝ) / 2 ≤ M)
    (hY : R ^ (1 / 16 : ℝ) / 2 ≤ Y) (hproduct : X / 4 ≤ M * Y) :
    Real.log (2 * X) * (r⁻¹ + M⁻¹ + Y⁻¹ + r / (M * Y)) ≤
      13 * (linearMinorError X R) ^ 2 := by
  have hRpos : 0 < R := by linarith
  have hUpos : 0 < R ^ (1 / 16 : ℝ) := Real.rpow_pos_of_pos hRpos _
  have hMpos : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hYpos : 0 < Y := lt_of_lt_of_le (by positivity) hY
  have hrpos : 0 < r := hRpos.trans_le hr
  have hpow : R⁻¹ ≤ R ^ (-1 / 16 : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
  have hrinv : r⁻¹ ≤ R ^ (-1 / 16 : ℝ) := (inv_anti₀ hRpos hr).trans hpow
  have hMinv : M⁻¹ ≤ 2 * R ^ (-1 / 16 : ℝ) := by
    calc
      M⁻¹ ≤ (R ^ (1 / 16 : ℝ) / 2)⁻¹ := inv_anti₀ (by positivity) hM
      _ = 2 * R ^ (-1 / 16 : ℝ) := by
        rw [show (-1 / 16 : ℝ) = -(1 / 16 : ℝ) by ring, Real.rpow_neg hRpos.le]
        field_simp
  have hYinv : Y⁻¹ ≤ 2 * R ^ (-1 / 16 : ℝ) := by
    calc
      Y⁻¹ ≤ (R ^ (1 / 16 : ℝ) / 2)⁻¹ := inv_anti₀ (by positivity) hY
      _ = 2 * R ^ (-1 / 16 : ℝ) := by
        rw [show (-1 / 16 : ℝ) = -(1 / 16 : ℝ) by ring, Real.rpow_neg hRpos.le]
        field_simp
  have hratio : r / (M * Y) ≤ 8 * R ^ (-1 / 16 : ℝ) := by
    have hratio' : r / (M * Y) ≤ 8 * R⁻¹ := by
      apply (div_le_iff₀ (mul_pos hMpos hYpos)).mpr
      have hrr : r * R ≤ 2 * X := (le_div_iff₀ hRpos).mp hrupper
      apply (mul_le_mul_iff_right₀ hRpos).mp
      have hcancel : R * (8 * R⁻¹ * (M * Y)) = 8 * (M * Y) := by
        field_simp <;> ring
      rw [hcancel]
      nlinarith
    exact hratio'.trans (mul_le_mul_of_nonneg_left hpow (by norm_num))
  have hsum : r⁻¹ + M⁻¹ + Y⁻¹ + r / (M * Y) ≤
      13 * R ^ (-1 / 16 : ℝ) := by linarith
  have hlog := linear_minor_log_one_le hX
  have hlogsquare : Real.log (2 * X) ≤ Real.log (2 * X) ^ 4 := by
    nlinarith [sq_nonneg (Real.log (2 * X)),
      sq_nonneg (Real.log (2 * X) ^ 2 - 1)]
  have herrorsquare : (linearMinorError X R) ^ 2 =
      Real.log (2 * X) ^ 4 * R ^ (-1 / 16 : ℝ) := by
    rw [linearMinorError, mul_pow, ← Real.rpow_mul_natCast hRpos.le]
    norm_num only [Nat.cast_ofNat]
    ring
  rw [herrorsquare]
  calc
    _ ≤ Real.log (2 * X) * (13 * R ^ (-1 / 16 : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum (by linarith)
    _ ≤ Real.log (2 * X) ^ 4 * (13 * R ^ (-1 / 16 : ℝ)) :=
      mul_le_mul_of_nonneg_right hlogsquare (by positivity)
    _ = _ := by ring

/-- Paper: a:linear-minor. A denominator below the dyadic scale has
the required logarithmic bound with a fixed absolute constant. -/
theorem linear_minor_denominator_log {X r : ℝ} (hX : 3 ≤ X)
    (hr : 0 < r) (hrX : r ≤ X) :
    1 + Real.log r ≤ 3 * Real.log (2 * X) := by
  have hlog := linear_minor_log_one_le hX
  have hmono := Real.log_le_log hr (show r ≤ 2 * X by linarith)
  linarith

/-- Paper: a:linear-minor. The rational packing constant 48 fits the
actual Type-II correlation budget with transfer constant 2048. -/
theorem linear_minor_rational_correlation_budget {X R r M Y : ℝ}
    (hX : 3 ≤ X) (hR : 2 ≤ R) (hr : R ≤ r) (hrupper : r ≤ 2 * X / R)
    (hM : R ^ (1 / 16 : ℝ) / 2 ≤ M)
    (hY : R ^ (1 / 16 : ℝ) / 2 ≤ Y) (hproduct : X / 4 ≤ M * Y) :
    48 * (1 + Real.log r) * M ^ 2 * Y *
        (r⁻¹ + M⁻¹ + Y⁻¹ + r / (M * Y)) ≤
      2048 * M ^ 2 * Y * (linearMinorError X R) ^ 2 := by
  have hRpos : 0 < R := by linarith
  have hrpos : 0 < r := hRpos.trans_le hr
  have hUpos : 0 < R ^ (1 / 16 : ℝ) := Real.rpow_pos_of_pos hRpos _
  have hMpos : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hYpos : 0 < Y := lt_of_lt_of_le (by positivity) hY
  have hrX : r ≤ X := hrupper.trans ((div_le_iff₀ hRpos).mpr (by nlinarith))
  have hlog := linear_minor_denominator_log hX hrpos hrX
  have hbudget := linear_minor_correlation_budget hX (by linarith) hr hrupper hM hY hproduct
  have hsum : 0 ≤ r⁻¹ + M⁻¹ + Y⁻¹ + r / (M * Y) := by positivity
  calc
    _ = 48 * M ^ 2 * Y * ((1 + Real.log r) *
        (r⁻¹ + M⁻¹ + Y⁻¹ + r / (M * Y))) := by ring
    _ ≤ 48 * M ^ 2 * Y * ((3 * Real.log (2 * X)) *
        (r⁻¹ + M⁻¹ + Y⁻¹ + r / (M * Y))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlog hsum) (by positivity)
    _ = 144 * M ^ 2 * Y * (Real.log (2 * X) *
        (r⁻¹ + M⁻¹ + Y⁻¹ + r / (M * Y))) := by ring
    _ ≤ 144 * M ^ 2 * Y * (13 * (linearMinorError X R) ^ 2) :=
      mul_le_mul_of_nonneg_left hbudget (by positivity)
    _ ≤ _ := by
      have hnonnegative : 0 ≤ M ^ 2 * Y * (linearMinorError X R) ^ 2 := by positivity
      nlinarith [hnonnegative]

end

end GelfondSarnak.GRH
