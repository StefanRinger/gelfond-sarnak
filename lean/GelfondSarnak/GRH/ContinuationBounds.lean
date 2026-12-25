import GelfondSarnak.GRH.DirichletContinuations
import GelfondSarnak.GRH.PerronGrowth

/-!
# Growth of the actual continued arithmetic series

The regularized logarithm bounds are transferred to the genuine Mobius
continuation and the pole-free Mangoldt remainder. All constants are
absolute and all character moduli remain after the constants.
-/

set_option autoImplicit false

open Complex
open scoped Classical

namespace GelfondSarnak.GRH

noncomputable section

/-- Paper: a:grh-progression. The fixed alternative normalization
constant is nonnegative. -/
theorem perronLogCenterConstant_nonneg : 0 ≤ perronLogCenterConstant := by
  unfold perronLogCenterConstant
  apply add_nonneg _ Real.pi_pos.le
  apply Real.log_nonneg
  have h := one_le_perronSeriesConstant
  linarith

/-- Paper: a:grh-progression. The remaining logarithmic factor is
bounded by the same sublinear growth power. -/
theorem sublinearLogBound_le_power {modulus : ℕ} [NeZero modulus] (height : ℝ) :
    sublinearLogBound modulus height ≤
      (1 + (9 / 5 : ℝ) * perronLogCenterConstant) *
        (20 * (modulus : ℝ) * (2 + |height|)) ^ (4 / 5 : ℝ) := by
  have hmodulus : (1 : ℝ) ≤ modulus := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne modulus)
  have hsize : 1 ≤ 20 * (modulus : ℝ) * (2 + |height|) := by
    nlinarith [mul_nonneg (by positivity : 0 ≤ (modulus : ℝ)) (abs_nonneg height)]
  have hlog := Real.log_le_rpow_div (zero_le_one.trans hsize) (by norm_num : (0 : ℝ) < 4 / 5)
  have hpower : 1 ≤ (20 * (modulus : ℝ) * (2 + |height|)) ^ (4 / 5 : ℝ) :=
    Real.one_le_rpow hsize (by norm_num)
  have hcenter := mul_le_mul_of_nonneg_left hpower
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 5) perronLogCenterConstant_nonneg)
  unfold sublinearLogBound
  nlinarith

/-- Paper: a:grh-progression. The Mobius continuation is the reciprocal
regularized function times the explicit pole-removing factor. -/
theorem moebiusContinuation_eq_regularized
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet)
    {modulus : ℕ} [NeZero modulus] (character : DirichletCharacter ℂ modulus)
    {s : ℂ} (hs : 1 / 2 < s.re) :
    moebiusContinuation character s = (regularizedL character s)⁻¹ *
      (if character = 1 then (s - 1) / s else 1) := by
  have hsne : s ≠ 0 := by intro h; norm_num [h] at hs
  have hentire := entireL_ne_zero hGRH character hs
  by_cases hcharacter : character = 1
  · have heq : regularizedL character s = entireL character s / s := by
      simp [regularizedL, entireL, hcharacter]
    simp only [moebiusContinuation, heq, if_pos hcharacter]
    field_simp [hsne, hentire] <;> ring
  · have heq : regularizedL character s = entireL character s := by
      simp [regularizedL, entireL, hcharacter]
    simp [moebiusContinuation, heq, hcharacter]

/-- Paper: a:grh-progression. The pole-free Mangoldt remainder differs
from the logarithmic derivative of the regularized function only by `1/s`. -/
theorem mangoldtRemainder_eq_regularized
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet)
    {modulus : ℕ} [NeZero modulus] (character : DirichletCharacter ℂ modulus)
    {s : ℂ} (hs : 1 / 2 < s.re) :
    mangoldtRemainder character s =
      -deriv (regularizedL character) s / regularizedL character s -
        (if character = 1 then 1 / s else 0) := by
  have hsne : s ≠ 0 := by intro h; norm_num [h] at hs
  have hentire := entireL_ne_zero hGRH character hs
  by_cases hcharacter : character = 1
  · have heq : regularizedL character = fun z => entireL character z / z := by
      funext z
      simp [regularizedL, entireL, hcharacter]
    rw [heq, if_pos hcharacter, mangoldtRemainder]
    change -deriv (entireL character) s / entireL character s =
      -deriv (entireL character / id) s / (entireL character s / s) - 1 / s
    rw [deriv_div (differentiable_entireL character s) differentiableAt_id hsne, deriv_id]
    dsimp only [id]
    field_simp [hsne, hentire] <;> ring
  · have heq : regularizedL character = entireL character := by
      funext z
      simp [regularizedL, entireL, hcharacter]
    rw [heq, if_neg hcharacter, mangoldtRemainder, sub_zero]

/-- The absolute constant for the continued Mobius series. -/
def moebiusGrowthConstant : ℝ :=
  3 * Real.exp ((9 / 5 : ℝ) * perronLogCenterConstant)

/-- The absolute constant for the pole-free continued Mangoldt series. -/
def mangoldtGrowthConstant : ℝ :=
  2048 * (1 + (9 / 5 : ℝ) * perronLogCenterConstant) + 2

/-- Paper: a:grh-progression. The actual Mobius continuation has
uniform sublinear vertical growth on the alternative Perron strip. -/
theorem norm_moebiusContinuation_sublinear_le
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet)
    {modulus : ℕ} [NeZero modulus] (character : DirichletCharacter ℂ modulus)
    {s : ℂ} (hlower : (63 / 64 : ℝ) ≤ s.re) (hupper : s.re ≤ 2) :
    ‖moebiusContinuation character s‖ ≤ moebiusGrowthConstant *
      (20 * (modulus : ℝ) * (2 + |s.im|)) ^ (4 / 5 : ℝ) := by
  have hs : (1 / 2 : ℝ) < s.re := by linarith
  have hsnorm : (1 / 2 : ℝ) < ‖s‖ := hs.trans_le (Complex.re_le_norm s)
  have hfactor : ‖(if character = 1 then (s - 1) / s else (1 : ℂ))‖ ≤ 3 := by
    split_ifs
    · rw [norm_div]
      apply (div_le_iff₀ (by linarith : 0 < ‖s‖)).mpr
      have h := norm_sub_le s 1
      norm_num at h
      linarith
    · norm_num
  rw [moebiusContinuation_eq_regularized hGRH character hs, norm_mul]
  calc
    _ ≤ (Real.exp ((9 / 5 : ℝ) * perronLogCenterConstant) *
        (20 * (modulus : ℝ) * (2 + |s.im|)) ^ (4 / 5 : ℝ)) * 3 :=
      mul_le_mul (norm_inv_regularizedL_sublinear_le hGRH character hlower hupper)
        hfactor (norm_nonneg _) (by positivity)
    _ = _ := by unfold moebiusGrowthConstant; ring

/-- Paper: a:grh-progression. After the principal pole has actually
been removed, the Mangoldt continuation has the same uniform vertical exponent. -/
theorem norm_mangoldtRemainder_sublinear_le
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet)
    {modulus : ℕ} [NeZero modulus] (character : DirichletCharacter ℂ modulus)
    {s : ℂ} (hlower : (63 / 64 : ℝ) ≤ s.re) (hupper : s.re ≤ 2) :
    ‖mangoldtRemainder character s‖ ≤ mangoldtGrowthConstant *
      (20 * (modulus : ℝ) * (2 + |s.im|)) ^ (4 / 5 : ℝ) := by
  have hs : (1 / 2 : ℝ) < s.re := by linarith
  have hsnorm : (1 / 2 : ℝ) < ‖s‖ := hs.trans_le (Complex.re_le_norm s)
  have hsmall : ‖(if character = 1 then 1 / s else (0 : ℂ))‖ ≤ 2 := by
    split_ifs
    · rw [norm_div, norm_one]
      apply (div_le_iff₀ (by linarith : 0 < ‖s‖)).mpr
      linarith
    · norm_num
  have hmodulus : (1 : ℝ) ≤ modulus := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne modulus)
  have hsize : 1 ≤ 20 * (modulus : ℝ) * (2 + |s.im|) := by
    nlinarith [mul_nonneg (by positivity : 0 ≤ (modulus : ℝ)) (abs_nonneg s.im)]
  have hpower : 1 ≤ (20 * (modulus : ℝ) * (2 + |s.im|)) ^ (4 / 5 : ℝ) :=
    Real.one_le_rpow hsize (by norm_num)
  have hlog := norm_logDeriv_regularizedL_sublinear_le hGRH character hlower hupper
  have hbound := sublinearLogBound_le_power (modulus := modulus) s.im
  rw [mangoldtRemainder_eq_regularized hGRH character hs]
  calc
    _ ≤ ‖-deriv (regularizedL character) s / regularizedL character s‖ +
        ‖(if character = 1 then 1 / s else (0 : ℂ))‖ := norm_sub_le _ _
    _ ≤ 2048 * sublinearLogBound modulus s.im + 2 := by
      rw [neg_div, norm_neg]
      exact add_le_add hlog hsmall
    _ ≤ _ := by unfold mangoldtGrowthConstant; nlinarith

/-- The absolute constant for the continued Liouville series. -/
def liouvilleGrowthConstant : ℝ := perronSeriesConstant * moebiusGrowthConstant

/-- Paper: a:grh-progression. The Liouville continuation has the same
sublinear height exponent; its doubled-argument numerator is absolutely bounded. -/
theorem norm_liouvilleContinuation_sublinear_le
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet)
    {modulus : ℕ} [NeZero modulus] (character : DirichletCharacter ℂ modulus)
    {s : ℂ} (hlower : (63 / 64 : ℝ) ≤ s.re) (hupper : s.re ≤ 2) :
    ‖liouvilleContinuation character s‖ ≤ liouvilleGrowthConstant *
      (20 * (modulus : ℝ) * (2 + |s.im|)) ^ (4 / 5 : ℝ) := by
  have hdouble : (9 / 8 : ℝ) ≤ (2 * s).re := by
    norm_num [Complex.mul_re]
    linarith
  have hconstant : 0 ≤ perronSeriesConstant := zero_le_one.trans one_le_perronSeriesConstant
  rw [liouvilleContinuation, norm_mul]
  calc
    _ ≤ perronSeriesConstant * (moebiusGrowthConstant *
        (20 * (modulus : ℝ) * (2 + |s.im|)) ^ (4 / 5 : ℝ)) :=
      mul_le_mul (norm_LFunction_re_nine_eighths_le (character ^ 2) hdouble)
        (norm_moebiusContinuation_sublinear_le hGRH character hlower hupper)
        (norm_nonneg _) hconstant
    _ = _ := by unfold liouvilleGrowthConstant; ring

end

end GelfondSarnak.GRH
