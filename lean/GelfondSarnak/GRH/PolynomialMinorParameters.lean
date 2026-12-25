import GelfondSarnak.GRH.PolynomialWindowChoice
import GelfondSarnak.GRH.Exponents

/-!
# Shared higher minor-arc parameters

The exact splitting exponent and logarithmic error are shared by Type I,
the genuine norm Type II, and the unchanged arithmetic-weight transfer.
-/

set_option autoImplicit false

namespace GelfondSarnak.GRH

noncomputable section

/-- Paper: a:classical-prime-minor-leading. The common Type-I/II
error keeps the printed logarithmic power and twice the final saving. -/
def higherMinorError (degree : ℕ) (scale cutoff : ℝ) : ℝ :=
  Real.log (2 * scale) ^ (4 * degree ^ 2) * cutoff ^ (-2 * polynomialMinorExponent degree)

/-- Paper: a:classical-dirichlet-range. The higher exclusion
condition is the Dirichlet approximation condition at the degree power of the
original scale. -/
theorem higher_minor_exists_approximation (degree : ℕ) {scale cutoff alpha : ℝ}
    (hscale : 0 < scale) (hcutoff : 1 ≤ cutoff)
    (minor : ∀ (numerator : ℤ) (modulus : ℕ), 1 ≤ modulus → (modulus : ℝ) ≤ cutoff →
      cutoff < |alpha - (numerator : ℝ) / (modulus : ℝ)| * scale ^ degree) :
    ∃ approximation : ℚ,
      cutoff < (approximation.den : ℝ) ∧
      (approximation.den : ℝ) ≤ 2 * scale ^ degree / cutoff ∧
      |alpha - (approximation : ℝ)| ≤ 1 / (approximation.den : ℝ) ^ 2 :=
  linear_minor_exists_approximation (pow_pos hscale degree) hcutoff minor

/-- Paper: a:classical-dirichlet-range. Rounding the original
leading coefficient gives the full higher cutoff range. -/
theorem higher_minor_cutoff_lt_scale (degree : ℕ) {scale cutoff alpha : ℝ}
    (hscale : 0 ≤ scale) (hcutoff : 1 ≤ cutoff)
    (minor : ∀ (numerator : ℤ) (modulus : ℕ), 1 ≤ modulus → (modulus : ℝ) ≤ cutoff →
      cutoff < |alpha - (numerator : ℝ) / (modulus : ℝ)| * scale ^ degree) :
    cutoff < scale ^ degree := by
  have h := linear_minor_scale_lt_half (pow_nonneg hscale degree) hcutoff minor
  nlinarith [pow_nonneg hscale degree]

/-- Paper: a:classical-prime-minor-leading. The exact relation
between the splitting exponent and twice the final saving. -/
theorem higher_minor_twice_exponent (degree : ℕ) :
    2 * polynomialMinorExponent degree = higherTypeIBeta degree / (4 : ℝ) ^ degree := by
  unfold polynomialMinorExponent higherTypeIBeta
  ring

/-- Paper: a:classical-prime-minor-leading. Twice the final saving
fits within the splitting exponent, in every positive degree. -/
theorem higher_minor_twice_exponent_le_beta (degree : ℕ) :
    2 * polynomialMinorExponent degree ≤ higherTypeIBeta degree := by
  rw [higher_minor_twice_exponent]
  exact div_le_self (by unfold higherTypeIBeta; positivity) (one_le_pow₀ (by norm_num))

/-- Paper: a:classical-prime-minor-leading. The common error is
nonnegative throughout the actual minor-arc parameter range. -/
theorem higherMinorError_nonneg (degree : ℕ) {scale cutoff : ℝ}
    (hscale : 3 ≤ scale) (hcutoff : 1 ≤ cutoff) : 0 ≤ higherMinorError degree scale cutoff := by
  have hlog := linear_minor_log_one_le hscale
  unfold higherMinorError
  positivity

/-- Paper: a:classical-prime-minor-leading. All numerical
conditions of the unchanged arithmetic-weight transfer hold for the
original higher splitting exponent and common Type-I/II error. -/
theorem higher_minor_parameter_bounds (degree : ℕ) (hdegree : 1 ≤ degree)
    {scale cutoff : ℝ} (hscale : 3 ≤ scale) (hcutoff : 1 ≤ cutoff)
    (hcutoffScale : cutoff ≤ scale ^ degree) :
    1 ≤ cutoff ^ higherTypeIBeta degree ∧
      cutoff ^ higherTypeIBeta degree ≤ scale ^ (1 / 4 : ℝ) ∧
      scale ^ (-1 / 4 : ℝ) ≤ higherMinorError degree scale cutoff := by
  have hs : 0 < scale := by linarith
  have hr : 0 < cutoff := by linarith
  have hd : (0 : ℝ) < degree := by exact_mod_cast (show 0 < degree by omega)
  have hbeta : 0 ≤ higherTypeIBeta degree := by unfold higherTypeIBeta; positivity
  have hgamma : 0 ≤ polynomialMinorExponent degree := by unfold polynomialMinorExponent; positivity
  have hbetaScale : (degree : ℝ) * higherTypeIBeta degree ≤ 1 / 4 := by
    have h := higherTypeIBeta_scale_budget degree hdegree
    nlinarith
  have hgammaScale : 2 * (degree : ℝ) * polynomialMinorExponent degree ≤ 1 / 4 := by
    have h := mul_le_mul_of_nonneg_left (higher_minor_twice_exponent_le_beta degree) hd.le
    nlinarith
  have hupper : cutoff ^ higherTypeIBeta degree ≤ scale ^ (1 / 4 : ℝ) := by
    calc
      _ ≤ (scale ^ degree) ^ higherTypeIBeta degree :=
        Real.rpow_le_rpow hr.le hcutoffScale hbeta
      _ = scale ^ ((degree : ℝ) * higherTypeIBeta degree) :=
        (Real.rpow_natCast_mul hs.le degree (higherTypeIBeta degree)).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) hbetaScale
  have herror : scale ^ (-1 / 4 : ℝ) ≤ higherMinorError degree scale cutoff := by
    have hlog := linear_minor_log_one_le hscale
    calc
      _ ≤ scale ^ ((degree : ℝ) * (-2 * polynomialMinorExponent degree)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
      _ = (scale ^ degree) ^ (-2 * polynomialMinorExponent degree) :=
        Real.rpow_natCast_mul hs.le degree (-2 * polynomialMinorExponent degree)
      _ ≤ cutoff ^ (-2 * polynomialMinorExponent degree) :=
        Real.rpow_le_rpow_of_nonpos hr hcutoffScale (by nlinarith)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hlog)
  exact ⟨Real.one_le_rpow hcutoff hbeta, hupper, herror⟩

end

end GelfondSarnak.GRH
