import GelfondSarnak.Spectral.MahlerBridge

/-!
# A uniform logarithmic integral bound for circle polynomials

A fixed degree bound, one coefficient bounded away from zero, and a
uniform pointwise norm bound give an explicit uniform L1 bound for the
real logarithm. This will be applied to the actual affine restrictions
of one multivariate trigonometric polynomial.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory Polynomial

/-- Paper: e:scalar. One original nonzero coefficient and a fixed
degree bound give an explicit positive lower bound for Mahler measure. -/
theorem polynomial_mahler_lower_of_coefficient (p : ℂ[X]) (N n : ℕ)
    (hdegree : p.natDegree ≤ N) (a : ℝ) (hcoeff : a ≤ ‖p.coeff n‖) :
    a / (2 : ℝ) ^ N ≤ p.mahlerMeasure := by
  apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ N)).mpr
  have hchoose : (p.natDegree.choose n : ℝ) ≤ (2 : ℝ) ^ N := by
    exact_mod_cast (Nat.choose_le_two_pow p.natDegree n).trans
      (Nat.pow_le_pow_right (by omega : 1 ≤ 2) hdegree)
  calc
    a ≤ ‖p.coeff n‖ := hcoeff
    _ ≤ (p.natDegree.choose n : ℝ) * p.mahlerMeasure :=
      p.norm_coeff_le_choose_mul_mahlerMeasure n
    _ ≤ (2 : ℝ) ^ N * p.mahlerMeasure :=
      mul_le_mul_of_nonneg_right hchoose p.mahlerMeasure_nonneg
    _ = p.mahlerMeasure * (2 : ℝ) ^ N := mul_comm _ _

/-- Paper: e:scalar. The actual normalized circle logarithmic
integral is uniformly bounded below by a nonvanishing coefficient. -/
theorem polynomial_circle_log_lower_of_coefficient (p : ℂ[X]) (N n : ℕ)
    (hdegree : p.natDegree ≤ N) (a : ℝ) (ha : 0 < a)
    (hcoeff : a ≤ ‖p.coeff n‖) :
    Real.log (a / (2 : ℝ) ^ N) ≤
      ∫ t : FrequencyCircle, Real.log ‖p.eval (fourier 1 t)‖ ∂circleHaar := by
  rw [polynomial_circle_integral_eq_logMahlerMeasure,
    Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]
  exact Real.log_le_log (div_pos ha (by positivity))
    (polynomial_mahler_lower_of_coefficient p N n hdegree a hcoeff)

/-- Paper: e:scalar. Fixed degree, one fixed nonzero coefficient
norm, and a pointwise polynomial norm bound imply a uniform L1 bound
for the original real logarithm on the probability frequency circle. -/
theorem polynomial_circle_log_norm_l1_bound (p : ℂ[X]) (N n : ℕ)
    (hdegree : p.natDegree ≤ N) (a B : ℝ) (ha : 0 < a) (hB : 0 ≤ B)
    (hcoeff : a ≤ ‖p.coeff n‖)
    (hbound : ∀ t : FrequencyCircle, ‖p.eval (fourier 1 t)‖ ≤ B) :
    (∫ t : FrequencyCircle, |Real.log ‖p.eval (fourier 1 t)‖| ∂circleHaar) ≤
      2 * B - Real.log (a / (2 : ℝ) ^ N) := by
  have hi := integrable_log_norm_polynomial_circle p
  have hb (t : FrequencyCircle) :
      |Real.log ‖p.eval (fourier 1 t)‖| ≤ 2 * B - Real.log ‖p.eval (fourier 1 t)‖ := by
    have hl : Real.log ‖p.eval (fourier 1 t)‖ ≤ B :=
      (Real.log_le_self (norm_nonneg _)).trans (hbound t)
    rcases le_total 0 (Real.log ‖p.eval (fourier 1 t)‖) with ht | ht
    · rw [abs_of_nonneg ht]
      linarith
    · rw [abs_of_nonpos ht]
      linarith
  have hint := integral_mono hi.abs ((integrable_const (2 * B)).sub hi) hb
  have hlo := polynomial_circle_log_lower_of_coefficient p N n hdegree a ha hcoeff
  simp only [Pi.sub_apply] at hint
  rw [integral_sub (integrable_const (2 * B)) hi, integral_const] at hint
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hint
  exact hint.trans (sub_le_sub_left hlo (2 * B))

end GelfondSarnak.Spectral
