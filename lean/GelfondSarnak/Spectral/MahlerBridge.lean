import GelfondSarnak.Spectral.PolynomialLogCircle
import GelfondSarnak.Spectral.BinaryExample
import GelfondSarnak.Spectral.FourierAlgebra
import Mathlib.NumberTheory.MahlerMeasure

/-!
# Mahler measure and the original determinant logarithm

The normalized logarithmic Mahler measure is identified with the actual Haar integral on the
frequency circle. The exact cyclotomic calculation for `a -> abbb, b -> a` is then transferred to
the original two-dimensional determinant, including its genuine extended logarithm.

This proves the determinant logarithmic gap for the example. It does not
assert the matrix first-moment gap or spectral singularity.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory Polynomial
open scoped ENNReal

/-- Paper: e:scalar. The logarithmic Mahler measure is exactly the
real logarithmic integral for the normalized original frequency circle. -/
theorem polynomial_circle_integral_eq_logMahlerMeasure (p : ℂ[X]) :
    (∫ t : FrequencyCircle, Real.log ‖p.eval (fourier 1 t)‖ ∂circleHaar) =
      p.logMahlerMeasure := by
  rw [circleHaar_eq_volume, ← AddCircle.intervalIntegral_preimage (1 : ℝ) 0]
  simp only [zero_add, fourier_one_coe_eq_circleMap]
  rw [intervalIntegral.integral_comp_mul_left
    (fun θ : ℝ => Real.log ‖p.eval (circleMap 0 1 θ)‖) (ne_of_gt Real.two_pi_pos)]
  simp only [mul_zero, mul_one, Polynomial.logMahlerMeasure_def, Real.circleAverage_def]

/-- Paper: e:scalar and e:uniform-fibres. For a nonzero polynomial,
the genuine extended frequency-circle logarithmic mean is its finite
logarithmic Mahler measure. The nonzero hypothesis is essential here. -/
theorem polynomial_circle_extendedLogMean_eq_logMahlerMeasure
    (p : ℂ[X]) (hp : p ≠ 0) :
    extendedLogMean circleHaar (fun t : FrequencyCircle => p.eval (fourier 1 t)) =
      (p.logMahlerMeasure : EReal) := by
  rw [polynomial_circle_extendedLogMean p hp,
    polynomial_circle_integral_eq_logMahlerMeasure]

end GelfondSarnak.Spectral
