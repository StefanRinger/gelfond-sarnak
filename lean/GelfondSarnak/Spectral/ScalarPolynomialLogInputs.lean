import GelfondSarnak.Spectral.MultivariatePolynomialLog
import GelfondSarnak.Spectral.ScalarPolynomialFixedPoint

/-!
# Discharging the original polynomial logarithmic inputs

Finite original Fourier support gives the actual everywhere polynomial
expansion. The full multivariate logarithm theorem then supplies all log
integrability and almost-everywhere positivity needed for the positive
transfer fixed point and the strict Jensen equality argument.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators

/-- Paper: e:scalar. Every specified finite torus polynomial has
finite actual Haar Fourier support. -/
theorem torus_polynomial_fourierSupport_finite {d : ℕ}
    (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    (Function.support (torusFourierCoeff
      (∑ k ∈ S, c k • torusPhase k : C((Fin d → FrequencyCircle), ℂ)))).Finite := by
  classical
  apply S.finite_toSet.subset
  intro k hk
  by_contra h
  exact hk ((torusFourierCoeff_polynomial S c k).trans (if_neg h))

/-- Paper: e:scalar. Finite actual Fourier support and nonvanishing
as a function imply both original logarithmic inputs, with no additional
analytic assumption. -/
theorem torus_log_data_of_finite_fourier_support {d : ℕ}
    (f : C((Fin d → FrequencyCircle), ℂ))
    (hfinite : (Function.support (torusFourierCoeff f)).Finite) (hne : f ≠ 0) :
    Integrable (fun x => Real.log ‖f x‖) (letterTorusHaar d) ∧
      ∀ᵐ x ∂letterTorusHaar d, f x ≠ 0 := by
  have heq := finite_torusFourier_expansion f hfinite
  have hn : (∑ k ∈ hfinite.toFinset, torusFourierCoeff f k • torusPhase k :
      C((Fin d → FrequencyCircle), ℂ)) ≠ 0 := by rwa [← heq]
  have hd := multivariate_torus_polynomial_log_data hfinite.toFinset
    (torusFourierCoeff f) hn
  rwa [← heq] at hd

/-- Paper: e:scalar. For an original nonnegative real polynomial,
the logarithm of its value is integrable and its value is positive
almost everywhere. Nonzero means nonzero as the actual function. -/
theorem nonnegative_torus_polynomial_log_data {d : ℕ}
    (h : C((Fin d → FrequencyCircle), ℝ))
    (hfinite : (Function.support (torusFourierCoeff
      (Complex.ofRealCLM.compLeftContinuous ℝ (Fin d → FrequencyCircle) h))).Finite)
    (hnonneg : ∀ x, 0 ≤ h x) (hne : h ≠ 0) :
    Integrable (fun x => Real.log (h x)) (letterTorusHaar d) ∧
      ∀ᵐ x ∂letterTorusHaar d, 0 < h x := by
  let E := Complex.ofRealCLM.compLeftContinuous ℝ (Fin d → FrequencyCircle)
  have hE : E h ≠ 0 := by
    intro hz
    apply hne
    ext x
    have hx := congrArg (fun f : C((Fin d → FrequencyCircle), ℂ) => (f x).re) hz
    simpa [E] using hx
  obtain ⟨hlog, hae⟩ := torus_log_data_of_finite_fourier_support (E h) hfinite hE
  have hnorm (x : Fin d → FrequencyCircle) : ‖E h x‖ = h x := by
    change ‖(h x : ℂ)‖ = h x
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hnonneg x)]
  refine ⟨by simpa only [hnorm] using hlog, ?_⟩
  filter_upwards [hae] with x hx
  apply lt_of_le_of_ne (hnonneg x)
  intro he
  apply hx
  change (h x : ℂ) = 0
  rw [← he, Complex.ofReal_zero]

/-- Paper: e:scalar. The actual positive finite-phase fixed-point
output has finite original Fourier support, not merely a prescribed
abstract finite-dimensional container. -/
theorem torus_synthesis_fourierSupport_finite {d : ℕ}
    (S : Finset (Fin d → ℤ)) (a : S → ℂ) :
    (Function.support (torusFourierCoeff
      (finitePhaseSynthesis (fun k : S => torusPhase (k : Fin d → ℤ)) a))).Finite := by
  classical
  let c : (Fin d → ℤ) → ℂ := fun k => if hk : k ∈ S then a ⟨k, hk⟩ else 0
  have heq : finitePhaseSynthesis (fun k : S => torusPhase (k : Fin d → ℤ)) a =
      ∑ k ∈ S, c k • torusPhase k := by
    change (∑ k : S, a k • torusPhase (k : Fin d → ℤ)) = _
    rw [← Finset.sum_coe_sort S (fun k => c k • torusPhase k)]
    apply Finset.sum_congr rfl
    intro k _
    simp only [c, dif_pos k.property]
  rw [heq]
  exact torus_polynomial_fourierSupport_finite S c

end GelfondSarnak.Spectral
