import GelfondSarnak.Spectral.FiniteFourierScalarObstruction
import GelfondSarnak.Spectral.ScalarPolynomialIdentity

/-!
# Original scalar strictness from the second moment

The true second-moment bound constructs the actual transfer orbit,
its common finite Fourier support, a positive polynomial fixed point,
and the original everywhere polynomial identity if strictness fails.
The original Newton-vertex coefficient bound excludes that identity.

The explicit inverse operator and summability of its power norms remain
the linear-algebra input in this file. All analytic steps, including the
multivariate logarithms and the zero polynomial, are proved.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators ENNReal

/-- Paper: e:scalar. For a nonzero original trigonometric
polynomial, the original second-moment and Newton-vertex bounds imply
the strict real logarithmic inequality. The only matrix-power input
is the explicit summability of the actual inverse operator norms. -/
theorem scalar_polynomial_log_strict_of_inverse_norm_summable {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℤ) (hdet : M.det ≠ 0)
    (L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (hInv : ∀ k, L (realFrequency (integerFrequencyPullback M k)) = realFrequency k)
    (hSum : Summable (fun n : ℕ => ‖L ^ n‖))
    (D : C((Fin d → FrequencyCircle), ℂ)) (h₀ : C((Fin d → FrequencyCircle), ℝ))
    (hD : (Function.support (torusFourierCoeff D)).Finite) (hDne : D ≠ 0)
    (h₀finite : (Function.support (torusFourierCoeff
      (Complex.ofRealCLM.compLeftContinuous ℝ (Fin d → FrequencyCircle) h₀))).Finite)
    (h₀nonneg : ∀ x, 0 ≤ h₀ x) (h₀ne : h₀ ≠ 0)
    (growth C B : ℝ) (hgrowth : 1 < growth)
    (hbound : ∀ n : ℕ, 1 ≤ n →
      (∫ x, scalarOrbitWeight (integerTorusHom M) D h₀ n x ∂letterTorusHaar d) ≤
        C * growth ^ n)
    (hvertex : ∀ k, realFrequency k ∈ (torusNewtonPolytope D).extremePoints ℝ →
      ‖torusFourierCoeff D k‖ ≤ B)
    (hgap : B ^ 2 < growth) :
    (∫ x, Real.log ‖D x‖ ∂letterTorusHaar d) < Real.log growth / 2 := by
  classical
  by_contra hnot
  have hnogap : Real.log growth ≤ 2 * ∫ x, Real.log ‖D x‖ ∂letterTorusHaar d := by
    have hh := le_of_not_gt hnot
    linarith
  have hDexp : D = torusPolynomial hD.toFinset (torusFourierCoeff D) :=
    finite_torusFourier_expansion D hD
  obtain ⟨Q, c, hQ⟩ := squared_torusPolynomial_expansion hD.toFinset (torusFourierCoeff D)
  rw [← hDexp] at hQ
  obtain ⟨H, hHne, hHfinite, hidentity⟩ := actual_scalar_polynomial_identity_of_no_gap
    M hdet L hInv hSum D h₀ hD hDne h₀finite.toFinset Q c hQ
    (fun k hk => h₀finite.mem_toFinset.mpr hk) h₀nonneg h₀ne
    growth hgrowth C hbound hnogap
  exact original_scalar_polynomial_identity_impossible M hdet D H hD hDne
    hHfinite hHne B growth hvertex hgap hidentity

/-- Paper: e:scalar. The zero polynomial has true extended
logarithmic mean minus infinity on every original probability torus. -/
theorem extendedLogMean_zero_torus (d : ℕ) :
    extendedLogMean (letterTorusHaar d) (fun _ : Fin d → FrequencyCircle => (0 : ℂ)) = ⊥ := by
  simp [extendedLogMean]

/-- Paper: e:scalar. The original scalar strictness conclusion,
including the possible value minus infinity, follows from the original
second-moment and actual Newton-vertex coefficient hypotheses. The
explicit inverse operator and its summable power norms are the sole
remaining linear-algebra formulation of expansion in this theorem. -/
theorem scalar_polynomial_extended_log_strict_of_inverse_norm_summable {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℤ) (hdet : M.det ≠ 0)
    (L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (hInv : ∀ k, L (realFrequency (integerFrequencyPullback M k)) = realFrequency k)
    (hSum : Summable (fun n : ℕ => ‖L ^ n‖))
    (D : C((Fin d → FrequencyCircle), ℂ)) (h₀ : C((Fin d → FrequencyCircle), ℝ))
    (hD : (Function.support (torusFourierCoeff D)).Finite)
    (h₀finite : (Function.support (torusFourierCoeff
      (Complex.ofRealCLM.compLeftContinuous ℝ (Fin d → FrequencyCircle) h₀))).Finite)
    (h₀nonneg : ∀ x, 0 ≤ h₀ x) (h₀ne : h₀ ≠ 0)
    (growth C B : ℝ) (hgrowth : 1 < growth)
    (hbound : ∀ n : ℕ, 1 ≤ n →
      (∫ x, scalarOrbitWeight (integerTorusHom M) D h₀ n x ∂letterTorusHaar d) ≤
        C * growth ^ n)
    (hvertex : ∀ k, realFrequency k ∈ (torusNewtonPolytope D).extremePoints ℝ →
      ‖torusFourierCoeff D k‖ ≤ B)
    (hgap : B ^ 2 < growth) :
    extendedLogMean (letterTorusHaar d) D < ((Real.log growth / 2 : ℝ) : EReal) := by
  by_cases hDne : D = 0
  · subst D
    rw [show (⇑(0 : C((Fin d → FrequencyCircle), ℂ))) =
      (fun _ : Fin d → FrequencyCircle => (0 : ℂ)) from rfl,
      extendedLogMean_zero_torus]
    exact EReal.bot_lt_coe _
  · obtain ⟨hlog, hnonzero⟩ := torus_log_data_of_finite_fourier_support D hD hDne
    rw [extendedLogMean_eq_integral_log _ _ hnonzero hlog]
    exact EReal.coe_lt_coe_iff.mpr
      (scalar_polynomial_log_strict_of_inverse_norm_summable M hdet L hInv hSum D h₀
        hD hDne h₀finite h₀nonneg h₀ne growth C B hgrowth hbound hvertex hgap)

end GelfondSarnak.Spectral
