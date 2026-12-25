import GelfondSarnak.Spectral.BinaryDeterminantInput
import GelfondSarnak.Spectral.ExpandingScalarStrictness

/-!
# The full-torus determinant gap for the expanding binary branch

Every ingredient of scalar strictness is derived for the original
binary determinant: its actual finite Fourier support, the literal
nonnegative nonzero weight, the original weighted Perron second moment,
and the bound one on its actual exposed coefficients. Expansion itself
supplies the real inverse operator and summable inverse powers.

This is the determinant logarithmic gap. The simultaneous scalar-product
deviations and matrix first-moment passage remain separate statements.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators

/-- Paper: e:binary-full-gap. For every binary substitution with
expanding original incidence matrix and positive Perron data, the true
extended logarithmic mean of its original determinant is strictly below
half the Perron logarithm. No irreducibility, scalar estimate, second
moment, transfer construction, inverse-power bound, or vertex bound is
assumed. The zero determinant is included with logarithm minus infinity. -/
theorem binary_expanding_determinant_log_gap
    (σ : Substitution (Fin 2)) (θ : ℝ) (hPerron : IsPositivePerronValue σ θ)
    (hexpanding : IsExpandingIntegerMatrix (fun i j => (incidenceMatrix σ i j : ℤ))) :
    extendedLogMean (letterTorusHaar 2)
      (fun z : Fin 2 → FrequencyCircle => (fourierMatrix σ (fun i => fourier 1 (z i))).det) <
        ((Real.log θ / 2 : ℝ) : EReal) := by
  classical
  let D := binaryTorusDeterminant σ
  let M : Matrix (Fin 2) (Fin 2) ℤ := fun i j => incidenceMatrix σ i j
  have hD := finite_fourier_support_binaryTorusDeterminant σ
  have heq : (fun z : Fin 2 → FrequencyCircle =>
      (fourierMatrix σ (fun i => fourier 1 (z i))).det) = D :=
    funext (fun z => (binaryTorusDeterminant_apply σ z).symm)
  rw [heq]
  by_cases hDzero : D = 0
  · rw [hDzero]
    change extendedLogMean (letterTorusHaar 2) (fun _ => (0 : ℂ)) < _
    rw [extendedLogMean_zero_torus]
    exact EReal.bot_lt_coe _
  obtain ⟨hlogD, hDae⟩ := torus_log_data_of_finite_fourier_support D hD hDzero
  rw [extendedLogMean_eq_integral_log _ _ hDae hlogD]
  apply EReal.coe_lt_coe_iff.mpr
  by_contra hnot
  have hnogap : Real.log θ ≤ 2 * ∫ z, Real.log ‖D z‖ ∂letterTorusHaar 2 := by
    have hh := le_of_not_gt hnot
    linarith
  have hdet : M.det ≠ 0 := expanding_integer_matrix_det_ne_zero M hexpanding
  have hDexp : D = torusPolynomial hD.toFinset (torusFourierCoeff D) :=
    finite_torusFourier_expansion D hD
  obtain ⟨Q, c, hQ⟩ := squared_torusPolynomial_expansion hD.toFinset (torusFourierCoeff D)
  rw [← hDexp] at hQ
  let h₀finite := finite_fourier_support_binaryDeterminantWeight
  obtain ⟨C, _, hmoment⟩ := binaryDeterminant_scalarOrbit_moment σ θ hPerron
  obtain ⟨H, hHne, hHfinite, hidentity⟩ := actual_scalar_polynomial_identity_of_no_gap
    M hdet (inverseFrequencyOperator M) (inverseFrequencyOperator_inverts M hdet)
    (expanding_integer_matrix_inverse_norm_summable M hexpanding)
    D binaryDeterminantWeight hD hDzero h₀finite.toFinset Q c hQ
    (fun k hk => h₀finite.mem_toFinset.mpr hk)
    (fun z => sq_nonneg _) binaryDeterminantWeight_ne_zero
    θ hPerron.1 C (fun n _ => hmoment n) hnogap
  have hHexp : H = torusPolynomial hHfinite.toFinset (torusFourierCoeff H) :=
    finite_torusFourier_expansion H hHfinite
  have hid : complexSquaredNorm D * H = (θ : ℂ) • originalMatrixPullback M H := by
    ext z
    exact hidentity z
  apply original_squared_polynomial_identity_vertex_obstruction M hdet
    hD.toFinset hHfinite.toFinset
    (nonempty_finite_fourier_support D hD hDzero)
    (nonempty_finite_fourier_support H hHfinite hHne)
    (torusFourierCoeff D) (torusFourierCoeff H)
    (fun k hk => hD.mem_toFinset.mp hk) (fun k hk => hHfinite.mem_toFinset.mp hk)
    1 θ (by norm_num)
    (binaryTorusDeterminant_exposed_coefficient_bound σ)
    (by simpa only [one_pow] using hPerron.1)
  simpa only [← hDexp, ← hHexp] using hid

end GelfondSarnak.Spectral
