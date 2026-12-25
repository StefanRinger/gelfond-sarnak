import GelfondSarnak.Spectral.ExpandingFrequencyOperator
import GelfondSarnak.Spectral.ScalarStrictness

/-!
# Scalar strictness for the original expanding integral matrix

Expansion means that every complex spectral value of the original
integer matrix has modulus greater than one. This supplies nonsingularity,
the actual inverse frequency operator and summability of its power norms.
The scalar conclusion therefore has exactly the original second-moment
and Newton-vertex hypotheses, with no additional transfer or logarithmic
assumption. The genuine extended logarithm includes the zero polynomial.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory

/-- Paper: e:scalar. The original eigenvalue definition of an
expanding integral matrix, stated using its full complex spectrum. -/
def IsExpandingIntegerMatrix {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) : Prop :=
  ∀ z ∈ spectrum ℂ (M.map (Int.castRingHom ℂ)), 1 < ‖z‖

/-- Paper: e:scalar. Expansion itself proves that the original
integer matrix is nonsingular; no independent determinant premise remains. -/
theorem expanding_integer_matrix_det_ne_zero {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℤ) (hexpanding : IsExpandingIntegerMatrix M) :
    M.det ≠ 0 := by
  have hu : IsUnit (M.map (Int.castRingHom ℂ)) := by
    apply (spectrum.zero_notMem_iff ℂ).mp
    intro hz
    have h := hexpanding 0 hz
    simp only [norm_zero] at h
    exact (not_lt_of_ge zero_le_one) h
  have hdet : (M.map (Int.castRingHom ℂ)).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  intro hz
  apply hdet
  change ((Int.castRingHom ℂ).mapMatrix M).det = 0
  rw [← (Int.castRingHom ℂ).map_det, hz, map_zero]

/-- Paper: e:scalar. The original expansion condition alone gives
summable powers of the actual inverse frequency operator, also in
dimension zero where every operator norm is zero. -/
theorem expanding_integer_matrix_inverse_norm_summable {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℤ) (hexpanding : IsExpandingIntegerMatrix M) :
    Summable (fun n : ℕ => ‖inverseFrequencyOperator M ^ n‖) := by
  by_cases hd : 0 < d
  · exact inverseFrequencyOperator_norm_summable hd M
      (expanding_integer_matrix_det_ne_zero M hexpanding) hexpanding
  · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
    subst d
    have hz : ∀ n : ℕ, inverseFrequencyOperator M ^ n = 0 :=
      fun _ => Subsingleton.elim _ _
    simpa only [hz, norm_zero] using (summable_zero : Summable (fun _ : ℕ => (0 : ℝ)))

/-- Paper: e:scalar. Scalar strictness from the original expanding
integral matrix, the original weighted second moment and actual
Newton-polytope vertex coefficients. All inverse-power, finite-transfer,
fixed-point, logarithmic and vertex-obstruction steps are discharged.
The conclusion retains the genuine extended value minus infinity. -/
theorem scalar_polynomial_strictness {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℤ) (hexpanding : IsExpandingIntegerMatrix M)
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
  have hdet := expanding_integer_matrix_det_ne_zero M hexpanding
  exact scalar_polynomial_extended_log_strict_of_inverse_norm_summable M hdet
    (inverseFrequencyOperator M) (inverseFrequencyOperator_inverts M hdet)
    (expanding_integer_matrix_inverse_norm_summable M hexpanding)
    D h₀ hD h₀finite h₀nonneg h₀ne growth C B hgrowth hbound hvertex hgap

end GelfondSarnak.Spectral
