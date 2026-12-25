import GelfondSarnak.Spectral.FiniteExposure

/-!
# Exposed frequencies under the original matrix pullback

The adjugate transports an exposing functional to the image frequency
set. Original Haar coefficients of the actual polynomial pullback are
computed exactly.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators Matrix

/-- The actual integral frequency pullback as an additive homomorphism. -/
def integerFrequencyHom {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) :
    (Fin d → ℤ) →+ (Fin d → ℤ) where
  toFun := integerFrequencyPullback M
  map_zero' := Matrix.zero_vecMul M
  map_add' := fun a b => Matrix.add_vecMul M a b

/-- The original exposing functional transported by the adjugate. -/
def adjugateExposingFunctional {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℤ) (ell : (Fin d → ℤ) →+ ℝ) :
    (Fin d → ℤ) →+ ℝ :=
  (M.det : ℝ)⁻¹ • ell.comp (integerFrequencyHom M.adjugate)

/-- Paper: e:scalar, exposed-vertex step. The adjugate transports
an exposing functional exactly along every original integral frequency
row of a nonsingular matrix. -/
theorem adjugateExposingFunctional_apply {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℤ) (hdet : M.det ≠ 0)
    (ell : (Fin d → ℤ) →+ ℝ) (k : Fin d → ℤ) :
    adjugateExposingFunctional M ell (integerFrequencyPullback M k) = ell k := by
  change (M.det : ℝ)⁻¹ * ell (k ᵥ* M ᵥ* M.adjugate) = ell k
  rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one]
  rw [map_zsmul, zsmul_eq_mul]
  change (M.det : ℝ)⁻¹ * ((M.det : ℝ) * ell k) = ell k
  rw [← mul_assoc, inv_mul_cancel₀ (show (M.det : ℝ) ≠ 0 by exact_mod_cast hdet), one_mul]

/-- Paper: e:scalar, exposed-vertex step. Every exposed original
frequency remains exposed in the actual matrix image of its support. -/
theorem isExposedFrequency_matrix_image {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℤ) (hdet : M.det ≠ 0)
    (S : Finset (Fin d → ℤ)) (ell : (Fin d → ℤ) →+ ℝ)
    (k : Fin d → ℤ) (hk : IsExposedFrequency S ell k) :
    IsExposedFrequency (S.image (integerFrequencyPullback M))
      (adjugateExposingFunctional M ell) (integerFrequencyPullback M k) := by
  classical
  refine ⟨Finset.mem_image.mpr ⟨k, hk.1, rfl⟩, ?_⟩
  intro a ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
  simp only [adjugateExposingFunctional_apply M hdet]
  refine ⟨(hk.2 b hb).1, fun h => ?_⟩
  exact congrArg (integerFrequencyPullback M) ((hk.2 b hb).2 h)

/-- Pullback of an actual continuous torus function by the original matrix. -/
def originalMatrixPullback {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ)
    (f : C((Fin d → FrequencyCircle), ℂ)) : C((Fin d → FrequencyCircle), ℂ) :=
  f.comp ⟨integerTorusHom M, continuous_integerTorusHom M⟩

/-- Paper: e:scalar, exposed-vertex step. Pulling back an original
finite polynomial replaces each original integral row by its actual
matrix pullback and keeps the original coefficient. -/
theorem originalMatrixPullback_polynomial {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℤ)
    (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    originalMatrixPullback M (torusPolynomial S c) =
      ∑ k ∈ S, c k • torusPhase (integerFrequencyPullback M k) := by
  ext x
  simp only [originalMatrixPullback, ContinuousMap.comp_apply, torusPolynomial,
    ContinuousMap.sum_apply, ContinuousMap.smul_apply]
  change (∑ k ∈ S, c k • torusPhase k (integerTorusHom M x)) = _
  simp only [torusPhase_integerTorusHom]

/-- Paper: e:scalar, exposed-vertex step. The actual Haar Fourier
coefficient of a pulled-back polynomial is its finite original row sum. -/
theorem torusFourierCoeff_originalMatrixPullback {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℤ)
    (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) (k : Fin d → ℤ) :
    torusFourierCoeff (originalMatrixPullback M (torusPolynomial S c)) k =
      ∑ a ∈ S, if k = integerFrequencyPullback M a then c a else 0 := by
  classical
  rw [originalMatrixPullback_polynomial, torusFourierCoeff_finsetSum]
  simp only [torusFourierCoeff_smul, torusFourierCoeff_phase, mul_ite, mul_one, mul_zero]

/-- Paper: e:scalar, exposed-vertex step. Nonsingularity prevents
coefficient merging: at an original image row, the original coefficient
is retained exactly. -/
theorem torusFourierCoeff_originalMatrixPullback_image {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℤ) (hdet : M.det ≠ 0)
    (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (k : Fin d → ℤ) (hk : k ∈ S) :
    torusFourierCoeff (originalMatrixPullback M (torusPolynomial S c))
      (integerFrequencyPullback M k) = c k := by
  classical
  rw [torusFourierCoeff_originalMatrixPullback]
  simp only [(integerFrequencyPullback_injective M hdet).eq_iff]
  simp [hk]

/-- Paper: e:scalar, exposed-vertex step. Every nonzero original
coefficient of a pulled-back polynomial belongs to the actual image of
its original finite support. -/
theorem torusFourierCoeff_originalMatrixPullback_nonzero {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℤ)
    (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (k : Fin d → ℤ)
    (hk : torusFourierCoeff (originalMatrixPullback M (torusPolynomial S c)) k ≠ 0) :
    k ∈ S.image (integerFrequencyPullback M) := by
  classical
  by_contra h
  apply hk
  rw [torusFourierCoeff_originalMatrixPullback]
  apply Finset.sum_eq_zero
  intro a ha
  apply if_neg
  intro he
  exact h (Finset.mem_image.mpr ⟨a, ha, he.symm⟩)

end GelfondSarnak.Spectral
