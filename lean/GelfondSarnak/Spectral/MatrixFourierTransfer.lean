import GelfondSarnak.Spectral.ComplexKernelTransfer
import GelfondSarnak.Spectral.MatrixTorus
import GelfondSarnak.Spectral.TorusPhases
import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# Actual Fourier coefficients of the matrix transfer

The original integral matrix action pulls a frequency row back by right multiplication. Haar duality
therefore evaluates every coefficient of the actual transfer. Nonsingularity makes this frequency
map injective, so finite Fourier support is preserved. The complete Fourier theory reconstructs the
original continuous function from that support.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators ComplexConjugate Matrix

/-- Paper: e:scalar. The original pullback of an integral Fourier
row by the actual row-convention matrix action. -/
def integerFrequencyPullback {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ)
    (k : Fin d → ℤ) : Fin d → ℤ := k ᵥ* M

/-- Paper: e:scalar. The original torus character is the first
circle character of the actual integral frequency pairing. -/
theorem torusPhase_eq_fourier_sum {d : ℕ} (k : Fin d → ℤ)
    (x : Fin d → FrequencyCircle) :
    torusPhase k x = fourier 1 (∑ i, k i • x i) := by
  rw [fourier_one_sum]
  change (∏ i, fourier (k i) (x i)) = ∏ i, fourier 1 (k i • x i)
  apply Finset.prod_congr rfl
  intro i _
  simp only [fourier_apply, one_zsmul]

/-- Paper: e:scalar. Original characters pull back under the actual
torus endomorphism by right multiplication of their frequency rows. -/
theorem torusPhase_integerTorusHom {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℤ) (k : Fin d → ℤ)
    (x : Fin d → FrequencyCircle) :
    torusPhase k (integerTorusHom M x) = torusPhase (integerFrequencyPullback M k) x := by
  rw [torusPhase_eq_fourier_sum, torusPhase_eq_fourier_sum]
  congr 1
  change (∑ i, k i • ∑ j, M i j • x j) = ∑ j, (∑ i, k i * M i j) • x j
  simp_rw [Finset.smul_sum, Finset.sum_smul, mul_smul]
  exact Finset.sum_comm

/-- Paper: e:scalar. Nonsingularity makes the original integral
frequency pullback injective, by the same adjugate identity. -/
theorem integerFrequencyPullback_injective {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℤ) (hdet : M.det ≠ 0) :
    Function.Injective (integerFrequencyPullback M) := by
  intro k l h
  have he := congrArg (fun r : Fin d → ℤ => r ᵥ* M.adjugate) h
  change k ᵥ* M ᵥ* M.adjugate = l ᵥ* M ᵥ* M.adjugate at he
  simp only [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul,
    Matrix.vecMul_one] at he
  funext i
  exact mul_left_cancel₀ hdet (congrFun he i)

/-- Paper: e:scalar. The actual Fourier coefficient with the
original product Haar measure and the positive character convention. -/
def torusFourierCoeff {d : ℕ} (f : (Fin d → FrequencyCircle) → ℂ)
    (k : Fin d → ℤ) : ℂ :=
  ∫ x, conj (torusPhase k x) * f x ∂letterTorusHaar d

/-- Paper: e:scalar. The original coefficient and measure agree with the complete
multivariate Fourier theory in Mathlib. -/
theorem torusFourierCoeff_eq_mFourierCoeff {d : ℕ}
    (f : (Fin d → FrequencyCircle) → ℂ) (k : Fin d → ℤ) :
    torusFourierCoeff f k = UnitAddTorus.mFourierCoeff f k := by
  unfold UnitAddTorus.mFourierCoeff
  simp only [UnitAddTorus.mFourier_neg, smul_eq_mul]
  rfl

/-- Paper: e:scalar. The constructed continuous complex transfer
of the original nonsingular integer matrix. Its finite kernel is proved
finite by the determinant torsion grid. -/
def complexIntegerTorusTransfer {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ)
    (hdet : M.det ≠ 0) :
    C((Fin d → FrequencyCircle), ℂ) →L[ℝ] C((Fin d → FrequencyCircle), ℂ) := by
  letI : Fintype (integerTorusHom M).ker := (finite_integerTorusHom_ker M hdet).fintype
  exact complexKernelTransfer (integerTorusHom M) (continuous_integerTorusHom M)
    (surjective_integerTorusHom M hdet)

/-- Paper: e:scalar. Every Fourier coefficient of the actual
matrix transfer is exactly the original coefficient at the pulled-back
integral row. -/
theorem torusFourierCoeff_matrix_transfer {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℤ) (hdet : M.det ≠ 0)
    (f : C((Fin d → FrequencyCircle), ℂ)) (k : Fin d → ℤ) :
    torusFourierCoeff (complexIntegerTorusTransfer M hdet f) k =
      torusFourierCoeff f (integerFrequencyPullback M k) := by
  letI : Fintype (integerTorusHom M).ker := (finite_integerTorusHom_ker M hdet).fintype
  letI : Measure.IsAddHaarMeasure circleHaar := by unfold circleHaar; infer_instance
  letI : Measure.IsAddHaarMeasure (letterTorusHaar d) := by
    unfold letterTorusHaar; infer_instance
  have he := complexKernelTransfer_integral_duality (integerTorusHom M)
    (continuous_integerTorusHom M) (surjective_integerTorusHom M hdet)
    (letterTorusHaar d) f
    ⟨fun x => conj (torusPhase k x), continuous_star.comp (torusPhase k).continuous⟩
  change torusFourierCoeff (complexIntegerTorusTransfer M hdet f) k =
    ∫ x, conj (torusPhase k (integerTorusHom M x)) * f x ∂letterTorusHaar d at he
  simpa only [torusPhase_integerTorusHom, torusFourierCoeff] using he

/-- Paper: e:scalar. Finite Fourier support is preserved by the
actual matrix transfer; the proof uses injectivity of the original
integral frequency pullback and the exact coefficient identity. -/
theorem finite_fourier_support_matrix_transfer {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℤ) (hdet : M.det ≠ 0)
    (f : C((Fin d → FrequencyCircle), ℂ))
    (hf : (Function.support (torusFourierCoeff f)).Finite) :
    (Function.support (torusFourierCoeff (complexIntegerTorusTransfer M hdet f))).Finite := by
  apply (hf.preimage (integerFrequencyPullback_injective M hdet).injOn).subset
  intro k hk
  change torusFourierCoeff f (integerFrequencyPullback M k) ≠ 0
  simpa only [Function.mem_support, torusFourierCoeff_matrix_transfer] using hk

/-- Paper: e:scalar. A continuous function with finite original
Fourier support equals its finite Fourier expansion everywhere. This
uses the complete Mathlib Fourier theorem, rather than assuming a
coefficient-uniqueness or finite-polynomial reconstruction principle. -/
theorem finite_torusFourier_expansion {d : ℕ}
    (f : C((Fin d → FrequencyCircle), ℂ))
    (hf : (Function.support (torusFourierCoeff f)).Finite) :
    f = ∑ k ∈ hf.toFinset, torusFourierCoeff f k • torusPhase k := by
  have heq : UnitAddTorus.mFourierCoeff f = torusFourierCoeff f :=
    funext (fun k => (torusFourierCoeff_eq_mFourierCoeff f k).symm)
  have hs : Summable (UnitAddTorus.mFourierCoeff f) := by
    rw [heq]
    exact summable_of_hasFiniteSupport hf
  have hseries := UnitAddTorus.hasSum_mFourier_series_of_summable hs
  change HasSum (fun k => UnitAddTorus.mFourierCoeff f k • torusPhase k) f at hseries
  rw [heq] at hseries
  apply hseries.unique
  apply hasSum_sum_of_ne_finset_zero
  intro k hk
  have hk' : torusFourierCoeff f k = 0 := by
    by_contra hne
    exact hk (hf.mem_toFinset.mpr hne)
  rw [hk']
  exact zero_smul ℂ (torusPhase k)

end GelfondSarnak.Spectral
