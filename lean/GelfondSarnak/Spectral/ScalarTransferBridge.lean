import GelfondSarnak.Spectral.TransferOrbitSupport
import GelfondSarnak.Spectral.KernelOrbitMass

/-!
# The same scalar orbit in the real and Fourier function spaces

The original squared-modulus multiplier is represented as a complex
continuous function. Its actual polynomial matrix transfer agrees with
the real scalar kernel transfer on real functions, including every
iterate. Positivity and the original weighted-product mass identity
therefore hold in the Fourier function space used for compactness.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators Topology

/-- Paper: e:scalar. The actual squared modulus of the original
multiplier, embedded in the complex continuous-function space. -/
def complexSquaredNorm {X : Type*} [TopologicalSpace X] (D : C(X, ℂ)) : C(X, ℂ) :=
  Complex.ofRealCLM.compLeftContinuous ℝ X
    ⟨fun x => ‖D x‖ ^ 2, D.continuous.norm.pow 2⟩

/-- Paper: e:scalar. The actual real normalized scalar transfer of
the original nonsingular integer torus matrix. Its finite kernel is
constructed by the determinant argument. -/
def scalarIntegerTorusTransfer {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ)
    (hdet : M.det ≠ 0) (growth : ℝ) (D : C((Fin d → FrequencyCircle), ℂ)) :
    C((Fin d → FrequencyCircle), ℝ) →L[ℝ] C((Fin d → FrequencyCircle), ℝ) := by
  letI : Fintype (integerTorusHom M).ker := (finite_integerTorusHom_ker M hdet).fintype
  exact scalarKernelTransfer (integerTorusHom M) (continuous_integerTorusHom M)
    (surjective_integerTorusHom M hdet) growth D

/-- Paper: e:scalar. The original complex polynomial transfer with
multiplier `|D|^2` is exactly the constructed real scalar transfer after
the canonical embedding of real continuous functions. -/
theorem polynomialMatrixTransfer_squaredNorm_ofReal {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℤ) (hdet : M.det ≠ 0)
    (growth : ℝ) (D : C((Fin d → FrequencyCircle), ℂ))
    (h : C((Fin d → FrequencyCircle), ℝ)) :
    polynomialMatrixTransfer M hdet growth (complexSquaredNorm D)
        (Complex.ofRealCLM.compLeftContinuous ℝ (Fin d → FrequencyCircle) h) =
      Complex.ofRealCLM.compLeftContinuous ℝ (Fin d → FrequencyCircle)
        (scalarIntegerTorusTransfer M hdet growth D h) := by
  letI : Fintype (integerTorusHom M).ker := (finite_integerTorusHom_ker M hdet).fintype
  let q : C((Fin d → FrequencyCircle), ℝ) :=
    ⟨fun x => ‖D x‖ ^ 2, D.continuous.norm.pow 2⟩
  let E := Complex.ofRealCLM.compLeftContinuous ℝ (Fin d → FrequencyCircle)
  have hm : complexSquaredNorm D * E h = E (q * h) := by
    ext x
    simp [complexSquaredNorm, E, q, Complex.ofReal_mul]
  change ((growth⁻¹ : ℝ) : ℂ) •
    complexKernelTransfer (integerTorusHom M) (continuous_integerTorusHom M)
      (surjective_integerTorusHom M hdet) (complexSquaredNorm D * E h) =
    E (growth⁻¹ • kernelTransfer (integerTorusHom M) (continuous_integerTorusHom M)
      (surjective_integerTorusHom M hdet) (q * h))
  rw [hm, complexKernelTransfer_ofReal, map_smul]
  ext x
  simp [E, ContinuousMap.smul_apply, Complex.real_smul]

/-- Paper: e:scalar. Every iterate of the actual complex
squared-modulus transfer agrees with the original real transfer iterate. -/
theorem polynomialMatrixTransfer_squaredNorm_iterate_ofReal {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℤ) (hdet : M.det ≠ 0)
    (growth : ℝ) (D : C((Fin d → FrequencyCircle), ℂ))
    (h₀ : C((Fin d → FrequencyCircle), ℝ)) (n : ℕ) :
    (polynomialMatrixTransfer M hdet growth (complexSquaredNorm D) :
      C((Fin d → FrequencyCircle), ℂ) → C((Fin d → FrequencyCircle), ℂ))^[n]
        (Complex.ofRealCLM.compLeftContinuous ℝ (Fin d → FrequencyCircle) h₀) =
      Complex.ofRealCLM.compLeftContinuous ℝ (Fin d → FrequencyCircle)
        ((scalarIntegerTorusTransfer M hdet growth D :
          C((Fin d → FrequencyCircle), ℝ) → C((Fin d → FrequencyCircle), ℝ))^[n] h₀) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        polynomialMatrixTransfer_squaredNorm_ofReal]

/-- Paper: e:scalar. The mass of every actual Fourier-space
transfer iterate is exactly the normalized original weighted-orbit mass. -/
theorem polynomialMatrixTransfer_squaredNorm_mass {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℤ) (hdet : M.det ≠ 0)
    (growth : ℝ) (D : C((Fin d → FrequencyCircle), ℂ))
    (h₀ : C((Fin d → FrequencyCircle), ℝ)) (n : ℕ) :
    (∫ x, (((polynomialMatrixTransfer M hdet growth (complexSquaredNorm D) :
      C((Fin d → FrequencyCircle), ℂ) → C((Fin d → FrequencyCircle), ℂ))^[n]
        (Complex.ofRealCLM.compLeftContinuous ℝ (Fin d → FrequencyCircle) h₀)) x).re
          ∂letterTorusHaar d) =
      (growth ^ n)⁻¹ * ∫ x, scalarOrbitWeight (integerTorusHom M) D h₀ n x
        ∂letterTorusHaar d := by
  rw [polynomialMatrixTransfer_squaredNorm_iterate_ofReal]
  let R := scalarIntegerTorusTransfer M hdet growth D
  have hpow : (R : C((Fin d → FrequencyCircle), ℝ) →
      C((Fin d → FrequencyCircle), ℝ))^[n] h₀ = (R ^ n) h₀ :=
    congrFun (FunLike.coe_pow_eq_iterate R n).symm h₀
  change (∫ x, ((R : C((Fin d → FrequencyCircle), ℝ) →
    C((Fin d → FrequencyCircle), ℝ))^[n] h₀) x ∂letterTorusHaar d) = _
  rw [hpow]
  letI : Fintype (integerTorusHom M).ker := (finite_integerTorusHom_ker M hdet).fintype
  letI : Measure.IsAddHaarMeasure circleHaar := by unfold circleHaar; infer_instance
  letI : Measure.IsAddHaarMeasure (letterTorusHaar d) := by
    unfold letterTorusHaar; infer_instance
  exact integral_scalarKernelTransfer_pow (integerTorusHom M)
    (continuous_integerTorusHom M) (surjective_integerTorusHom M hdet)
    (letterTorusHaar d) growth D h₀ n

/-- Paper: e:scalar. The actual Fourier-space squared-modulus
transfer orbit remains real and nonnegative at every original point. -/
theorem polynomialMatrixTransfer_squaredNorm_nonneg {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℤ) (hdet : M.det ≠ 0)
    (growth : ℝ) (hgrowth : 0 < growth) (D : C((Fin d → FrequencyCircle), ℂ))
    (h₀ : C((Fin d → FrequencyCircle), ℝ)) (hh₀ : ∀ x, 0 ≤ h₀ x) (n : ℕ) :
    ∀ x, (((polynomialMatrixTransfer M hdet growth (complexSquaredNorm D) :
      C((Fin d → FrequencyCircle), ℂ) → C((Fin d → FrequencyCircle), ℂ))^[n]
        (Complex.ofRealCLM.compLeftContinuous ℝ (Fin d → FrequencyCircle) h₀)) x).im = 0 ∧
      0 ≤ (((polynomialMatrixTransfer M hdet growth (complexSquaredNorm D) :
        C((Fin d → FrequencyCircle), ℂ) → C((Fin d → FrequencyCircle), ℂ))^[n]
          (Complex.ofRealCLM.compLeftContinuous ℝ (Fin d → FrequencyCircle) h₀)) x).re := by
  rw [polynomialMatrixTransfer_squaredNorm_iterate_ofReal]
  let R := scalarIntegerTorusTransfer M hdet growth D
  have hpow : (R : C((Fin d → FrequencyCircle), ℝ) →
      C((Fin d → FrequencyCircle), ℝ))^[n] h₀ = (R ^ n) h₀ :=
    congrFun (FunLike.coe_pow_eq_iterate R n).symm h₀
  intro x
  change 0 = 0 ∧ 0 ≤ ((R : C((Fin d → FrequencyCircle), ℝ) →
    C((Fin d → FrequencyCircle), ℝ))^[n] h₀) x
  rw [hpow]
  refine ⟨rfl, ?_⟩
  letI : Fintype (integerTorusHom M).ker := (finite_integerTorusHom_ker M hdet).fintype
  exact scalarKernelTransfer_pow_nonneg (integerTorusHom M)
    (continuous_integerTorusHom M) (surjective_integerTorusHom M hdet)
    growth hgrowth D h₀ hh₀ n x

end GelfondSarnak.Spectral
