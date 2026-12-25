import GelfondSarnak.Spectral.KernelTransfer
import GelfondSarnak.Spectral.AdditiveCocycle
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Nonsingular integral matrices on the original letter torus

The actual integral matrix action is a continuous additive endomorphism.
The adjugate identity proves surjectivity and confines its kernel to a
finite torsion grid. Thus nonsingularity alone supplies the concrete
endomorphism required by finite-kernel transfer.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators Matrix

/-- Paper: e:scalar. The original row action of an integral matrix
as an additive endomorphism of the letter torus. -/
def integerTorusHom {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) :
    (Fin d → FrequencyCircle) →+ (Fin d → FrequencyCircle) where
  toFun x i := ∑ j, M i j • x j
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp [smul_add, Finset.sum_add_distrib]

/-- Paper: e:scalar. The original integral matrix action is
continuous on the full letter torus. -/
theorem continuous_integerTorusHom {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) :
    Continuous (integerTorusHom M) := by
  apply continuous_pi
  intro i
  exact continuous_finsetSum Finset.univ
    (fun j _ => (continuous_apply j).zsmul (M i j))

/-- Paper: e:scalar. Composition of actual torus actions follows
the original matrix multiplication, with the row convention preserved. -/
theorem integerTorusHom_mul {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℤ)
    (x : Fin d → FrequencyCircle) :
    integerTorusHom (M * N) x = integerTorusHom M (integerTorusHom N x) := by
  ext i
  change (∑ j, (∑ k, M i k * N k j) • x j) =
    ∑ k, M i k • ∑ j, N k j • x j
  simp_rw [Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

private theorem integerTorusHom_smul_one {d : ℕ} (n : ℤ)
    (x : Fin d → FrequencyCircle) :
    integerTorusHom (n • (1 : Matrix (Fin d) (Fin d) ℤ)) x = n • x := by
  ext i
  simp [integerTorusHom, Matrix.one_apply, ite_smul]

/-- Paper: e:scalar. A nonsingular integral matrix acts
surjectively on the actual torus. The proof uses the integer adjugate
and divisibility of the original circle. -/
theorem surjective_integerTorusHom {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ)
    (hdet : M.det ≠ 0) : Function.Surjective (integerTorusHom M) := by
  intro y
  let z : Fin d → FrequencyCircle := fun i => DivisibleBy.div (y i) M.det
  refine ⟨integerTorusHom M.adjugate z, ?_⟩
  rw [← integerTorusHom_mul, Matrix.mul_adjugate, integerTorusHom_smul_one]
  ext i
  exact DivisibleBy.div_cancel (y i) hdet

/-- Paper: e:scalar. The actual kernel of a nonsingular integral
matrix is contained in the finite torsion grid killed by its determinant. -/
theorem integerTorusHom_kernel_torsion {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℤ) (x : Fin d → FrequencyCircle)
    (hx : integerTorusHom M x = 0) : ∀ i, M.det • x i = 0 := by
  have he := congrArg (integerTorusHom M.adjugate) hx
  rw [← integerTorusHom_mul, Matrix.adjugate_mul, integerTorusHom_smul_one,
    map_zero] at he
  exact fun i => congrFun he i

/-- Paper: e:scalar. Nonsingularity proves finiteness of the actual
toral kernel, rather than assuming a finite inverse-fibre model. -/
theorem finite_integerTorusHom_ker {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℤ) (hdet : M.det ≠ 0) :
    ((integerTorusHom M).ker : Set (Fin d → FrequencyCircle)).Finite := by
  have ht : {x : FrequencyCircle | M.det • x = 0}.Finite :=
    AddCircle.finite_torsion_of_isSMulRegular_int (1 : ℝ) M.det
      (fun _ => by simp [hdet])
  apply (Set.Finite.pi' (fun _ : Fin d => ht)).subset
  intro x hx i
  exact integerTorusHom_kernel_torsion M x hx i

/-- Paper: e:scalar. The actual nonsingular integral torus action
preserves the original product Haar measure. -/
theorem integerTorusHom_measurePreserving {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℤ) (hdet : M.det ≠ 0) :
    MeasurePreserving (integerTorusHom M) (letterTorusHaar d) (letterTorusHaar d) := by
  letI : Measure.IsAddHaarMeasure circleHaar := by unfold circleHaar; infer_instance
  letI : Measure.IsAddHaarMeasure (letterTorusHaar d) := by
    unfold letterTorusHaar; infer_instance
  exact AddMonoidHom.measurePreserving (continuous_integerTorusHom M)
    (surjective_integerTorusHom M hdet) rfl

/-- Paper: eq:main-cocycle. For a substitution, the integral torus
homomorphism agrees with the original count-row incidence action. -/
theorem integerTorusHom_incidence {d : ℕ} (σ : Substitution (Fin d)) :
    (integerTorusHom (fun i j => (incidenceMatrix σ i j : ℤ)) :
      (Fin d → FrequencyCircle) → (Fin d → FrequencyCircle)) = incidenceTorusAction σ := by
  ext x i
  simp [integerTorusHom, incidenceTorusAction, natCast_zsmul]

/-- Paper: e:scalar. The continuous transfer operator for the
original nonsingular integral matrix, with its finite kernel constructed
from the adjugate and circle torsion rather than supplied as an input. -/
def integerTorusTransfer {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ)
    (hdet : M.det ≠ 0) :
    C((Fin d → FrequencyCircle), ℝ) →L[ℝ] C((Fin d → FrequencyCircle), ℝ) := by
  letI : Fintype (integerTorusHom M).ker := (finite_integerTorusHom_ker M hdet).fintype
  exact kernelTransfer (integerTorusHom M) (continuous_integerTorusHom M)
    (surjective_integerTorusHom M hdet)

/-- Paper: e:scalar. Integration of the constructed matrix transfer
preserves the actual product Haar integral on the original torus. -/
theorem integral_integerTorusTransfer {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℤ) (hdet : M.det ≠ 0)
    (f : C((Fin d → FrequencyCircle), ℝ)) :
    (∫ x, integerTorusTransfer M hdet f x ∂letterTorusHaar d) =
      ∫ x, f x ∂letterTorusHaar d := by
  letI : Fintype (integerTorusHom M).ker := (finite_integerTorusHom_ker M hdet).fintype
  letI : Measure.IsAddHaarMeasure circleHaar := by unfold circleHaar; infer_instance
  letI : Measure.IsAddHaarMeasure (letterTorusHaar d) := by
    unfold letterTorusHaar; infer_instance
  exact integral_kernelTransfer (integerTorusHom M) (continuous_integerTorusHom M)
    (surjective_integerTorusHom M hdet) (letterTorusHaar d) f

end GelfondSarnak.Spectral
