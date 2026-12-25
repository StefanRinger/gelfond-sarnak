import GelfondSarnak.Spectral.FourierParseval

/-!
# The additive torus action and the periodic invariant section

The multiplicative word algebra is identified with the actual count-row
matrix action on the letter torus. The Fourier products in the spectral
targets consequently satisfy the paper's cocycle identities. A nonzero
periodic point supplies an actual nonzero fixed vector of its Fourier
product, without assuming any spectral gap.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators Matrix

/-- Paper: eq:main-cocycle. The count-row incidence action on the additive
letter torus, with natural multiplicities acting by repeated addition. -/
def incidenceTorusAction {d : ℕ} (σ : Substitution (Fin d))
    (z : Fin d → FrequencyCircle) : Fin d → FrequencyCircle :=
  fun i => ∑ j : Fin d, incidenceMatrix σ i j • z j

/-- Paper: eq:main-cocycle. The first circle character takes sums to
products with the positive exponential convention. -/
theorem fourier_one_add (x y : FrequencyCircle) :
    fourier 1 (x + y) = fourier 1 x * fourier 1 y := by
  simp only [fourier_apply, one_zsmul, AddCircle.toCircle_add, Circle.coe_mul]

/-- Paper: e:prefix. The actual character of a finite count row is the
product of its letter characters. -/
theorem fourier_one_sum {ι : Type*} (s : Finset ι) (z : ι → FrequencyCircle) :
    fourier 1 (∑ i ∈ s, z i) = ∏ i ∈ s, fourier 1 (z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fourier_eval_zero]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, fourier_one_add, ih]

/-- Paper: eq:main-cocycle. The multiplicative phase map is exactly the
count-row additive incidence action under the original circle character. -/
theorem phaseMap_eq_incidenceTorusAction {d : ℕ} (σ : Substitution (Fin d))
    (z : Fin d → FrequencyCircle) :
    phaseMap σ (fun i => fourier 1 (z i)) =
      fun i => fourier 1 (incidenceTorusAction σ z i) := by
  funext i
  simp only [phaseMap, incidenceTorusAction, fourier_one_sum,
    fourier_one_nsmul, incidenceMatrix, wordCharacter_eq_prod_count,
    fourier_natCast_eq_pow]

/-- Paper: eq:main-cocycle. Every transformed word character is the character
of the corresponding iterate of the actual additive incidence action. -/
theorem phaseMap_iterate_eq_incidenceTorusAction {d : ℕ}
    (σ : Substitution (Fin d)) (n : ℕ) (z : Fin d → FrequencyCircle) :
    phaseMap (iterateSubstitution σ n) (fun i => fourier 1 (z i)) =
      fun i => fourier 1 (((incidenceTorusAction σ)^[n] z) i) := by
  induction n with
  | zero => simp [phaseMap_iterate_zero]
  | succ n ih =>
      rw [phaseMap_iterate_succ, ih, phaseMap_eq_incidenceTorusAction,
        Function.iterate_succ_apply']

/-- Paper: eq:main-cocycle. The original additive Fourier product at level zero
is the identity matrix, without a Perron scaling. -/
@[simp] theorem additiveFourierProduct_zero {d : ℕ}
    (σ : Substitution (Fin d)) (z : Fin d → FrequencyCircle) :
    additiveFourierProduct σ 0 z = 1 :=
  fourierMatrix_iterate_zero σ _

/-- Paper: eq:main-cocycle. One more level multiplies on the left by the
original Fourier matrix at the actual count-row orbit point. -/
theorem additiveFourierProduct_succ {d : ℕ}
    (σ : Substitution (Fin d)) (n : ℕ) (z : Fin d → FrequencyCircle) :
    additiveFourierProduct σ (n + 1) z =
      additiveFourierProduct σ 1 ((incidenceTorusAction σ)^[n] z) *
        additiveFourierProduct σ n z := by
  unfold additiveFourierProduct
  rw [iterateSubstitution_one, fourierMatrix_iterate_succ,
    phaseMap_iterate_eq_incidenceTorusAction]

/-- Paper: eq:main-cocycle. Splitting at an arbitrary actual level gives the
precise descending cocycle product over the additive incidence action. -/
theorem additiveFourierProduct_add {d : ℕ}
    (σ : Substitution (Fin d)) (m n : ℕ) (z : Fin d → FrequencyCircle) :
    additiveFourierProduct σ (m + n) z =
      additiveFourierProduct σ n ((incidenceTorusAction σ)^[m] z) *
        additiveFourierProduct σ m z := by
  unfold additiveFourierProduct
  rw [fourierMatrix_cocycle_add]
  have hphase : (phaseMap σ)^[m] (fun i => fourier 1 (z i)) =
      fun i => fourier 1 (((incidenceTorusAction σ)^[m] z) i) := by
    rw [← phaseMap_iterate]
    exact phaseMap_iterate_eq_incidenceTorusAction σ m z
  rw [hphase]

/-- Paper: eq:main-binary-determinant. The determinant of the actual additive Fourier
product is the scalar product over its original count-row orbit. -/
theorem additiveFourierProduct_det {d : ℕ}
    (σ : Substitution (Fin d)) (n : ℕ) (z : Fin d → FrequencyCircle) :
    (additiveFourierProduct σ n z).det =
      ∏ j ∈ Finset.range n,
        (additiveFourierProduct σ 1 ((incidenceTorusAction σ)^[j] z)).det := by
  induction n with
  | zero => simp [additiveFourierProduct_zero]
  | succ n ih =>
      rw [additiveFourierProduct_succ, Matrix.det_mul, ih, Finset.prod_range_succ]
      exact mul_comm _ _

/-- Paper: e:pisot-witness and eq:main-binary-determinant. The original Fourier product
carries the invariant section to its value at the exact orbit endpoint. -/
theorem additiveFourierProduct_invariantSection {d : ℕ}
    (σ : Substitution (Fin d)) (n : ℕ) (z : Fin d → FrequencyCircle) :
    additiveFourierProduct σ n z *ᵥ (fun i => 1 - fourier 1 (z i)) =
      fun i => 1 - fourier 1 (((incidenceTorusAction σ)^[n] z) i) := by
  unfold additiveFourierProduct
  rw [fourierMatrix_invariantSection, phaseMap_iterate_eq_incidenceTorusAction]

/-- Paper: e:pisot-witness. The first circle character is faithful on
exactly the period-one circle used in the Fourier products. -/
theorem fourier_one_injective :
    Function.Injective (fun t : FrequencyCircle => fourier 1 t) := by
  intro x y h
  apply AddCircle.injective_toCircle (T := (1 : ℝ)) one_ne_zero
  apply Subtype.ext
  simpa only [fourier_one] using h

/-- Paper: e:pisot-witness. A nonzero torus point has a nonzero invariant
section, so the periodic-point eigenvalue assertion is not vacuous. -/
theorem invariantSection_ne_zero {d : ℕ} (z : Fin d → FrequencyCircle) (hz : z ≠ 0) :
    (fun i => 1 - fourier 1 (z i)) ≠ (0 : Fin d → ℂ) := by
  intro h
  apply hz
  funext i
  apply fourier_one_injective
  have hi := congrFun h i
  change 1 - fourier 1 (z i) = 0 at hi
  change fourier 1 (z i) = fourier 1 (0 : FrequencyCircle)
  rw [fourier_eval_zero]
  exact (sub_eq_zero.mp hi).symm

/-- Paper: e:pisot-witness. Every nonzero periodic torus point gives the
actual eigenvalue one of its original Fourier product. The period need
not be minimal. This is only the algebraic witness, not the periodic test. -/
theorem periodicFourierProduct_has_fixed_vector {d : ℕ}
    (σ : Substitution (Fin d)) (q : ℕ) (z : Fin d → FrequencyCircle)
    (hz : z ≠ 0) (hperiodic : (incidenceTorusAction σ)^[q] z = z) :
    ∃ v : Fin d → ℂ, v ≠ 0 ∧ additiveFourierProduct σ q z *ᵥ v = v := by
  refine ⟨(fun i => 1 - fourier 1 (z i)), invariantSection_ne_zero z hz, ?_⟩
  rw [additiveFourierProduct_invariantSection, hperiodic]

end GelfondSarnak.Spectral
