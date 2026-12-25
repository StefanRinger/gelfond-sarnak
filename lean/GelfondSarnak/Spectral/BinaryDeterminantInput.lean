import GelfondSarnak.Spectral.BinaryDeterminantVertices
import GelfondSarnak.Spectral.PerronParseval

/-!
# The original weighted determinant input to scalar strictness

The weight is the literal squared character difference at the second
letter. Its nonvanishing, actual finite Fourier support and actual
weighted orbit identity are proved. The Perron Parseval bound then supplies the
original scalar second moment.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators

/-- Paper: eq:main-binary-determinant. The original nonnegative polynomial weight
at the second letter, including its zero set. -/
def binaryDeterminantWeight : C((Fin 2 → FrequencyCircle), ℝ) :=
  ⟨fun z => ‖(1 : ℂ) - fourier 1 (z 1)‖ ^ 2,
    ((continuous_const : Continuous (fun _ : Fin 2 → FrequencyCircle => (1 : ℂ))).sub
      ((fourier 1).continuous.comp (continuous_apply 1))).norm.pow 2⟩

private theorem binary_characterDifference_apply (z : Fin 2 → FrequencyCircle) :
    (torusPhase 0 - torusPhase (Pi.single (1 : Fin 2) (1 : ℤ)) :
      C((Fin 2 → FrequencyCircle), ℂ)) z =
      1 - fourier 1 (z 1) := by
  simp [torusPhase, ContinuousMap.sub_apply, Fin.prod_univ_two, fourier_zero]

private theorem finite_fourier_support_phase {d : ℕ} (l : Fin d → ℤ) :
    (Function.support (torusFourierCoeff (torusPhase l))).Finite := by
  apply (Set.finite_singleton l).subset
  intro k hk
  by_contra hn
  apply hk
  rw [torusFourierCoeff_phase]
  exact if_neg (by simpa using hn)

/-- Paper: eq:main-binary-determinant. The original character-difference weight
is nonzero as a continuous function, proved using an actual Fourier
coefficient rather than a chosen representative of a torus point. -/
theorem binaryDeterminantWeight_ne_zero : binaryDeterminantWeight ≠ 0 := by
  let F := torusPhase (0 : Fin 2 → ℤ) - torusPhase (Pi.single (1 : Fin 2) (1 : ℤ))
  have hFne : F ≠ 0 := by
    intro hz
    have hh := congrArg (fun f : C((Fin 2 → FrequencyCircle), ℂ) => torusFourierCoeff f 0) hz
    change torusFourierCoeff
      (torusPhase (0 : Fin 2 → ℤ) - torusPhase (Pi.single (1 : Fin 2) (1 : ℤ))) 0 =
        torusFourierCoeff (0 : C((Fin 2 → FrequencyCircle), ℂ)) 0 at hh
    rw [torusFourierCoeff_sub, torusFourierCoeff_phase, torusFourierCoeff_phase] at hh
    have he : (0 : Fin 2 → ℤ) ≠ Pi.single (1 : Fin 2) (1 : ℤ) := by
      intro h
      have hh := congrFun h 1
      norm_num at hh
    simp [he, torusFourierCoeff] at hh
  intro hz
  apply hFne
  ext z
  apply norm_eq_zero.mp
  have hh := congrArg (fun f : C((Fin 2 → FrequencyCircle), ℝ) => f z) hz
  change ‖1 - fourier 1 (z 1)‖ ^ 2 = 0 at hh
  change ‖F z‖ = 0
  rw [show F z = 1 - fourier 1 (z 1) from binary_characterDifference_apply z]
  nlinarith

/-- Paper: eq:main-binary-determinant. The real original weight has actual finite
Fourier support after its canonical complex embedding. -/
theorem finite_fourier_support_binaryDeterminantWeight :
    (Function.support (torusFourierCoeff
      (Complex.ofRealCLM.compLeftContinuous ℝ (Fin 2 → FrequencyCircle)
        binaryDeterminantWeight))).Finite := by
  let F := torusPhase (0 : Fin 2 → ℤ) - torusPhase (Pi.single (1 : Fin 2) (1 : ℤ))
  have hF := finite_fourier_support_sub _ _ (finite_fourier_support_phase 0)
    (finite_fourier_support_phase (Pi.single (1 : Fin 2) (1 : ℤ)))
  have he : Complex.ofRealCLM.compLeftContinuous ℝ (Fin 2 → FrequencyCircle)
      binaryDeterminantWeight = complexSquaredNorm F := by
    ext z
    change ((‖1 - fourier 1 (z 1)‖ ^ 2 : ℝ) : ℂ) = ((‖F z‖ ^ 2 : ℝ) : ℂ)
    rw [show F z = 1 - fourier 1 (z 1) from binary_characterDifference_apply z]
  rw [he]
  have hFexp : F = torusPolynomial hF.toFinset (torusFourierCoeff F) :=
    finite_torusFourier_expansion F hF
  rw [hFexp]
  exact finite_fourier_support_squared_torusPolynomial _ _

/-- Paper: eq:main-binary-determinant. The original scalar weighted orbit is
exactly the squared original weighted determinant cocycle, with the
actual incidence action and descending Fourier-product convention. -/
theorem binaryDeterminant_scalarOrbitWeight (σ : Substitution (Fin 2))
    (n : ℕ) (z : Fin 2 → FrequencyCircle) :
    scalarOrbitWeight (integerTorusHom (fun i j => (incidenceMatrix σ i j : ℤ)))
      (binaryTorusDeterminant σ) binaryDeterminantWeight n z =
      ‖(1 - fourier 1 (z 1)) * (additiveFourierProduct σ n z).det‖ ^ 2 := by
  unfold scalarOrbitWeight
  rw [integerTorusHom_incidence, additiveFourierProduct_det, norm_mul, mul_pow]
  change ‖1 - fourier 1 (z 1)‖ ^ 2 *
      (∏ j ∈ Finset.range n, ‖binaryTorusDeterminant σ ((incidenceTorusAction σ)^[j] z)‖ ^ 2) = _
  rw [norm_prod, Finset.prod_pow]
  congr 1
  apply congrArg (fun t : ℝ => t ^ 2)
  apply Finset.prod_congr rfl
  intro j _
  rw [binaryTorusDeterminant_apply]
  simp only [additiveFourierProduct, iterateSubstitution_one]

/-- Paper: e:binary-full-gap. The actual scalar determinant orbit has the original
second-moment bound at the positive Perron value. -/
theorem binaryDeterminant_scalarOrbit_moment (σ : Substitution (Fin 2))
    (θ : ℝ) (hPerron : IsPositivePerronValue σ θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (∫ z, scalarOrbitWeight
        (integerTorusHom (fun i j => (incidenceMatrix σ i j : ℤ)))
        (binaryTorusDeterminant σ) binaryDeterminantWeight n z ∂letterTorusHaar 2) ≤
          C * θ ^ n := by
  obtain ⟨C, hC, hbound⟩ := perron_binary_weightedDeterminant_moments σ θ hPerron
  exact ⟨C, hC, fun n => by simpa only [binaryDeterminant_scalarOrbitWeight] using (hbound n).1⟩

end GelfondSarnak.Spectral
