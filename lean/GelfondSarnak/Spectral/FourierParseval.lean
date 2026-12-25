import GelfondSarnak.Spectral.CocycleIdentities
import GelfondSarnak.Spectral.PrefixParseval
import GelfondSarnak.Spectral.Statements
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The exact Fourier second moment

The full letter torus and every fixed positive integral line satisfy the
same exact Parseval identity. The line statement allows arbitrary unit
letter factors, which include all frozen neutral-fibre parameters.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators ComplexConjugate

/-- Paper: e:conventions. The specified circle Haar measure has mass one. -/
instance circleHaar_isProbabilityMeasure : IsProbabilityMeasure circleHaar := by
  unfold circleHaar
  infer_instance

/-- Paper: e:conventions. The finite letter-torus product Haar measure has mass one. -/
instance letterTorusHaar_isProbabilityMeasure (d : ℕ) :
    IsProbabilityMeasure (letterTorusHaar d) := by
  unfold letterTorusHaar
  infer_instance

/-- Paper: e:parseval. The constant mode is the only nonzero Haar integral
among the actual circle characters. -/
theorem integral_fourier_circleHaar (n : ℤ) :
    (∫ t : FrequencyCircle, fourier n t ∂circleHaar) = if n = 0 then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := (1 : ℝ)) n) 0
  simpa [circleHaar, fourierCoeff, fourier_zero, Pi.single_apply, eq_comm] using h

/-- Paper: e:prefix. Repeated occurrence of a letter gives exactly the
corresponding integral Fourier frequency. -/
theorem fourier_natCast_eq_pow (n : ℕ) (t : FrequencyCircle) :
    fourier (n : ℤ) t = (fourier 1 t) ^ n := by
  induction n with
  | zero => simp [fourier_zero]
  | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, fourier_add, ih, pow_succ]

/-- Paper: e:parseval. Every nonempty original word has a nonzero count
frequency, so its character has zero full-torus Haar integral. -/
theorem integral_wordCharacter_torus {d : ℕ} (w : List (Fin d)) (hw : w ≠ []) :
    (∫ z, wordCharacter (fun i => fourier 1 (z i)) w ∂letterTorusHaar d) = 0 := by
  simp_rw [wordCharacter_eq_prod_count, ← fourier_natCast_eq_pow]
  change (∫ z, ∏ i : Fin d, fourier (w.count i : ℤ) (z i)
    ∂Measure.pi (fun _ : Fin d => circleHaar)) = 0
  rw [integral_fintype_prod_eq_prod]
  simp_rw [integral_fourier_circleHaar]
  cases w with
  | nil => exact (hw rfl).elim
  | cons a w =>
      apply Finset.prod_eq_zero (Finset.mem_univ a)
      have hpos : 0 < (a :: w).count a := by simp [List.count_cons]
      have hne : ((a :: w).count a : ℤ) ≠ 0 := by exact_mod_cast hpos.ne'
      exact if_neg hne

/-- Paper: e:parseval. Exact Parseval identity for every entry of an
arbitrary original word, integrated on the complete letter torus. -/
theorem integral_wordFourier_torus_sq {d : ℕ} (w : List (Fin d)) (j : Fin d) :
    (∫ z, ‖wordFourier (fun i => fourier 1 (z i)) w j‖ ^ 2
      ∂letterTorusHaar d) = (w.count j : ℝ) := by
  apply integral_norm_wordFourier_sq
  · intro a
    exact (fourier 1).continuous.comp (continuous_apply a)
  · intro z a
    exact Circle.norm_coe _
  · exact integral_wordCharacter_torus

/-- Paper: eq:main-binary-line. Total integral length of a word for a
fixed positive integral output column. -/
def wordIntegralLength {A : Type*} (u : A → ℕ) : List A → ℕ
  | [] => 0
  | a :: w => u a + wordIntegralLength u w

/-- Paper: eq:main-binary-line. Every nonempty word has positive length
when each letter length is strictly positive. -/
theorem wordIntegralLength_pos {A : Type*} (u : A → ℕ) (hu : ∀ a, 0 < u a)
    (w : List A) (hw : w ≠ []) : 0 < wordIntegralLength u w := by
  cases w with
  | nil => exact (hw rfl).elim
  | cons a w =>
      exact lt_of_lt_of_le (hu a) (Nat.le_add_right _ _)

/-- Paper: eq:main-binary-line. An original
word character on a frozen fibre has one positive integral frequency and
one constant unit factor. -/
theorem wordCharacter_integralLine {A : Type*} [Fintype A] [DecidableEq A]
    (u : A → ℕ) (c : A → ℂ) (w : List A) (t : FrequencyCircle) :
    wordCharacter (fun a => c a * fourier (u a : ℤ) t) w =
      wordCharacter c w * fourier (wordIntegralLength u w : ℤ) t := by
  induction w with
  | nil => simp [wordCharacter, wordIntegralLength, fourier_zero]
  | cons a w ih =>
      simp only [wordCharacter, ih, wordIntegralLength, Nat.cast_add, fourier_add]
      ring

/-- Paper: e:parseval and eq:main-binary-line. Nonempty prefix differences
have zero mean on every positive integral line, uniformly in the frozen
unit letter factors. -/
theorem integral_wordCharacter_line {A : Type*} [Fintype A] [DecidableEq A]
    (u : A → ℕ) (hu : ∀ a, 0 < u a) (c : A → ℂ)
    (w : List A) (hw : w ≠ []) :
    (∫ t : FrequencyCircle,
      wordCharacter (fun a => c a * fourier (u a : ℤ) t) w ∂circleHaar) = 0 := by
  simp_rw [wordCharacter_integralLine]
  rw [integral_const_mul, integral_fourier_circleHaar]
  have hne : (wordIntegralLength u w : ℤ) ≠ 0 := by
    exact_mod_cast (wordIntegralLength_pos u hu w hw).ne'
  rw [if_neg hne, mul_zero]

/-- Paper: e:parseval and eq:main-binary-line. Exact Parseval for each
entry on every fixed positive integral line, including arbitrary frozen
unit phases. The result has no dependence on those phases. -/
theorem integral_wordFourier_line_sq {A : Type*} [Fintype A] [DecidableEq A]
    (u : A → ℕ) (hu : ∀ a, 0 < u a) (c : A → ℂ) (hc : ∀ a, ‖c a‖ = 1)
    (w : List A) (j : A) :
    (∫ t : FrequencyCircle,
      ‖wordFourier (fun a => c a * fourier (u a : ℤ) t) w j‖ ^ 2
      ∂circleHaar) = (w.count j : ℝ) := by
  apply integral_norm_wordFourier_sq
  · intro a
    exact continuous_const.mul (fourier (u a : ℤ)).continuous
  · intro t a
    simp only [norm_mul, hc, fourier_apply, Circle.norm_coe, mul_one]
  · exact integral_wordCharacter_line u hu c

/-- Paper: e:parseval. The square of the unnormalized Frobenius norm is
the actual sum of the squared entry norms. -/
theorem frobeniusNorm_sq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    frobeniusNorm M ^ 2 = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  unfold frobeniusNorm
  exact Real.sq_sqrt (Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

/-- Paper: e:parseval. The exact full-torus second moment of the original
Fourier cocycle is the total length of the iterated substitution words. -/
theorem integral_additiveFourierProduct_frobenius_sq {d : ℕ}
    (σ : Substitution (Fin d)) (n : ℕ) :
    (∫ z, frobeniusNorm (additiveFourierProduct σ n z) ^ 2
      ∂letterTorusHaar d) = ∑ i : Fin d, ((iterateSubstitution σ n i).length : ℝ) := by
  have hint (i j : Fin d) : Integrable
      (fun z => ‖wordFourier (fun a => fourier 1 (z a))
        (iterateSubstitution σ n i) j‖ ^ 2) (letterTorusHaar d) :=
    ((continuous_wordFourier (fun (z : Fin d → FrequencyCircle) a => fourier 1 (z a))
      (fun a => (fourier 1).continuous.comp (continuous_apply a))
      (iterateSubstitution σ n i) j).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  simp_rw [frobeniusNorm_sq, additiveFourierProduct, fourierMatrix]
  rw [integral_finsetSum _ (fun i _ => integrable_finset_sum _ (fun j _ => hint i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hint i j)]
  simp_rw [integral_wordFourier_torus_sq]
  exact sum_letter_counts _

/-- Paper: eq:main-binary-line. Evaluation of the first character
on a positive integral multiple is the original integral character. -/
theorem fourier_one_nsmul (n : ℕ) (t : FrequencyCircle) :
    fourier 1 (n • t) = fourier (n : ℤ) t := by
  simp only [fourier_apply, one_zsmul, natCast_zsmul]

/-- Paper: e:parseval and eq:main-binary-line. The unnormalized
Frobenius second moment is exact on every positive integral line with
arbitrary fixed unit factors. -/
theorem integral_fourierMatrix_line_frobenius_sq {d : ℕ}
    (σ : Substitution (Fin d)) (u : Fin d → ℕ) (hu : ∀ a, 0 < u a)
    (c : Fin d → ℂ) (hc : ∀ a, ‖c a‖ = 1) :
    (∫ t : FrequencyCircle,
      frobeniusNorm (fourierMatrix σ (fun a => c a * fourier (u a : ℤ) t)) ^ 2
      ∂circleHaar) = ∑ i : Fin d, ((σ i).length : ℝ) := by
  have hint (i j : Fin d) : Integrable
      (fun t : FrequencyCircle =>
        ‖wordFourier (fun a => c a * fourier (u a : ℤ) t) (σ i) j‖ ^ 2)
      circleHaar :=
    ((continuous_wordFourier (fun (t : FrequencyCircle) a => c a * fourier (u a : ℤ) t)
      (fun a => continuous_const.mul (fourier (u a : ℤ)).continuous)
      (σ i) j).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  simp_rw [frobeniusNorm_sq, fourierMatrix]
  rw [integral_finsetSum _ (fun i _ => integrable_finset_sum _ (fun j _ => hint i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hint i j)]
  simp_rw [integral_wordFourier_line_sq u hu c hc]
  exact sum_letter_counts _

/-- Paper: e:parseval and eq:main-binary-line. This is Parseval on the actual line used in
the final spectral theorem. -/
theorem integral_additiveFourierProduct_line_frobenius_sq {d : ℕ}
    (σ : Substitution (Fin d)) (n : ℕ) (u : Fin d → ℕ) (hu : ∀ a, 0 < u a) :
    (∫ t : FrequencyCircle,
      frobeniusNorm (additiveFourierProduct σ n (fun a => u a • t)) ^ 2
      ∂circleHaar) = ∑ i : Fin d, ((iterateSubstitution σ n i).length : ℝ) := by
  simp only [additiveFourierProduct, fourier_one_nsmul]
  simpa only [one_mul] using
    integral_fourierMatrix_line_frobenius_sq (iterateSubstitution σ n) u hu
      (fun _ => 1) (fun _ => norm_one)

end GelfondSarnak.Spectral
