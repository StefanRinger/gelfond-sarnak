import GelfondSarnak.Spectral.FourierParseval
import Mathlib.Tactic.Linarith

/-!
# Perron normalization of the exact Parseval identity

The growth estimate is proved directly for actual substituted words from
the given positive right eigenvector. The same constant controls the full
torus, every positive integral line, and every frozen unit-phase fibre.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Paper: e:parseval. A word's length measured by a real letter column. -/
def weightedWordLength (v : A → ℝ) : List A → ℝ
  | [] => 0
  | a :: w => v a + weightedWordLength v w

/-- Paper: e:parseval. The weighted length is the actual count row paired
with the letter column. -/
theorem weightedWordLength_eq_count_sum (v : A → ℝ) (w : List A) :
    weightedWordLength v w = ∑ j : A, (w.count j : ℝ) * v j := by
  induction w with
  | nil => simp [weightedWordLength]
  | cons a w ih =>
      have hcount (j : A) : ((a :: w).count j : ℝ) * v j =
          (if j = a then v a else 0) + (w.count j : ℝ) * v j := by
        by_cases hja : j = a
        · subst j
          simp [List.count_cons, Nat.cast_add, add_mul, add_comm]
        · simp [List.count_cons, hja, Ne.symm hja]
      simp only [weightedWordLength, ih]
      simp_rw [hcount, Finset.sum_add_distrib]
      simp

/-- Paper: e:parseval. Concatenation adds the original weighted lengths. -/
theorem weightedWordLength_append (v : A → ℝ) (u w : List A) :
    weightedWordLength v (u ++ w) = weightedWordLength v u + weightedWordLength v w := by
  induction u with
  | nil => simp [weightedWordLength]
  | cons a u ih => simp [weightedWordLength, ih, add_assoc]

/-- Paper: e:parseval. A common scalar on every letter weight factors out
of the exact word length. -/
theorem weightedWordLength_smul (v : A → ℝ) (c : ℝ) (w : List A) :
    weightedWordLength (fun a => c * v a) w = c * weightedWordLength v w := by
  induction w with
  | nil => simp [weightedWordLength]
  | cons a w ih => simp [weightedWordLength, ih, mul_add]

/-- Paper: e:parseval. Weighted length after a substitution is obtained
by assigning each original letter its actual image length. -/
theorem weightedWordLength_substitute (v : A → ℝ) (σ : Substitution A) (w : List A) :
    weightedWordLength v (substitute σ w) =
      weightedWordLength (fun a => weightedWordLength v (σ a)) w := by
  induction w with
  | nil => simp [substitute, weightedWordLength]
  | cons a w ih =>
      simp only [substitute, List.flatMap_cons, weightedWordLength_append, weightedWordLength]
      exact congrArg (weightedWordLength v (σ a) + ·) ih

/-- Paper: e:parseval. The Perron eigenvector gives the exact weighted
length of every iterated image word. -/
theorem weightedWordLength_iterate {d : ℕ} (σ : Substitution (Fin d))
    (θ : ℝ) (v : Fin d → ℝ)
    (heigen : (fun i j => (incidenceMatrix σ i j : ℝ)) *ᵥ v = θ • v)
    (n : ℕ) (i : Fin d) :
    weightedWordLength v (iterateSubstitution σ n i) = θ ^ n * v i := by
  have hstep (i : Fin d) : weightedWordLength v (σ i) = θ * v i := by
    rw [weightedWordLength_eq_count_sum]
    exact congrFun heigen i
  induction n generalizing i with
  | zero => simp [weightedWordLength]
  | succ n ih =>
      change weightedWordLength v
        (substitute (iterateSubstitution σ n) (σ i)) = _
      rw [weightedWordLength_substitute]
      have heq : (fun a => weightedWordLength v (iterateSubstitution σ n a)) =
          fun a => θ ^ n * v a := funext ih
      rw [heq, weightedWordLength_smul, hstep, pow_succ]
      ring

/-- Paper: e:parseval. Reciprocal positive letter weights supply a concrete
comparison constant; no minimum or choice of a positive minimum is hidden. -/
theorem reciprocal_weight_sum_mul_ge_one (v : A → ℝ) (hv : ∀ a, 0 < v a) (a : A) :
    1 ≤ (∑ j : A, (v j)⁻¹) * v a := by
  have hsingle : (v a)⁻¹ ≤ ∑ j : A, (v j)⁻¹ :=
    Finset.single_le_sum (fun j _ => inv_nonneg.mpr (hv j).le) (Finset.mem_univ a)
  calc
    1 = (v a)⁻¹ * v a := (inv_mul_cancel₀ (hv a).ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hsingle (hv a).le

/-- Paper: e:parseval. Every actual word length is bounded by the same
explicit multiple of its positive weighted length. -/
theorem wordLength_le_weightedWordLength (v : A → ℝ) (hv : ∀ a, 0 < v a) (w : List A) :
    (w.length : ℝ) ≤ (∑ j : A, (v j)⁻¹) * weightedWordLength v w := by
  induction w with
  | nil => simp [weightedWordLength]
  | cons a w ih =>
      have ha := reciprocal_weight_sum_mul_ge_one v hv a
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, weightedWordLength]
      nlinarith

/-- Paper: e:parseval. The total length of every level of substitution
is bounded by the positive Perron root to that level, with an explicit
constant from the original positive eigenvector. -/
theorem total_iterateWordLength_le_perron {d : ℕ} (σ : Substitution (Fin d))
    (θ : ℝ) (v : Fin d → ℝ) (hv : ∀ a, 0 < v a)
    (heigen : (fun i j => (incidenceMatrix σ i j : ℝ)) *ᵥ v = θ • v) (n : ℕ) :
    (∑ i : Fin d, ((iterateSubstitution σ n i).length : ℝ)) ≤
      ((∑ j : Fin d, (v j)⁻¹) * (∑ i : Fin d, v i)) * θ ^ n := by
  calc
    _ ≤ ∑ i : Fin d, (∑ j : Fin d, (v j)⁻¹) *
        weightedWordLength v (iterateSubstitution σ n i) :=
      Finset.sum_le_sum (fun i _ => wordLength_le_weightedWordLength v hv _)
    _ = _ := by
      simp_rw [weightedWordLength_iterate σ θ v heigen]
      rw [← Finset.mul_sum]
      rw [← Finset.mul_sum]
      ring

/-- Paper: e:parseval. The full-torus second moment, every positive
integral-line second moment, and every frozen unit-phase second moment
have one common Perron bound. This theorem uses only the actual positive
Perron data and makes no GRH, spectral-gap, or periodic-test assumption. -/
theorem perron_fourier_second_moments {d : ℕ}
    (σ : Substitution (Fin d)) (θ : ℝ) (hPerron : IsPositivePerronValue σ θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (∫ z, frobeniusNorm (additiveFourierProduct σ n z) ^ 2
        ∂letterTorusHaar d) ≤ C * θ ^ n ∧
      (∀ u : Fin d → ℕ, (∀ a, 0 < u a) →
        (∫ t : FrequencyCircle,
          frobeniusNorm (additiveFourierProduct σ n (fun a => u a • t)) ^ 2
          ∂circleHaar) ≤ C * θ ^ n) ∧
      (∀ (u : Fin d → ℕ), (∀ a, 0 < u a) →
        ∀ (c : Fin d → ℂ), (∀ a, ‖c a‖ = 1) →
          (∫ t : FrequencyCircle,
            frobeniusNorm (fourierMatrix (iterateSubstitution σ n)
              (fun a => c a * fourier (u a : ℤ) t)) ^ 2
            ∂circleHaar) ≤ C * θ ^ n) := by
  obtain ⟨_, v, hv, heigen⟩ := hPerron
  refine ⟨((∑ j : Fin d, (v j)⁻¹) * (∑ i : Fin d, v i)), ?_, ?_⟩
  · exact mul_nonneg (Finset.sum_nonneg (fun j _ => inv_nonneg.mpr (hv j).le))
      (Finset.sum_nonneg (fun i _ => (hv i).le))
  · intro n
    have hbound := total_iterateWordLength_le_perron σ θ v hv heigen n
    refine ⟨?_, ?_, ?_⟩
    · rwa [integral_additiveFourierProduct_frobenius_sq]
    · intro u hu
      rwa [integral_additiveFourierProduct_line_frobenius_sq σ n u hu]
    · intro u hu c hc
      rwa [integral_fourierMatrix_line_frobenius_sq (iterateSubstitution σ n) u hu c hc]

/-- Paper: eq:main-binary-determinant and e:scalar. The genuine weighted determinant
second moments on the full torus and on all fixed positive integral lines
have one Perron bound, uniform in every frozen unit letter factor. This is
the second-moment hypothesis for scalar strictness, not strictness itself. -/
theorem perron_binary_weightedDeterminant_moments
    (σ : Substitution (Fin 2)) (θ : ℝ) (hPerron : IsPositivePerronValue σ θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (∫ z, ‖(1 - fourier 1 (z 1)) * (additiveFourierProduct σ n z).det‖ ^ 2
        ∂letterTorusHaar 2) ≤ C * θ ^ n ∧
      (∀ (u : Fin 2 → ℕ), (∀ a, 0 < u a) →
        ∀ (c : Fin 2 → ℂ), (∀ a, ‖c a‖ = 1) →
          (∫ t : FrequencyCircle,
            ‖(1 - c 1 * fourier (u 1 : ℤ) t) *
              (fourierMatrix (iterateSubstitution σ n)
                (fun a => c a * fourier (u a : ℤ) t)).det‖ ^ 2
            ∂circleHaar) ≤ C * θ ^ n) := by
  obtain ⟨_, v, hv, heigen⟩ := hPerron
  let C₀ : ℝ := (∑ j : Fin 2, (v j)⁻¹) * (∑ i : Fin 2, v i)
  have hC₀ : 0 ≤ C₀ :=
    mul_nonneg (Finset.sum_nonneg (fun j _ => inv_nonneg.mpr (hv j).le))
      (Finset.sum_nonneg (fun i _ => (hv i).le))
  refine ⟨4 * C₀, mul_nonneg (by norm_num) hC₀, ?_⟩
  intro n
  have hlength : 4 * (∑ i : Fin 2, ((iterateSubstitution σ n i).length : ℝ)) ≤
      (4 * C₀) * θ ^ n := by
    have h := mul_le_mul_of_nonneg_left
      (total_iterateWordLength_le_perron σ θ v hv heigen n) (show (0 : ℝ) ≤ 4 by norm_num)
    simpa only [C₀, mul_assoc] using h
  constructor
  · have hmoment := integral_binary_weightedDeterminant_bound
      (letterTorusHaar 2) (fun z i => fourier 1 (z i))
      (fun i => (fourier 1).continuous.comp (continuous_apply i))
      (fun z i => Circle.norm_coe _) integral_wordCharacter_torus
      (iterateSubstitution σ n)
    exact hmoment.trans hlength
  · intro u hu c hc
    have hmoment := integral_binary_weightedDeterminant_bound circleHaar
      (fun t a => c a * fourier (u a : ℤ) t)
      (fun a => continuous_const.mul (fourier (u a : ℤ)).continuous)
      (fun t a => by simp only [norm_mul, hc, fourier_apply, Circle.norm_coe, mul_one])
      (integral_wordCharacter_line u hu c) (iterateSubstitution σ n)
    exact hmoment.trans hlength

end GelfondSarnak.Spectral
