import GelfondSarnak.Spectral.CocycleIdentities
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith

/-!
# Parseval for actual word prefixes

The recursive proof keeps the positions of the original word. Positivity of
frequencies is used only through the vanishing integral of every nonempty
word character. The full-torus and positive-line instances are separate.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators ComplexConjugate

variable {A X : Type*} [Fintype A] [DecidableEq A]
variable [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Paper: eq:main-cocycle. Actual word characters depend continuously on
continuous letter phases. -/
theorem continuous_wordCharacter (phase : X → A → ℂ)
    (hphase : ∀ a, Continuous (fun x => phase x a)) (w : List A) :
    Continuous (fun x => wordCharacter (phase x) w) := by
  induction w with
  | nil => exact continuous_const
  | cons a w ih => exact (hphase a).mul ih

/-- Paper: eq:main-cocycle. The original prefix sum is continuous, including
empty words and letters that do not occur. -/
theorem continuous_wordFourier (phase : X → A → ℂ)
    (hphase : ∀ a, Continuous (fun x => phase x a)) (w : List A) (j : A) :
    Continuous (fun x => wordFourier (phase x) w j) := by
  induction w with
  | nil => exact continuous_const
  | cons a w ih => exact continuous_const.add ((hphase a).mul ih)

/-- Paper: e:parseval. Multiplying an actual prefix sum by any nonempty
word character still has zero integral. This is the cross term needed in
the recursive Parseval proof. -/
theorem integral_wordCharacter_mul_wordFourier_zero
    (μ : Measure X) [IsFiniteMeasure μ] (phase : X → A → ℂ)
    (hphase : ∀ a, Continuous (fun x => phase x a))
    (hzero : ∀ u : List A, u ≠ [] →
      (∫ x, wordCharacter (phase x) u ∂μ) = 0)
    (u : List A) (hu : u ≠ []) (w : List A) (j : A) :
    (∫ x, wordCharacter (phase x) u * wordFourier (phase x) w j ∂μ) = 0 := by
  induction w generalizing u with
  | nil => simp [wordFourier]
  | cons a w ih =>
      have hfirst : Integrable
          (fun x => wordCharacter (phase x) u * (if a = j then 1 else 0)) μ :=
        ((continuous_wordCharacter phase hphase u).mul continuous_const)
          |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hsecond : Integrable
          (fun x => wordCharacter (phase x) (u ++ [a]) * wordFourier (phase x) w j) μ :=
        ((continuous_wordCharacter phase hphase (u ++ [a])).mul
          (continuous_wordFourier phase hphase w j)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      have hexpand (x : X) :
          wordCharacter (phase x) u * wordFourier (phase x) (a :: w) j =
            wordCharacter (phase x) u * (if a = j then 1 else 0) +
              wordCharacter (phase x) (u ++ [a]) * wordFourier (phase x) w j := by
        simp only [wordFourier, wordCharacter_append, wordCharacter, mul_one]
        ring
      simp_rw [hexpand]
      rw [integral_add hfirst hsecond, integral_mul_const, hzero u hu,
        ih (u ++ [a]) (by simp), zero_mul, zero_add]

/-- Paper: e:parseval. A word's exact complex second moment is its actual letter count. -/
theorem integral_wordFourier_mul_conj
    (μ : Measure X) [IsProbabilityMeasure μ] (phase : X → A → ℂ)
    (hphase : ∀ a, Continuous (fun x => phase x a))
    (hunit : ∀ x a, ‖phase x a‖ = 1)
    (hzero : ∀ u : List A, u ≠ [] →
      (∫ x, wordCharacter (phase x) u ∂μ) = 0)
    (w : List A) (j : A) :
    (∫ x, wordFourier (phase x) w j * conj (wordFourier (phase x) w j) ∂μ) =
      (w.count j : ℂ) := by
  induction w with
  | nil => simp [wordFourier]
  | cons a w ih =>
      let F : X → ℂ := fun x => wordFourier (phase x) w j
      let G : X → ℂ := fun x => phase x a * F x
      have hF : Continuous F := continuous_wordFourier phase hphase w j
      have hG : Continuous G := (hphase a).mul hF
      have hiG : Integrable G μ :=
        hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hiGconj : Integrable (fun x => conj (G x)) μ :=
        (Complex.continuous_conj.comp hG).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hiF : Integrable (fun x => F x * conj (F x)) μ :=
        (hF.mul (Complex.continuous_conj.comp hF)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hGzero : (∫ x, G x ∂μ) = 0 := by
        simpa [G, F, wordCharacter] using
          integral_wordCharacter_mul_wordFourier_zero μ phase hphase hzero
            [a] (by simp) w j
      have hGconjzero : (∫ x, conj (G x) ∂μ) = 0 := by
        rw [integral_conj, hGzero, map_zero]
      have hletter (x : X) : phase x a * conj (phase x a) = 1 := by
        rw [Complex.mul_conj', hunit]
        norm_num
      by_cases haj : a = j
      · have hexpand (x : X) :
            wordFourier (phase x) (a :: w) j *
                conj (wordFourier (phase x) (a :: w) j) =
              ((1 + G x) + conj (G x)) + F x * conj (F x) := by
          simp only [wordFourier, if_pos haj, map_add, map_one, map_mul, G, F]
          have := hletter x
          calc
            _ = 1 + phase x a * wordFourier (phase x) w j +
                conj (phase x a * wordFourier (phase x) w j) +
                (phase x a * conj (phase x a)) *
                  (wordFourier (phase x) w j * conj (wordFourier (phase x) w j)) := by
              simp only [map_mul]
              ring
            _ = _ := by rw [hletter]; simp only [map_mul]; ring
        have hi1G : Integrable (fun x => (1 : ℂ) + G x) μ :=
          (integrable_const 1).add hiG
        have hi1GG : Integrable (fun x => ((1 : ℂ) + G x) + conj (G x)) μ :=
          hi1G.add hiGconj
        simp_rw [hexpand]
        rw [integral_add hi1GG hiF,
          integral_add hi1G hiGconj,
          integral_add (integrable_const 1) hiG, hGzero, hGconjzero]
        change (∫ _ : X, (1 : ℂ) ∂μ) + 0 + 0 +
          (∫ x, wordFourier (phase x) w j * conj (wordFourier (phase x) w j) ∂μ) = _
        rw [ih]
        simp [List.count_cons, haj, Nat.cast_add, add_comm]
      · have hexpand (x : X) :
            wordFourier (phase x) (a :: w) j *
                conj (wordFourier (phase x) (a :: w) j) = F x * conj (F x) := by
          simp only [wordFourier, if_neg haj, zero_add, map_mul, F]
          calc
            _ = (phase x a * conj (phase x a)) *
                (wordFourier (phase x) w j * conj (wordFourier (phase x) w j)) := by ring
            _ = _ := by rw [hletter, one_mul]
        simp_rw [hexpand]
        change (∫ x, wordFourier (phase x) w j * conj (wordFourier (phase x) w j) ∂μ) = _
        rw [ih]
        simp [List.count_cons, haj, Ne.symm haj]

/-- Paper: e:parseval. Real Parseval identity for the original prefix sum;
the right side is the letter count, without a Perron normalization. -/
theorem integral_norm_wordFourier_sq
    (μ : Measure X) [IsProbabilityMeasure μ] (phase : X → A → ℂ)
    (hphase : ∀ a, Continuous (fun x => phase x a))
    (hunit : ∀ x a, ‖phase x a‖ = 1)
    (hzero : ∀ u : List A, u ≠ [] →
      (∫ x, wordCharacter (phase x) u ∂μ) = 0)
    (w : List A) (j : A) :
    (∫ x, ‖wordFourier (phase x) w j‖ ^ 2 ∂μ) = (w.count j : ℝ) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simpa only [Complex.mul_conj', Complex.ofReal_pow, Complex.ofReal_natCast] using
    integral_wordFourier_mul_conj μ phase hphase hunit hzero w j

/-- Paper: eq:main-binary-determinant. The squared norm of a difference has the
uniform two-summand bound used for the weighted determinant moment. -/
theorem norm_sub_sq_le_two (x y : ℂ) :
    ‖x - y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h := pow_le_pow_left₀ (norm_nonneg (x - y)) (norm_sub_le x y) 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

/-- Paper: eq:main-binary-determinant. Two original word prefix sums have a second
moment controlled by their actual letter counts. -/
theorem integral_norm_wordFourier_sub_sq
    (μ : Measure X) [IsProbabilityMeasure μ] (phase : X → A → ℂ)
    (hphase : ∀ a, Continuous (fun x => phase x a))
    (hunit : ∀ x a, ‖phase x a‖ = 1)
    (hzero : ∀ u : List A, u ≠ [] →
      (∫ x, wordCharacter (phase x) u ∂μ) = 0)
    (u w : List A) (j : A) :
    (∫ x, ‖wordFourier (phase x) u j - wordFourier (phase x) w j‖ ^ 2 ∂μ) ≤
      2 * ((u.count j : ℝ) + (w.count j : ℝ)) := by
  have hcu := continuous_wordFourier phase hphase u j
  have hcw := continuous_wordFourier phase hphase w j
  have hiu : Integrable (fun x => ‖wordFourier (phase x) u j‖ ^ 2) μ :=
    (hcu.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hiw : Integrable (fun x => ‖wordFourier (phase x) w j‖ ^ 2) μ :=
    (hcw.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∫ x, 2 * (‖wordFourier (phase x) u j‖ ^ 2 +
        ‖wordFourier (phase x) w j‖ ^ 2) ∂μ :=
      integral_mono
        (((hcu.sub hcw).norm.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((hiu.add hiw).const_mul 2)
        (fun x => norm_sub_sq_le_two _ _)
    _ = _ := by
      rw [integral_const_mul, integral_add hiu hiw,
        integral_norm_wordFourier_sq μ phase hphase hunit hzero,
        integral_norm_wordFourier_sq μ phase hphase hunit hzero]

/-- Paper: eq:main-binary-determinant and e:scalar. The original binary determinant
has the required weighted second-moment bound. The weight remains the
literal factor at the second letter; it is not divided away at its zeros. -/
theorem integral_binary_weightedDeterminant_bound
    (μ : Measure X) [IsProbabilityMeasure μ] (phase : X → Fin 2 → ℂ)
    (hphase : ∀ a, Continuous (fun x => phase x a))
    (hunit : ∀ x a, ‖phase x a‖ = 1)
    (hzero : ∀ u : List (Fin 2), u ≠ [] →
      (∫ x, wordCharacter (phase x) u ∂μ) = 0)
    (σ : Substitution (Fin 2)) :
    (∫ x, ‖(1 - phase x 1) * (fourierMatrix σ (phase x)).det‖ ^ 2 ∂μ) ≤
      4 * (∑ i : Fin 2, ((σ i).length : ℝ)) := by
  simp_rw [binary_fourierDeterminant_identity]
  have hmoment := integral_norm_wordFourier_sub_sq μ phase hphase hunit hzero
    (σ 0 ++ σ 1) (σ 1 ++ σ 0) 0
  have hcount (i : Fin 2) : ((σ i).count 0 : ℝ) ≤ ((σ i).length : ℝ) := by
    rw [← sum_letter_counts]
    exact Finset.single_le_sum
      (fun (j : Fin 2) _ => Nat.cast_nonneg ((σ i).count j))
      (Finset.mem_univ (0 : Fin 2))
  have hzeroCount := hcount 0
  have honeCount := hcount 1
  simp only [List.count_append, Nat.cast_add, Fin.sum_univ_two] at hmoment ⊢
  linarith

end GelfondSarnak.Spectral
