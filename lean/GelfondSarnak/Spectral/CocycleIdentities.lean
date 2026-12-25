import GelfondSarnak.Spectral.FourierAlgebra
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Exact substitution cocycles

The identities below retain the count-row and descending-product conventions.
In particular, the determinant identity is proved from the original words.
-/

set_option autoImplicit false

namespace GelfondSarnak.Spectral

open scoped BigOperators Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]
variable {R : Type*} [CommRing R]

/-- Paper: e:conventions. Nested substitutions compose in the actual order
of their concatenated image words. -/
theorem substitute_substitute (σ τ : Substitution A) (w : List A) :
    substitute σ (substitute τ w) =
      substitute (fun i => substitute σ (τ i)) w := by
  induction w with
  | nil => simp [substitute]
  | cons a w ih =>
      simp only [substitute] at ih ⊢
      simp [List.flatMap_append, ih]

/-- Paper: e:conventions. Substitution iterates form the word-composition
semigroup, including zero and empty image words. -/
theorem iterateSubstitution_add (σ : Substitution A) (m n : ℕ) (i : A) :
    iterateSubstitution σ (m + n) i =
      substitute (iterateSubstitution σ m) (iterateSubstitution σ n i) := by
  induction n generalizing i with
  | zero => simp [substitute]
  | succ n ih =>
      simp only [Nat.add_succ, iterateSubstitution_succ]
      change (σ i).flatMap (iterateSubstitution σ (m + n)) =
        substitute (iterateSubstitution σ m)
          (substitute (iterateSubstitution σ n) (σ i))
      rw [substitute_substitute]
      simp only [substitute]
      congr 1
      funext a
      exact ih a

/-- Paper: e:conventions. The first substitution iterate is exactly the
original map on letters. -/
@[simp] theorem iterateSubstitution_one (σ : Substitution A) :
    iterateSubstitution σ 1 = σ := by
  funext i
  simp [iterateSubstitution, substitute]

/-- Paper: eq:main-cocycle. The zeroth multiplicative incidence action is the identity. -/
@[simp] theorem phaseMap_iterate_zero (σ : Substitution A) (z : A → R) :
    phaseMap (iterateSubstitution σ 0) z = z := by
  funext i
  simp [phaseMap, wordCharacter]

/-- Paper: eq:main-cocycle. Iterated substitution acts by iterating the original
incidence action; this is derived from the word definition. -/
theorem phaseMap_iterate_succ (σ : Substitution A) (z : A → R) (n : ℕ) :
    phaseMap (iterateSubstitution σ (n + 1)) z =
      phaseMap σ (phaseMap (iterateSubstitution σ n) z) := by
  funext i
  exact wordCharacter_substitute (iterateSubstitution σ n) z (σ i)

/-- Paper: eq:main-cocycle. The transformed character is the actual dynamical
iterate, with no cocycle identity assumed. -/
theorem phaseMap_iterate (σ : Substitution A) (z : A → R) (n : ℕ) :
    phaseMap (iterateSubstitution σ n) z = (phaseMap σ)^[n] z := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [phaseMap_iterate_succ, ih, Function.iterate_succ_apply']

/-- Paper: eq:main-cocycle. The Fourier matrix of an iterated word has precisely
the descending cocycle recurrence over the original phase map. -/
theorem fourierMatrix_cocycle_succ (σ : Substitution A) (z : A → R) (n : ℕ) :
    fourierMatrix (iterateSubstitution σ (n + 1)) z =
      fourierMatrix σ ((phaseMap σ)^[n] z) *
        fourierMatrix (iterateSubstitution σ n) z := by
  rw [fourierMatrix_iterate_succ, phaseMap_iterate]

/-- Paper: eq:main-cocycle. Exact splitting at an arbitrary actual level; the
left block is evaluated after the lower block's incidence action. -/
theorem fourierMatrix_cocycle_add (σ : Substitution A) (z : A → R) (m n : ℕ) :
    fourierMatrix (iterateSubstitution σ (m + n)) z =
      fourierMatrix (iterateSubstitution σ n) ((phaseMap σ)^[m] z) *
        fourierMatrix (iterateSubstitution σ m) z := by
  ext i j
  change wordFourier z (iterateSubstitution σ (m + n) i) j = _
  rw [iterateSubstitution_add, wordFourier_substitute, phaseMap_iterate]
  rfl

/-- Paper: eq:main-binary-determinant. The scalar determinant product follows from the
actual Fourier cocycle and uses the original orbit in increasing time. -/
theorem fourierMatrix_iterate_det (σ : Substitution A) (z : A → R) (n : ℕ) :
    (fourierMatrix (iterateSubstitution σ n) z).det =
      ∏ j ∈ Finset.range n, (fourierMatrix σ ((phaseMap σ)^[j] z)).det := by
  induction n with
  | zero => simp [fourierMatrix_iterate_zero]
  | succ n ih =>
      rw [fourierMatrix_cocycle_succ, Matrix.det_mul, ih, Finset.prod_range_succ]
      exact mul_comm _ _

/-- Paper: eq:main-binary-determinant. The weighted determinant is exactly the difference
between the original prefix sums of the two concatenations. -/
theorem binary_fourierDeterminant_identity
    (σ : Substitution (Fin 2)) (z : Fin 2 → R) :
    (1 - z 1) * (fourierMatrix σ z).det =
      wordFourier z (σ 0 ++ σ 1) 0 - wordFourier z (σ 1 ++ σ 0) 0 := by
  have h₀ := wordFourier_telescope z (σ 0)
  have h₁ := wordFourier_telescope z (σ 1)
  simp only [Fin.sum_univ_two] at h₀ h₁
  rw [wordFourier_append, wordFourier_append, Matrix.det_fin_two]
  simp only [fourierMatrix]
  linear_combination
    (wordFourier z (σ 0) 0) * h₁ - (wordFourier z (σ 1) 0) * h₀

/-- Paper: eq:main-binary-determinant. The full determinant identity at every level,
including the unnormalized product and both actual concatenated words. -/
theorem binary_fourierDeterminant_product_identity
    (σ : Substitution (Fin 2)) (z : Fin 2 → R) (n : ℕ) :
    (1 - z 1) *
        (∏ j ∈ Finset.range n, (fourierMatrix σ ((phaseMap σ)^[j] z)).det) =
      wordFourier z (iterateSubstitution σ n 0 ++ iterateSubstitution σ n 1) 0 -
        wordFourier z (iterateSubstitution σ n 1 ++ iterateSubstitution σ n 0) 0 := by
  rw [← fourierMatrix_iterate_det]
  exact binary_fourierDeterminant_identity (iterateSubstitution σ n) z

/-- Paper: e:prefix. The actual character of a word is the monomial
whose exponent vector is its count row. -/
theorem wordCharacter_eq_prod_count (z : A → R) (w : List A) :
    wordCharacter z w = ∏ a : A, z a ^ w.count a := by
  induction w with
  | nil => simp [wordCharacter]
  | cons a w ih =>
      have hfactor (j : A) : z j ^ (a :: w).count j =
          (if j = a then z a else 1) * z j ^ w.count j := by
        by_cases hja : j = a
        · subst j
          simp [List.count_cons, pow_succ, mul_comm]
        · simp [List.count_cons, hja, Ne.symm hja]
      simp only [wordCharacter, ih]
      calc
        z a * (∏ j : A, z j ^ w.count j) =
            (∏ j : A, if j = a then z a else 1) *
              (∏ j : A, z j ^ w.count j) := by simp
        _ = ∏ j : A, (if j = a then z a else 1) * z j ^ w.count j :=
          (Finset.prod_mul_distrib).symm
        _ = _ := Finset.prod_congr rfl (fun j _ => (hfactor j).symm)

/-- Paper: e:parseval. Summing the exact letter counts recovers the
original word length. -/
theorem sum_letter_counts (w : List A) :
    (∑ j : A, (w.count j : ℝ)) = (w.length : ℝ) := by
  induction w with
  | nil => simp
  | cons a w ih =>
      have hcount (j : A) : ((a :: w).count j : ℝ) =
          (if j = a then 1 else 0) + (w.count j : ℝ) := by
        by_cases hja : j = a
        · subst j
          simp [List.count_cons, Nat.cast_add, add_comm]
        · simp [List.count_cons, hja, Ne.symm hja]
      simp_rw [hcount]
      rw [Finset.sum_add_distrib, ih]
      simp [add_comm]

end GelfondSarnak.Spectral
