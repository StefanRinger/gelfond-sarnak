import GelfondSarnak.Spectral.Substitution
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace GelfondSarnak.Spectral

open scoped BigOperators Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]
variable {R : Type*} [CommRing R]

/-- Paper: eq:main-cocycle. Multiplicative character of a finite word. -/
def wordCharacter (z : A → R) : List A → R
  | [] => 1
  | a :: w => z a * wordCharacter z w

/-- Paper: eq:main-cocycle. Prefix character sum at occurrences of a letter. -/
def wordFourier (z : A → R) : List A → A → R
  | [], _ => 0
  | a :: w, j => (if a = j then 1 else 0) + z a * wordFourier z w j

/-- Paper: eq:main-cocycle. The Fourier matrix in multiplicative coordinates. -/
def fourierMatrix (σ : Substitution A) (z : A → R) : Matrix A A R :=
  fun i j => wordFourier z (σ i) j

/-- Paper: eq:main-cocycle. The incidence action in multiplicative coordinates. -/
def phaseMap (σ : Substitution A) (z : A → R) : A → R :=
  fun i => wordCharacter z (σ i)

/-- Paper: eq:main-cocycle. Concatenation multiplies word characters. -/
@[simp] theorem wordCharacter_append (z : A → R) (u v : List A) :
    wordCharacter z (u ++ v) = wordCharacter z u * wordCharacter z v := by
  induction u with
  | nil => simp [wordCharacter]
  | cons a u ih => simp [wordCharacter, ih, mul_assoc]

/-- Paper: eq:main-binary-determinant. Concatenation splits a prefix sum at its actual cut. -/
theorem wordFourier_append (z : A → R) (u v : List A) (j : A) :
    wordFourier z (u ++ v) j =
      wordFourier z u j + wordCharacter z u * wordFourier z v j := by
  induction u with
  | nil => simp [wordFourier, wordCharacter]
  | cons a u ih =>
      simp only [List.cons_append, wordFourier, wordCharacter, ih]
      ring

/-- Paper: eq:main-cocycle. A substituted word evaluates at the transformed character. -/
theorem wordCharacter_substitute (σ : Substitution A) (z : A → R) (w : List A) :
    wordCharacter z (substitute σ w) = wordCharacter (phaseMap σ z) w := by
  induction w with
  | nil => simp [substitute, wordCharacter]
  | cons a w ih =>
      simp [substitute, wordCharacter, phaseMap, ← ih]

/-- Paper: eq:main-cocycle. Prefix sums under substitution are actual matrix products. -/
theorem wordFourier_substitute (σ : Substitution A) (z : A → R)
    (w : List A) (k : A) :
    wordFourier z (substitute σ w) k =
      ∑ j : A, wordFourier (phaseMap σ z) w j * wordFourier z (σ j) k := by
  induction w with
  | nil => simp [substitute, wordFourier]
  | cons a w ih =>
      simp only [substitute, List.flatMap_cons, wordFourier_append]
      rw [show w.flatMap σ = substitute σ w from rfl, ih]
      simp only [wordFourier, add_mul, Finset.sum_add_distrib]
      simp [phaseMap, mul_assoc, ← Finset.mul_sum]

/-- Paper: eq:main-cocycle. The zero-length Fourier product is the identity matrix. -/
theorem fourierMatrix_iterate_zero (σ : Substitution A) (z : A → R) :
    fourierMatrix (iterateSubstitution σ 0) z = 1 := by
  ext i j
  simp [fourierMatrix, wordFourier, Matrix.one_apply]

/-- Paper: eq:main-cocycle. The precise descending product convention for one more level. -/
theorem fourierMatrix_iterate_succ (σ : Substitution A) (z : A → R) (n : ℕ) :
    fourierMatrix (iterateSubstitution σ (n + 1)) z =
      fourierMatrix σ (phaseMap (iterateSubstitution σ n) z) *
        fourierMatrix (iterateSubstitution σ n) z := by
  ext i j
  exact wordFourier_substitute (iterateSubstitution σ n) z (σ i) j

/-- Paper: e:pisot-witness and eq:main-binary-determinant. Telescoping the actual successive
prefixes gives the invariant character section. -/
theorem wordFourier_telescope (z : A → R) (w : List A) :
    ∑ j : A, wordFourier z w j * (1 - z j) = 1 - wordCharacter z w := by
  induction w with
  | nil => simp [wordFourier, wordCharacter]
  | cons a w ih =>
      simp only [wordFourier, add_mul, Finset.sum_add_distrib]
      simp only [mul_assoc, ← Finset.mul_sum]
      rw [ih]
      simp [wordCharacter]
      ring

/-- Paper: e:pisot-witness and eq:main-binary-determinant. The invariant section is obtained
from the word definitions, without an additional cocycle assumption. -/
theorem fourierMatrix_invariantSection (σ : Substitution A) (z : A → R) :
    fourierMatrix σ z *ᵥ (fun j => 1 - z j) = fun i => 1 - phaseMap σ z i := by
  funext i
  exact wordFourier_telescope z (σ i)

end GelfondSarnak.Spectral
