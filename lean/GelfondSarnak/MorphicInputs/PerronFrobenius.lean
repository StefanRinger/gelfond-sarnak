import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Real.Basic

/-!
# Perron's theorem for positive matrices

Appendix E uses the Perron values of the recurrent components of the incidence matrix
("Its Perron value `Λ`", d:dominant-component; "It contains the simple Perron root `Λ`",
subsection d:returns). After the power normalization of d:erasure every recurrent diagonal
block is strictly positive (in Lean: `recurrent_block_pos` from `OccurrenceClosed`), so the
Perron theorem for positive matrices suffices. Mathlib defines irreducible and primitive nonnegative
matrices (`Mathlib/LinearAlgebra/Matrix/Irreducible/Defs.lean`) but does not contain the
Perron–Frobenius theorem. It is stated here as a proposition, and
`PerronPositiveProof.lean` proves it (`perronPositive_holds`).

Sources: O. Perron, *Zur Theorie der Matrices*, Math. Ann. 64 (1907), 248–263;
E. Seneta, *Non-negative Matrices and Markov Chains*, revised printing, Springer 2006,
Theorem 1.1 (a) (a real positive eigenvalue `r`), (b) (strictly positive left and right
eigenvectors, unique to constant multiples), (e) (`r` is a simple root of the characteristic
equation); stated there for primitive matrices, and a positive matrix is primitive.
-/

set_option autoImplicit false

namespace GelfondSarnak.MorphicInputs

open Matrix Polynomial

/-- Statement, proved as `perronPositive_holds` in `MorphicInputs/PerronPositiveProof.lean`
(Perron's theorem; sources in the module docstring). A square matrix with strictly positive
real entries has an eigenvalue `Λ > 0` with strictly positive right and left eigenvectors; the
right (left) eigenvectors for `Λ` are the multiples of the positive one; `Λ` is a simple root
of the characteristic polynomial. -/
def PerronPositive : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (A : Matrix ι ι ℝ),
    (∀ i j, 0 < A i j) →
    ∃ Λ : ℝ, 0 < Λ ∧
      (∃ r : ι → ℝ, (∀ i, 0 < r i) ∧ A *ᵥ r = Λ • r ∧
        ∀ v : ι → ℝ, A *ᵥ v = Λ • v → ∃ c : ℝ, v = c • r) ∧
      (∃ ℓ : ι → ℝ, (∀ i, 0 < ℓ i) ∧ ℓ ᵥ* A = Λ • ℓ ∧
        ∀ v : ι → ℝ, v ᵥ* A = Λ • v → ∃ c : ℝ, v = c • ℓ) ∧
      A.charpoly.rootMultiplicity Λ = 1

end GelfondSarnak.MorphicInputs
