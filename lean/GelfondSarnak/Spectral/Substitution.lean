import Mathlib.Data.Matrix.Basic
import Mathlib.Data.List.Count
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false

namespace GelfondSarnak.Spectral

open scoped BigOperators

/-- Paper: e:conventions. A substitution is specified by its finite image words. -/
abbrev Substitution (A : Type*) := A → List A

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Paper: e:conventions. Incidence matrices use count rows. -/
def incidenceMatrix (σ : Substitution A) : Matrix A A ℕ :=
  fun i j => (σ i).count j

/-- Paper: e:conventions. Positivity of one positive power is the primitivity
condition for the count-row incidence matrix. -/
def IsPrimitive (σ : Substitution A) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∀ i j, 0 < (incidenceMatrix σ ^ n) i j

/-- Paper: e:conventions. Apply a substitution to a finite word. -/
def substitute (σ : Substitution A) (w : List A) : List A := w.flatMap σ

/-- Paper: e:conventions. Iteration retains the original alphabet and words. -/
def iterateSubstitution (σ : Substitution A) : ℕ → Substitution A
  | 0 => fun i => [i]
  | n + 1 => fun i => substitute (iterateSubstitution σ n) (σ i)

/-- Paper: e:conventions. The zeroth iterate fixes each letter. -/
@[simp] theorem iterateSubstitution_zero (σ : Substitution A) (i : A) :
    iterateSubstitution σ 0 i = [i] := rfl

/-- Paper: e:conventions. Successor iteration substitutes each image letter. -/
@[simp] theorem iterateSubstitution_succ (σ : Substitution A) (n : ℕ) (i : A) :
    iterateSubstitution σ (n + 1) i =
      (σ i).flatMap (iterateSubstitution σ n) := rfl

/-- Paper: e:conventions. Substitution respects concatenation. -/
@[simp] theorem substitute_append (σ : Substitution A) (u v : List A) :
    substitute σ (u ++ v) = substitute σ u ++ substitute σ v := by
  simp [substitute]

end GelfondSarnak.Spectral
