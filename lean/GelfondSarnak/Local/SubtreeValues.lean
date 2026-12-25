module

public import GelfondSarnak.Parameters.FinalTreeValues

@[expose] public section

/-! # Exact integer subtree values in a finite causal tree -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local

/-- Node i has creation number i+1. Parent zero denotes the external root.
Only later children enter the recursion, so the value is defined by a
finite decreasing recursion without any existence assumption. -/
def subtreeValue {n : ℕ} (parent : Fin n → ℕ) (mult input : Fin n → ℤ) (i : Fin n) : ℤ :=
  input i + ∑ j : Fin n, if h : i.val < j.val ∧ parent j = i.val + 1 then
    mult j * subtreeValue parent mult input j else 0
termination_by n - i.val
decreasing_by omega

/-- Paper: b:sp-subs, b:sp-aff. The exact integer recurrence for every
subtree uses the genuine parent relation and selected integer multipliers. -/
theorem subtreeValue_eq {n : ℕ} (parent : Fin n → ℕ)
    (hparent : ∀ j, parent j ≤ j.val) (mult input : Fin n → ℤ) (i : Fin n) :
    subtreeValue parent mult input i = input i + ∑ j : Fin n,
      if parent j = i.val + 1 then mult j * subtreeValue parent mult input j else 0 := by
  rw [subtreeValue]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : parent j = i.val + 1
  · have hij : i.val < j.val := by have := hparent j; omega
    simp only [hj, hij, and_self, dite_true, ite_true]
  · simp only [hj, and_false, dite_false, ite_false]

/-- Paper: b:sp-subs. A leaf retains exactly its original integer
uniform variable; no scale change or rounding enters this identity. -/
theorem subtreeValue_leaf {n : ℕ} (parent : Fin n → ℕ)
    (hparent : ∀ j, parent j ≤ j.val) (mult input : Fin n → ℤ) (i : Fin n)
    (hleaf : ∀ j, parent j ≠ i.val + 1) : subtreeValue parent mult input i = input i := by
  rw [subtreeValue_eq parent hparent]
  simp only [hleaf, ite_false, Finset.sum_const_zero, add_zero]

/-- The origin of a subtree is the full original translation with its
own subtree displacement removed. -/
def subtreeOrigin {n : ℕ} (X : ℤ) (D : Fin n → ℤ)
    (parent : Fin n → ℕ) (mult input : Fin n → ℤ) (i : Fin n) : ℤ :=
  X - D i * subtreeValue parent mult input i

/-- Paper: b:sp-aff. Along an actual edge, the child origin differs
from its parent origin by the parent's integer input and all sibling
subtrees. This is an exact identity before estimating any error. -/
theorem subtreeOrigin_child {n : ℕ} (X : ℤ) (D : Fin n → ℤ)
    (parent : Fin n → ℕ) (hparent : ∀ j, parent j ≤ j.val)
    (mult input : Fin n → ℤ) (u v : Fin n) (hv : parent v = u.val + 1)
    (hD : D v = D u * mult v) :
    subtreeOrigin X D parent mult input v = subtreeOrigin X D parent mult input u +
      D u * (input u + ∑ j ∈ Finset.univ.erase v,
        if parent j = u.val + 1 then mult j * subtreeValue parent mult input j else 0) := by
  unfold subtreeOrigin
  rw [subtreeValue_eq parent hparent mult input u,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v), if_pos hv, hD]
  ring

end GelfondSarnak.Local
