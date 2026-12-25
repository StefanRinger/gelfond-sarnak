module

public import GelfondSarnak.Local.SubtreeValues

@[expose] public section

/-! # Integer subtree bounds by the actual finite downward recursion -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local

/-- Paper: b:sp-subs, b:sp-aff.
A numerical majorant for the exact parent-child recurrence bounds the
actual integer subtree values. Only genuinely later children are used. -/
theorem subtreeValue_abs_le {n : ℕ} (parent : Fin n → ℕ)
    (hparent : ∀ j, parent j ≤ j.val) (mult input : Fin n → ℤ) (bound : Fin n → ℝ)
    (hbudget : ∀ i, |(input i : ℝ)| + (∑ j : Fin n,
      if parent j = i.val + 1 then |(mult j : ℝ)| * bound j else 0) ≤ bound i) :
    ∀ i, |(subtreeValue parent mult input i : ℝ)| ≤ bound i := by
  have hall : ∀ m : ℕ, ∀ i : Fin n, n - i.val = m →
      |(subtreeValue parent mult input i : ℝ)| ≤ bound i := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro i hi
      rw [subtreeValue_eq parent hparent]
      push_cast
      apply (abs_add_le _ _).trans
      apply (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)).trans
      apply (add_le_add le_rfl (Finset.sum_le_sum (fun j _ => ?_))).trans (hbudget i)
      by_cases hj : parent j = i.val + 1
      · simp only [hj, ite_true, Int.cast_mul, abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        apply ih (n - j.val) _ j rfl
        have := hparent j
        omega
      · simp only [hj, ite_false, Int.cast_zero, abs_zero, le_refl]
  intro i
  exact hall (n - i.val) i rfl

/-- Paper: b:sp-aff.
The same recurrence budget bounds a parent input after any subset of its
children is omitted, as required for the origin of a chosen child. -/
theorem subtree_partial_abs_le {n : ℕ} (parent : Fin n → ℕ)
    (hparent : ∀ j, parent j ≤ j.val) (mult input : Fin n → ℤ) (bound : Fin n → ℝ)
    (hbound : ∀ j, 0 ≤ bound j)
    (hbudget : ∀ i, |(input i : ℝ)| + (∑ j : Fin n,
      if parent j = i.val + 1 then |(mult j : ℝ)| * bound j else 0) ≤ bound i)
    (i : Fin n) (S : Finset (Fin n)) :
    |((input i + ∑ j ∈ S, if parent j = i.val + 1 then
      mult j * subtreeValue parent mult input j else 0 : ℤ) : ℝ)| ≤ bound i := by
  have hR := subtreeValue_abs_le parent hparent mult input bound hbudget
  let F (j : Fin n) : ℝ := if parent j = i.val + 1 then |(mult j : ℝ)| * bound j else 0
  have hsum : (∑ j ∈ S, F j) ≤ ∑ j : Fin n, F j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun j _ _ => by
        dsimp [F]
        split_ifs
        · exact mul_nonneg (abs_nonneg _) (hbound j)
        · exact le_rfl)
  push_cast
  apply (abs_add_le _ _).trans
  apply (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)).trans
  apply (add_le_add le_rfl (Finset.sum_le_sum (fun j _ => ?_))).trans
    ((add_le_add le_rfl hsum).trans (hbudget i))
  dsimp only [F]
  by_cases hj : parent j = i.val + 1
  · simp only [hj, ite_true, Int.cast_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hR j) (abs_nonneg _)
  · simp only [hj, ite_false, Int.cast_zero, abs_zero, le_refl]

end GelfondSarnak.Local
