module

public import GelfondSarnak.Local.SubtreeValues

@[expose] public section

/-! # Exact frontier expansion for every prefix of a causal tree -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local

private theorem parent_sum {n : ℕ} (parent : Fin n → ℕ)
    (hparent : ∀ j, parent j ≤ j.val) (D mult R : Fin n → ℤ)
    (hD : ∀ i j, parent j = i.val + 1 → D j = D i * mult j) (k : ℕ) (j : Fin n) :
    (∑ i : Fin n, if k ≤ i.val then D i *
      (if parent j = i.val + 1 then mult j * R j else 0) else 0) =
      if k < parent j then D j * R j else 0 := by
  by_cases hk : k < parent j
  · let i : Fin n := ⟨parent j - 1, by have := hparent j; have := j.isLt; omega⟩
    have hpi : parent j = i.val + 1 := by dsimp [i]; omega
    have hki : k ≤ i.val := by dsimp [i]; omega
    rw [if_pos hk, Finset.sum_eq_single i]
    · rw [if_pos hki, if_pos hpi, hD i j hpi]
      ring
    · intro b _ hbi
      have hpb : parent j ≠ b.val + 1 := by
        intro heq
        apply hbi
        apply Fin.ext
        omega
      simp only [hpb, ite_false, mul_zero, ite_self]
    · simp
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hki : k ≤ i.val
    · have hpi : parent j ≠ i.val + 1 := by omega
      simp only [hki, hpi, ite_true, ite_false, mul_zero]
    · simp only [hki, ite_false]

/-- Paper: b:sp-subs, b:sp-aff.
The original weighted sum of every unprocessed input equals the sum of
the exact subtree values at the current frontier. Every descendant is
counted once, and no independence or asymptotic estimate is used. -/
theorem subtree_frontier_sum {n : ℕ} (parent : Fin n → ℕ)
    (hparent : ∀ j, parent j ≤ j.val) (D mult input : Fin n → ℤ)
    (hD : ∀ i j, parent j = i.val + 1 → D j = D i * mult j) (k : ℕ) :
    (∑ i : Fin n, if k ≤ i.val then D i * input i else 0) =
      ∑ i : Fin n, if k ≤ i.val ∧ parent i ≤ k then
        D i * subtreeValue parent mult input i else 0 := by
  let R := subtreeValue parent mult input
  have hrec : (∑ i : Fin n, if k ≤ i.val then D i * R i else 0) =
      (∑ i : Fin n, if k ≤ i.val then D i * input i else 0) +
        ∑ j : Fin n, if k < parent j then D j * R j else 0 := by
    calc
      _ = ∑ i : Fin n, ((if k ≤ i.val then D i * input i else 0) +
          ∑ j : Fin n, if k ≤ i.val then D i *
            (if parent j = i.val + 1 then mult j * R j else 0) else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : k ≤ i.val
        · simp only [hi, ite_true, ← Finset.mul_sum]
          change D i * subtreeValue parent mult input i = _
          rw [subtreeValue_eq parent hparent]
          ring
        · simp only [hi, ite_false, Finset.sum_const_zero, zero_add]
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        exact parent_sum parent hparent D mult R hD k j
  have hsplit : (∑ i : Fin n, if k ≤ i.val then D i * R i else 0) =
      (∑ i : Fin n, if k ≤ i.val ∧ parent i ≤ k then D i * R i else 0) +
        ∑ i : Fin n, if k < parent i then D i * R i else 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : k ≤ i.val <;> by_cases hp : parent i ≤ k
    · simp [hi, hp, not_lt.mpr hp]
    · simp [hi, hp, lt_of_not_ge hp]
    · have hp' : parent i ≤ k := by have := hparent i; omega
      simp [hi, hp', not_lt.mpr hp']
    · have := hparent i
      omega
  exact add_right_cancel (hrec.symm.trans hsplit)

/-- Paper: b:sp-subs, b:sp-aff.
Every processed prefix plus its current frontier equals the full original
translation, with the original root input still having coefficient one. -/
theorem subtree_frontier_translation {n : ℕ} (x₀ : ℤ) (parent : Fin n → ℕ)
    (hparent : ∀ j, parent j ≤ j.val) (D mult input : Fin n → ℤ)
    (hD : ∀ i j, parent j = i.val + 1 → D j = D i * mult j) (k : ℕ) :
    x₀ + ∑ i, D i * input i =
      (x₀ + ∑ i, if i.val < k then D i * input i else 0) +
        ∑ i, if k ≤ i.val ∧ parent i ≤ k then D i * subtreeValue parent mult input i else 0 := by
  rw [← subtree_frontier_sum parent hparent D mult input hD k, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val < k <;> simp [hi, not_lt.mp, not_le.mpr]

end GelfondSarnak.Local
