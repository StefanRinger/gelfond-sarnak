module

public import GelfondSarnak.Local.SubtreeBounds

@[expose] public section

/-! # The real-power budgets for original subtree coordinates -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local

/-- Paper: b:sp-subs, b:sp-aff.
The actual finite number of children is absorbed by one fixed threshold;
the remaining scale margin gives the original factor-two bound. -/
theorem subtree_power_budget {n : ℕ} (parent : Fin n → ℕ) (mult input : Fin n → ℤ)
    (scale : Fin n → ℝ) (i : Fin n) {N : ℝ} (hN : 1 ≤ N)
    (hconst : 2 * (n : ℝ) ≤ N ^ (scale i / 2))
    (hinput : |(input i : ℝ)| ≤ N ^ (2 * scale i))
    (hmult : ∀ j, parent j = i.val + 1 → |(mult j : ℝ)| ≤ N ^ scale i)
    (hchild : ∀ j, parent j = i.val + 1 → 5 * scale j ≤ scale i / 2) :
    |(input i : ℝ)| + (∑ j : Fin n, if parent j = i.val + 1 then
      |(mult j : ℝ)| * (2 * N ^ (5 * scale j)) else 0) ≤ 2 * N ^ (2 * scale i) := by
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have heach (j : Fin n) : (if parent j = i.val + 1 then
      |(mult j : ℝ)| * (2 * N ^ (5 * scale j)) else 0) ≤ 2 * N ^ (3 * scale i / 2) := by
    split_ifs with hj
    · have hscale := Real.rpow_le_rpow_of_exponent_le hN (hchild j hj)
      calc
        _ ≤ N ^ scale i * (2 * N ^ (scale i / 2)) :=
          mul_le_mul (hmult j hj) (mul_le_mul_of_nonneg_left hscale (by norm_num))
            (by positivity) (Real.rpow_nonneg hNpos.le _)
        _ = _ := by
          rw [show N ^ scale i * (2 * N ^ (scale i / 2)) =
            2 * (N ^ scale i * N ^ (scale i / 2)) by ring,
            ← Real.rpow_add hNpos]
          congr 2
          ring
    · positivity
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => heach j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hnum := mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg hNpos.le (3 * scale i / 2))
  have heq : N ^ (scale i / 2) * N ^ (3 * scale i / 2) = N ^ (2 * scale i) := by
    rw [← Real.rpow_add hNpos]
    congr 1
    ring
  rw [heq] at hnum
  nlinarith

end GelfondSarnak.Local
