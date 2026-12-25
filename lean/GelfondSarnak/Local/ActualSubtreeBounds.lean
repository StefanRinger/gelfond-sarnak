module

public import GelfondSarnak.Local.ActualSubtrees
public import GelfondSarnak.Local.SubtreePowerBudget
public import GelfondSarnak.Parameters.RecordFrontier

@[expose] public section

/-! # Original subtree bounds at the actual selected tree scales -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets Filter

/-- The original internal coordinate range and the enlarged leaf range,
written at the deterministic upper leaf exponent. -/
def treeInputBound {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (i : Fin (parameterTree fixed).created.length) : ℝ :=
  if i.val + 1 ≤ (parameterTree fixed).processed.length then
    N ^ (2 * treeNodeScale fixed (i.val + 1))
  else 2 * N ^ (5 * treeNodeScale fixed (i.val + 1))

/-- Internal subtree values have the paper's factor-two bound. Leaves
retain the original enlarged leaf bound. -/
def treeSubtreeBound {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (i : Fin (parameterTree fixed).created.length) : ℝ :=
  if i.val + 1 ≤ (parameterTree fixed).processed.length then
    2 * N ^ (2 * treeNodeScale fixed (i.val + 1))
  else 2 * N ^ (5 * treeNodeScale fixed (i.val + 1))

theorem treeSubtreeBound_nonneg {shape : LocalShape} (fixed : LocalFixed shape)
    {N : ℝ} (hN : 0 ≤ N) (i : Fin (parameterTree fixed).created.length) :
    0 ≤ treeSubtreeBound fixed N i := by
  unfold treeSubtreeBound
  split_ifs <;> positivity

theorem treeSubtreeBound_le_majorant {shape : LocalShape} (fixed : LocalFixed shape)
    {N : ℝ} (hN : 1 ≤ N) (i : Fin (parameterTree fixed).created.length) :
    treeSubtreeBound fixed N i ≤ 2 * N ^ (5 * treeNodeScale fixed (i.val + 1)) := by
  unfold treeSubtreeBound
  split_ifs
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Real.rpow_le_rpow_of_exponent_le hN (by have := treeNodeScale_pos fixed (i.val + 1); linarith)
  · exact le_rfl

/-- Paper: b:sp-subs, b:sp-aff.
The actual selected multipliers and exact tree scale margins give a
common threshold for every subtree majorant and every allowed original
integer coordinate. -/
theorem eventually_actual_subtree_budgets {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (datum : LocalDatum shape), LocalRootTests grid datum → ∀ (x : ℕ → ℤ),
      (∀ i, |(x (i.val + 1) : ℝ)| ≤ treeInputBound fixed N i) →
      ∀ i : Fin (parameterTree fixed).created.length,
        |(x (i.val + 1) : ℝ)| + (∑ j : Fin (parameterTree fixed).created.length,
          if (treeNode fixed j).parent = i.val + 1 then
            |((actualTreeMultiplier fixed hs grid datum x j : ℤ) : ℝ)| * treeSubtreeBound fixed N j else 0) ≤
          treeSubtreeBound fixed N i := by
  have heach (i : Fin (parameterTree fixed).created.length) :
      ∀ᶠ N : ℝ in atTop, 2 * ((parameterTree fixed).created.length : ℝ) ≤
        N ^ (treeNodeScale fixed (i.val + 1) / 2) :=
    eventually_constant_le_rpow (div_pos (treeNodeScale_pos fixed (i.val + 1)) (by norm_num))
      (2 * ((parameterTree fixed).created.length : ℝ))
  filter_upwards [Filter.eventually_all.mpr heach, eventually_actualTree_final_returns fixed hs,
    eventually_ge_atTop (1 : ℝ)] with N hconst hsteps hN
  intro grid datum hroot x hx i
  let mult (j : Fin (parameterTree fixed).created.length) : ℤ := actualTreeMultiplier fixed hs grid datum x j
  let scale (j : Fin (parameterTree fixed).created.length) : ℝ := treeNodeScale fixed (j.val + 1)
  by_cases hi : i.val + 1 ≤ (parameterTree fixed).processed.length
  · have hin : |(x (i.val + 1) : ℝ)| ≤ N ^ (2 * scale i) := by
      simpa only [treeInputBound, if_pos hi, scale] using hx i
    have hm (j : Fin (parameterTree fixed).created.length) (hj : (treeNode fixed j).parent = i.val + 1) :
        |(mult j : ℝ)| ≤ N ^ scale i := by
      have h := (hsteps grid datum hroot x j).2.1
      rw [hj] at h
      simpa only [mult, Int.cast_natCast,
        abs_of_nonneg (show (0 : ℝ) ≤ actualTreeMultiplier fixed hs grid datum x j by positivity), scale] using h
    have hc (j : Fin (parameterTree fixed).created.length) (hj : (treeNode fixed j).parent = i.val + 1) :
        5 * scale j ≤ scale i / 2 := by
      have h := treeNodeScale_child_margin fixed hs (u := treeNode fixed j) (List.get_mem _ _)
      rw [treeNode_creation, hj] at h
      have hκ := mul_le_mul_of_nonneg_right (kappa_le_one fixed) (treeNodeScale_pos fixed (i.val + 1)).le
      dsimp [scale]
      nlinarith [treeNodeScale_pos fixed (i.val + 1)]
    have hb := subtree_power_budget (fun j => (treeNode fixed j).parent) mult (fun j => x (j.val + 1))
      scale i hN (hconst i) hin hm hc
    rw [treeSubtreeBound, if_pos hi]
    apply (add_le_add le_rfl (Finset.sum_le_sum (fun j _ => ?_))).trans hb
    by_cases hj : (treeNode fixed j).parent = i.val + 1
    · simp only [hj, ite_true]
      exact mul_le_mul_of_nonneg_left (treeSubtreeBound_le_majorant fixed hN j) (abs_nonneg _)
    · simp only [hj, ite_false, le_refl]
  · have hnone (j : Fin (parameterTree fixed).created.length) : (treeNode fixed j).parent ≠ i.val + 1 := by
      have h := parameterTree_parent_processed_bound fixed (u := treeNode fixed j) (List.get_mem _ _)
      omega
    simp only [hnone, ite_false, Finset.sum_const_zero, add_zero, treeSubtreeBound, if_neg hi]
    simpa only [treeInputBound, if_neg hi] using hx i

/-- Paper: b:sp-subs, b:sp-aff.
Every actual integer subtree has the claimed bound at a common threshold
before all polynomial data and original integer coordinates. -/
theorem eventually_actual_subtree_bounds {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (datum : LocalDatum shape), LocalRootTests grid datum → ∀ (x : ℕ → ℤ),
      (∀ i, |(x (i.val + 1) : ℝ)| ≤ treeInputBound fixed N i) →
      ∀ i : Fin (parameterTree fixed).created.length,
        |(actualSubtreeValue fixed hs grid datum x i : ℝ)| ≤ treeSubtreeBound fixed N i := by
  filter_upwards [eventually_actual_subtree_budgets fixed hs] with N hbudget
  intro grid datum hroot x hx
  exact subtreeValue_abs_le _ (treeCausalPlan fixed hs).parent_le _ _ _ (hbudget grid datum hroot x hx)

/-- Paper: b:sp-aff. Omitting any child has the same original bound. -/
theorem eventually_actual_partial_subtree_bounds {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (datum : LocalDatum shape), LocalRootTests grid datum → ∀ (x : ℕ → ℤ),
      (∀ i, |(x (i.val + 1) : ℝ)| ≤ treeInputBound fixed N i) →
      ∀ (i : Fin (parameterTree fixed).created.length) (S : Finset (Fin (parameterTree fixed).created.length)),
        |((x (i.val + 1) + ∑ j ∈ S, if (treeNode fixed j).parent = i.val + 1 then
          (actualTreeMultiplier fixed hs grid datum x j : ℤ) * actualSubtreeValue fixed hs grid datum x j else 0 : ℤ) : ℝ)| ≤
          treeSubtreeBound fixed N i := by
  filter_upwards [eventually_actual_subtree_budgets fixed hs, eventually_ge_atTop (0 : ℝ)] with N hbudget hN
  intro grid datum hroot x hx i S
  exact subtree_partial_abs_le _ (treeCausalPlan fixed hs).parent_le _ _ _
    (treeSubtreeBound_nonneg fixed hN) (hbudget grid datum hroot x hx) i S

end GelfondSarnak.Local
