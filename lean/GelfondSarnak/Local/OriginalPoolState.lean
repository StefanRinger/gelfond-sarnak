module

public import GelfondSarnak.Local.OriginalPoolInputs
public import GelfondSarnak.Local.UpperHistory

@[expose] public section

/-! # The initial upper state is the literal original polynomial argument -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets

/-- Paper: b:sp-subs, b:sp-iteration. The creation-order sum separates
into the actual internal prefix and the exact terminal leaf suffix. -/
theorem original_node_sum_split {shape : LocalShape} (fixed : LocalFixed shape) (f : ℕ → ℤ) :
    (∑ i : Fin (parameterTree fixed).created.length, f (i.val + 1)) =
      (∑ i : Fin (parameterTree fixed).processed.length, f (i.val + 1)) +
        ∑ e : Fin (leafCount fixed), f ((parameterTree fixed).processed.length + e.val + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => f (i + 1)), original_tree_length_split,
    Finset.sum_range_add]
  rw [Fin.sum_univ_eq_sum_range (fun i => f (i + 1)),
    Fin.sum_univ_eq_sum_range (fun e => f ((parameterTree fixed).processed.length + e + 1))]

/-- The origin uses only the original root and internal coordinates;
coefficient zero is d, and each leaf coefficient is its actual selected D. -/
def originalUpperState {shape : LocalShape} (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree)
    {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N) (datum : LocalDatum shape)
    (x : ℕ → ℤ) : UpperLinearState (OriginalUpperPoolIndex fixed) where
  origin := x 0 + ∑ i : Fin (parameterTree fixed).processed.length,
    (actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length (i.val + 1) : ℤ) * x (i.val + 1)
  coefficient := Fin.cases (datum.step : ℤ) (fun e =>
    (actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length
      ((parameterTree fixed).processed.length + e.val + 1) : ℤ))

/-- Paper: b:sp-iteration. The inner variable keeps its original coefficient d. -/
theorem originalUpperState_coefficient_zero {shape : LocalShape} (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree)
    {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N) (datum : LocalDatum shape)
    (x : ℕ → ℤ) : (originalUpperState fixed hs grid datum x).coefficient 0 = (datum.step : ℤ) := rfl

/-- Paper: b:sp-iteration. Each leaf variable keeps precisely its selected original step. -/
theorem originalUpperState_coefficient_leaf {shape : LocalShape} (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree)
    {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N) (datum : LocalDatum shape)
    (x : ℕ → ℤ) (e : Fin (leafCount fixed)) :
    (originalUpperState fixed hs grid datum x).coefficient e.succ =
      (actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length
        ((originalLeafNodeIndex fixed e).val + 1) : ℤ) := rfl

/-- Paper: b:sp-subs, b:sp-iteration. The pool translation is exactly
the original internal prefix plus the original selected leaf steps. -/
theorem actualTreeTranslation_pool {shape : LocalShape} (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree)
    {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N) (datum : LocalDatum shape)
    (x : ℕ → ℤ) (z : OriginalUpperPoolIndex fixed → ℤ) :
    actualTreeTranslation fixed hs grid datum (originalPoolInput fixed x z) =
      (originalUpperState fixed hs grid datum x).origin +
        ∑ e : Fin (leafCount fixed),
          (actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length
            ((parameterTree fixed).processed.length + e.val + 1) : ℤ) * z e.succ := by
  unfold actualTreeTranslation
  rw [actualTreeSteps_pool, originalPoolInput_internal fixed x z (Nat.zero_le _)]
  rw [original_node_sum_split fixed (fun j =>
    (actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length j : ℤ) * originalPoolInput fixed x z j)]
  have hint : (∑ i : Fin (parameterTree fixed).processed.length,
      (actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length (i.val + 1) : ℤ) * originalPoolInput fixed x z (i.val + 1)) =
      ∑ i : Fin (parameterTree fixed).processed.length,
        (actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length (i.val + 1) : ℤ) * x (i.val + 1) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [originalPoolInput_internal fixed x z i.isLt]
  have hleaf : (∑ e : Fin (leafCount fixed),
      (actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length
        ((parameterTree fixed).processed.length + e.val + 1) : ℤ) *
          originalPoolInput fixed x z ((parameterTree fixed).processed.length + e.val + 1)) =
      ∑ e : Fin (leafCount fixed),
        (actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length
          ((parameterTree fixed).processed.length + e.val + 1) : ℤ) * z e.succ := by
    apply Finset.sum_congr rfl
    intro e _
    rw [originalPoolInput_leaf]
  rw [hint, hleaf]
  dsimp only [originalUpperState]
  ring

/-- Paper: b:sp-formal, b:sp-iteration. Evaluating the initial upper
state is exactly X'+dt at the original replaced leaf inputs. No affine
phase or distribution is introduced by this representation. -/
theorem originalUpperState_eval {shape : LocalShape} (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree)
    {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N) (datum : LocalDatum shape)
    (x : ℕ → ℤ) (z : OriginalUpperPoolIndex fixed → ℤ) :
    (originalUpperState fixed hs grid datum x).eval z =
      actualTreeTranslation fixed hs grid datum (originalPoolInput fixed x z) + (datum.step : ℤ) * z 0 := by
  rw [actualTreeTranslation_pool]
  unfold UpperLinearState.eval
  rw [Fin.sum_univ_succ]
  simp only [originalUpperState, Fin.cases_zero, Fin.cases_succ]
  ring

/-- Paper: b:sp-iteration. Fixing an original leaf in the upper
state is exactly substituting that original integer coordinate. -/
theorem originalUpperState_fix_leaf_eval {shape : LocalShape} (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree)
    {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N) (datum : LocalDatum shape)
    (x : ℕ → ℤ) (z : OriginalUpperPoolIndex fixed → ℤ) (e : Fin (leafCount fixed)) (value : ℤ) :
    ((originalUpperState fixed hs grid datum x).fix e.succ value).eval z =
      actualTreeTranslation fixed hs grid datum
        (originalPoolInput fixed x (Function.update z e.succ value)) + (datum.step : ℤ) * z 0 := by
  rw [UpperLinearState.eval_fix, originalUpperState_eval,
    Function.update_of_ne (show (0 : OriginalUpperPoolIndex fixed) ≠ e.succ by
      intro h; have hval := congrArg Fin.val h; simp only [Fin.val_zero, Fin.val_succ] at hval; omega)]

end GelfondSarnak.Local
