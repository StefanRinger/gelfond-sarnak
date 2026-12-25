module

public import GelfondSarnak.Local.ActualRecordValues
public import GelfondSarnak.Local.FreshFormalReturn

@[expose] public section

/-! # The formal coordinates are the original pending subtree values -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets

/-- The actual outer input followed by the unchanged pending subtree values. -/
def actualRecordVariables {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x : ℕ → ℤ) (r : ProcessingRecord shape) (t : ℤ)
    (j : Fin (1 + r.pendingOther.length)) : ℤ :=
  if hj : j.val = 0 then t
  else actualSubtreeAt fixed hs grid datum x (r.pendingOther.get ⟨j.val - 1, by have := j.isLt; omega⟩)

/-- Paper: `b:sp-formal`, the literal finite tuple sums to the original pending-list expression. -/
theorem actualRecordVariables_sum {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x : ℕ → ℤ) (r : ProcessingRecord shape) (t : ℤ)
    (steps : ℕ → ℕ) :
    (∑ j, recordVariableSteps datum r steps j *
      (actualRecordVariables fixed hs grid datum x r t j : ℝ)) =
        (datum.step : ℝ) * (t : ℝ) +
          (r.pendingOther.map (fun j => (steps j : ℝ) * (actualSubtreeAt fixed hs grid datum x j : ℝ))).sum := by
  have hlist : (∑ j : Fin r.pendingOther.length,
      (steps (r.pendingOther.get j) : ℝ) * (actualSubtreeAt fixed hs grid datum x (r.pendingOther.get j) : ℝ)) =
      (r.pendingOther.map (fun j => (steps j : ℝ) * (actualSubtreeAt fixed hs grid datum x j : ℝ))).sum := by
    have hh := congrArg List.sum (List.map_ofFn (f := r.pendingOther.get) (g := fun j => (steps j : ℝ) * (actualSubtreeAt fixed hs grid datum x j : ℝ)))
    simpa only [List.sum_ofFn, List.ofFn_get, Function.comp_apply] using hh.symm
  rw [Fin.sum_univ_add]
  simpa only [recordVariableSteps, actualRecordVariables, Fin.sum_univ_one, Fin.val_zero, Fin.val_castAdd, Fin.val_natAdd, dif_pos rfl,
    Nat.add_eq_zero_iff, Nat.one_ne_zero, false_and, not_false_eq_true,
    dif_neg, dite_true, Nat.add_sub_cancel_left] using congrArg (fun z : ℝ => (datum.step : ℝ) * (t : ℝ) + z) hlist

/-- Paper: `b:sp-formal`, `b:sp-aff`.
The evaluated formal point is precisely the original translation with the current subtree removed,
including the original outer translate. -/
theorem actual_recordFormalPoint {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x : ℕ → ℤ)
    {r : ProcessingRecord shape} (hr : r ∈ (parameterTree fixed).processed) (t : ℤ) :
    let steps := actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length
    recordFormalPoint datum r steps x (actualRecordVariables fixed hs grid datum x r t) =
      ((actualTreeTranslation fixed hs grid datum x : ℤ) : ℝ) + (datum.step : ℝ) * (t : ℝ) -
        (steps r.node.creation : ℝ) * (actualSubtreeAt fixed hs grid datum x r.node.creation : ℝ) := by
  dsimp only [recordFormalPoint]
  rw [actualRecordVariables_sum]
  have hh := actual_record_origin_real fixed hs grid datum x hr t
  dsimp only at hh
  linarith

end GelfondSarnak.Local
