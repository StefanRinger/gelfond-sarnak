module

public import GelfondSarnak.Local.ActualSubtrees
public import GelfondSarnak.Local.RecordFrontierSums

@[expose] public section

/-! # The original formal argument is the actual subtree origin -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets

/-- The literal integer version of the already stored real fixed shift. -/
def recordFixedShiftInt {shape : LocalShape} (r : ProcessingRecord shape)
    (steps : ℕ → ℕ) (x : ℕ → ℤ) : ℤ :=
  (r.earlier.map (fun j => (translationStep steps j : ℤ) * x j)).sum

/-- No rounding occurs when the original integer fixed shift is viewed in the reals. -/
theorem recordFixedShiftInt_cast {shape : LocalShape} (r : ProcessingRecord shape)
    (steps : ℕ → ℕ) (x : ℕ → ℤ) :
    (recordFixedShiftInt r steps x : ℝ) = recordFixedShift r steps x := by
  simp only [recordFixedShiftInt, recordFixedShift, Int.cast_list_sum, List.map_map,
    Function.comp_def, Int.cast_mul, Int.cast_natCast]

/-- Paper: b:sp-formal, b:sp-aff.
The actual part outside a processed subtree is precisely the stored
earlier shift plus the actual values of its previously pending subtrees.
This establishes the literal argument used by the formal return tests.
-/
theorem actual_record_origin {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x : ℕ → ℤ)
    {r : ProcessingRecord shape} (hr : r ∈ (parameterTree fixed).processed) :
    let D := actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length
    actualTreeTranslation fixed hs grid datum x -
      (D r.node.creation : ℤ) * actualSubtreeAt fixed hs grid datum x r.node.creation =
        recordFixedShiftInt r D x +
          (r.pendingOther.map (fun j => (D j : ℤ) * actualSubtreeAt fixed hs grid datum x j)).sum := by
  dsimp only
  let D := actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length
  let R := actualSubtreeAt fixed hs grid datum x
  have hfront := record_frontier_sum fixed hr (fun j => (D j : ℤ) * R j)
  have hpref := record_prefix_sum fixed hr (fun j => (translationStep D j : ℤ) * x j)
  simp only [translationStep, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false,
    ite_true, Nat.cast_one, one_mul] at hpref
  have htrans := actualTreeTranslation_frontier fixed hs grid datum x (r.node.creation - 1)
  have hR (i : Fin (parameterTree fixed).created.length) :
      R (i.val + 1) = actualSubtreeValue fixed hs grid datum x i := actualSubtreeAt_creation fixed hs grid datum x i
  simp only [hR] at hfront
  change x 0 + (∑ i : Fin (parameterTree fixed).created.length,
    if i.val < r.node.creation - 1 then (D (i.val + 1) : ℤ) * x (i.val + 1) else 0) =
      recordFixedShiftInt r D x at hpref
  change actualTreeTranslation fixed hs grid datum x =
    (x 0 + ∑ i : Fin (parameterTree fixed).created.length,
      if i.val < r.node.creation - 1 then (D (i.val + 1) : ℤ) * x (i.val + 1) else 0) + _ at htrans
  rw [hpref, hfront] at htrans
  change actualTreeTranslation fixed hs grid datum x - (D r.node.creation : ℤ) * R r.node.creation = _
  linarith

/-- Paper: b:sp-formal, b:sp-aff. The exact original real argument
includes the unchanged outer translation d t and the stored pending list. -/
theorem actual_record_origin_real {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x : ℕ → ℤ)
    {r : ProcessingRecord shape} (hr : r ∈ (parameterTree fixed).processed) (t : ℤ) :
    let D := actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length
    ((actualTreeTranslation fixed hs grid datum x : ℤ) : ℝ) + (datum.step : ℝ) * (t : ℝ) -
      (D r.node.creation : ℝ) * (actualSubtreeAt fixed hs grid datum x r.node.creation : ℝ) =
        recordFixedShift r D x + (datum.step : ℝ) * (t : ℝ) +
          (r.pendingOther.map (fun j => (D j : ℝ) * (actualSubtreeAt fixed hs grid datum x j : ℝ))).sum := by
  have h := congrArg (fun z : ℤ => (z : ℝ)) (actual_record_origin fixed hs grid datum x hr)
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_add,
    recordFixedShiftInt_cast, Int.cast_list_sum, List.map_map, Function.comp_def] at h
  dsimp only
  linarith

end GelfondSarnak.Local
