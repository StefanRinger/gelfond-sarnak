module

public import GelfondSarnak.Local.HistoryLeafBudgets
public import GelfondSarnak.Local.OriginalUpperModel

@[expose] public section

/-! # The exact original upper model supplies all lower-copy arithmetic interfaces -/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Local

open Classical Parameters Targets Probability Filter
open scoped BigOperators

/-- The complete original drawing pool used by the concrete nonlinear model. -/
abbrev OriginalHistoryDrawPool {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ) :=
  UpperDrawPool (leafCount fixed) (originalUpperDirections fixed) (originalUpperDrawLength fixed N)

/-- The literal coordinate displacement associated with one actual original chronological copy. -/
def originalHistoryLeafShifts {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (n : ℕ) (h : History (OriginalHistoryDrawPool fixed N) n) :
    UpperCopyIndex (originalUpperDirections fixed) n → ℕ → ℤ :=
  upperHistoryLeafShift (parameterTree fixed).processed.length (originalUpperDirections fixed)
    (upperDrawPoolVector (leafCount fixed) (originalUpperDirections fixed) (originalUpperDrawLength fixed N)) n h

/-- A fixed finite maximum of the original direction schedule, before every scale and every weight.
-/
def originalHistoryDirectionCap {shape : LocalShape} (fixed : LocalFixed shape) : ℕ :=
  Finset.univ.sup (fun e : Fin (leafCount fixed) => originalUpperDirections fixed e.val)

/-- Paper: b:sp-iteration. Every actual stage lies below the fixed original direction cap. -/
theorem originalHistoryDirections_le_cap {shape : LocalShape} (fixed : LocalFixed shape)
    (e : Fin (leafCount fixed)) : originalUpperDirections fixed e.val ≤ originalHistoryDirectionCap fixed :=
  Finset.le_sup (f := fun e : Fin (leafCount fixed) => originalUpperDirections fixed e.val) (Finset.mem_univ e)

/-- Paper: b:sp-step, b:sp-iteration. Each actual model step is exactly its originally selected leaf
step. -/
theorem originalUpperModel_step {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (weights : LocalWeights shape) (datum : LocalDatum shape) (x : ℕ → ℤ)
    (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N) (e : Fin (leafCount fixed)) :
    (originalUpperModel fixed hs grid weights datum x hQ).step e.val =
      (actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length
        ((originalLeafNodeIndex fixed e).val + 1) : ℤ) := by
  change (originalUpperState fixed hs grid datum x).coefficient (originalUpperCurrent fixed e.val) = _
  rw [originalUpperCurrent_eq fixed e.val e.isLt, originalUpperState_coefficient_leaf]

/-- Paper: b:sp-iteration, b:sp-lowform. Every actual original model history supplies the exact
copied-offset relation, with no added arithmetic representation assumption. -/
theorem originalUpperModel_copy_offsets {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (weights : LocalWeights shape) (datum : LocalDatum shape) (v : OriginalTreeSample fixed N)
    (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
    (n : ℕ) (hn : n ≤ leafCount fixed) (h : History (OriginalHistoryDrawPool fixed N) n) :
    OriginalCopyLeafOffsets fixed hs grid datum v
      ((originalUpperModel fixed hs grid weights datum (originalSampleInput fixed N v) hQ).copies n h)
      (originalHistoryLeafShifts fixed N n h) :=
  upperHistoryLeafShift_offsets fixed hs grid datum v _ _ _
    (originalUpperModel_step fixed hs grid weights datum (originalSampleInput fixed N v) hQ) n hn h

/-- Paper: b:sp-iteration, b:sp-lowform. All actual model histories, stages and copies are
admissible original leaf displacements at one threshold before every datum, grid and digit weight.
-/
theorem eventually_originalHistoryLeafShifts_admissible {shape : LocalShape} (fixed : LocalFixed shape) :
    ∀ᶠ N : ℝ in atTop, ∀ n : ℕ, n ≤ leafCount fixed →
      ∀ h : History (OriginalHistoryDrawPool fixed N) n,
      ∀ copy : UpperCopyIndex (originalUpperDirections fixed) n,
        AdmissibleLeafShift fixed N (originalHistoryLeafShifts fixed N n h copy) := by
  filter_upwards [eventually_original_history_shifts_admissible fixed (originalHistoryDirectionCap fixed)] with N hbudget
  intro n hn h copy
  exact hbudget (originalUpperDirections fixed) (originalHistoryDirections_le_cap fixed) n hn h copy

/-- Paper: b:sp-iteration, b:sp-lowform. The actual all-zero model copy has identically zero
coordinate displacement. -/
theorem originalHistoryLeafShifts_zero {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (n : ℕ) (h : History (OriginalHistoryDrawPool fixed N) n) :
    originalHistoryLeafShifts fixed N n h (zeroUpperCopyIndex (originalUpperDirections fixed) n) = fun _ => 0 :=
  upperHistoryLeafShift_zero_copy _ _ _ _ _

/-- Paper: b:sp-aff, b:sp-iteration. Every actual model prefix leaves the current original leaf
displacement zero. -/
theorem originalHistoryLeafShifts_current {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (e : Fin (leafCount fixed)) (h : History (OriginalHistoryDrawPool fixed N) e.val)
    (copy : UpperCopyIndex (originalUpperDirections fixed) e.val) :
    originalHistoryLeafShifts fixed N e.val h copy ((originalLeafNodeIndex fixed e).val + 1) = 0 :=
  upperHistoryLeafShift_zero_outside _ _ _ _ _ _ _ (Or.inr (by dsimp [originalLeafNodeIndex]; omega))

end GelfondSarnak.Local
