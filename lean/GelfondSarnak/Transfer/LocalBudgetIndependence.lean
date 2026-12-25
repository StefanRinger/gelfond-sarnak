module

public import GelfondSarnak.Parameters.Epsilon

@[expose] public section

/-! # The parameter tree and epsilon are independent of measure budgets -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Transfer

open Targets Parameters

/-- Replace only the three original finite-measure budgets. -/
def withLocalBudgets {shape : LocalShape} (fixed : LocalFixed shape)
    (massBound badBound offsetBound : ℝ)
    (hmass : 0 < massBound) (hbad : 0 < badBound) (hoffset : 0 < offsetBound) : LocalFixed shape :=
  { fixed with
    massBound := massBound
    massBound_pos := hmass
    badBound := badBound
    badBound_pos := hbad
    offsetBound := offsetBound
    offsetBound_pos := hoffset }

/-- Paper: b:window-tree. Changing measure budgets does not change one generation of the
deterministic parameter tree. -/
theorem processNodes_withLocalBudgets {shape : LocalShape} (fixed : LocalFixed shape)
    (massBound badBound offsetBound : ℝ)
    (hmass : 0 < massBound) (hbad : 0 < badBound) (hoffset : 0 < offsetBound)
    (todo waiting : List (BandNode shape)) (state : TreeAccumulator shape)
    (htodo : ∀ u ∈ todo, state.lastGamma ≤ u.parentGamma)
    (hwaiting : ∀ u ∈ waiting, state.lastGamma ≤ u.parentGamma) :
    processNodes (withLocalBudgets fixed massBound badBound offsetBound hmass hbad hoffset)
      todo waiting state htodo hwaiting = processNodes fixed todo waiting state htodo hwaiting := by
  induction todo generalizing waiting state with
  | nil => rfl
  | cons u rest ih =>
    simp only [processNodes]
    apply ih

/-- Paper: b:window-tree. Every finite number of descents is unchanged by measure budgets. -/
theorem processGenerations_withLocalBudgets {shape : LocalShape} (fixed : LocalFixed shape)
    (massBound badBound offsetBound : ℝ)
    (hmass : 0 < massBound) (hbad : 0 < badBound) (hoffset : 0 < offsetBound)
    (n : ℕ) (state : TreeState shape) :
    processGenerations (withLocalBudgets fixed massBound badBound offsetBound hmass hbad hoffset) n state =
      processGenerations fixed n state := by
  induction n generalizing state with
  | zero => rfl
  | succ n ih =>
    simp only [processGenerations, processGeneration, processNodes_withLocalBudgets, ih]

/-- Paper: b:window-tree. The complete finite parameter tree uses no finite-measure budget. -/
theorem parameterTree_withLocalBudgets {shape : LocalShape} (fixed : LocalFixed shape)
    (massBound badBound offsetBound : ℝ)
    (hmass : 0 < massBound) (hbad : 0 < badBound) (hoffset : 0 < offsetBound) :
    parameterTree (withLocalBudgets fixed massBound badBound offsetBound hmass hbad hoffset) =
      parameterTree fixed := by
  unfold parameterTree
  rw [processGenerations_withLocalBudgets]
  rfl

/-- Paper: b:window-tree. The original chosen epsilon is unchanged when only mass and
exceptional-set constants are enlarged. -/
theorem localEpsilon_withLocalBudgets {shape : LocalShape} (fixed : LocalFixed shape)
    (massBound badBound offsetBound : ℝ)
    (hmass : 0 < massBound) (hbad : 0 < badBound) (hoffset : 0 < offsetBound) :
    localEpsilon (withLocalBudgets fixed massBound badBound offsetBound hmass hbad hoffset) =
      localEpsilon fixed := by
  have hmin : minimumGamma (withLocalBudgets fixed massBound badBound offsetBound hmass hbad hoffset) =
      minimumGamma fixed := by
    unfold minimumGamma internalGammas
    rw [parameterTree_withLocalBudgets]
    rfl
  have hleaf : leafCount (withLocalBudgets fixed massBound badBound offsetBound hmass hbad hoffset) =
      leafCount fixed := by
    unfold leafCount
    rw [parameterTree_withLocalBudgets]
  simp only [localEpsilon, affineEpsilon, nonlinearEpsilon, hmin, hleaf]
  rfl

end GelfondSarnak.Transfer
