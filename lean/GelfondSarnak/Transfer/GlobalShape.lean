module

public import GelfondSarnak.Targets.Global
public import GelfondSarnak.Targets.Local

@[expose] public section

/-! # The common local index shape of the original global digital data

The definition is in a separate file, so that the arithmetic verification of the grid can use the
labels without importing the analytic polynomial transfer.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Transfer
open Targets

/-- The literal local index shape associated with the global digital data. -/
def globalLocalShape (data : GlobalData) (degree groups : ℕ)
    (hdegree : 1 ≤ degree) (hgroups : groups = 1 ∨ groups = 2) : LocalShape where
  degree := degree
  degree_pos := hdegree
  twistDegree := data.twistDegree
  groups := groups
  groups_one_or_two := hgroups
  baseCount := data.bases.count
  baseCount_pos := data.bases.count_pos
  base := data.bases.base
  base_ge_two := data.bases.base_ge_two
  positionCount := data.positionCount
  positionCount_pos := data.positionCount_pos

end GelfondSarnak.Transfer
