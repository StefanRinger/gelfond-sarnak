module

public import GelfondSarnak.Targets.Local
public import GelfondSarnak.Transfer.PolynomialRows.OriginalRows
public import GelfondSarnak.Transfer.PolynomialRows.ScaleParameters

@[expose] public section

/-! # The common original polynomial stopping stages -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Polynomial PolynomialRows Targets Parameters Filter

/-- Every possible stopping stage of the unchanged original row list. -/
abbrev PolynomialTransferStage (shape : LocalShape) (cutoff : ℕ) :=
  Fin (Fintype.card (OriginalLabel (LocalLabel shape) (Fin shape.groups) cutoff) + 1)

/-- The literal original local-scale exponent at one possible stopping stage. -/
def polynomialTransferStageZeta (shape : LocalShape) (cutoff B : ℕ) (terminal : ℝ)
    (stage : PolynomialTransferStage shape cutoff) : ℝ :=
  rowZeta cutoff B (Fintype.card (OriginalLabel (LocalLabel shape) (Fin shape.groups) cutoff))
    terminal stage.val

end GelfondSarnak.Transfer
