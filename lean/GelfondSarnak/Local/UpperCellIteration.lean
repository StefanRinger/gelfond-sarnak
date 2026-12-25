import GelfondSarnak.Local.UpperErrorBudget
import GelfondSarnak.Local.UpperCellStageProof

/-! # The complete original causal upper iteration for cell values

The original model, kernel, directions, stage regularity, and fixed error budget are reused.
Only the bounded value function changes.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Probability
namespace UpperIterationModel
universe v
variable {κ : Type v} (model : UpperIterationModel κ)

/-- Paper: b:sp-iteration and b:thm-window-transfer. The complete original causal law advances
bounded cell populations by the finite Jensen iteration. Ordinary
cells are unit only where their actual assignment removes them. Retained
cells may vanish and are carried under the same joint law and total error. -/
theorem original_causal_upper_cell_iteration
    (table : κ → ℕ → ℂ)
    (hQ : ∀ j ∈ model.windows, 0 < model.windowRadix j)
    (hbound : ∀ j ∈ model.windows, ∀ v, v < model.windowRadix j → ‖table j v‖ ≤ 1)
    (hunit : ∀ n, n < model.stages →
      ∀ j ∈ assignedUpperWindows model.windows model.owner n,
        ∀ v, v < model.windowRadix j → ‖table j v‖ = 1)
    (hregular : ∀ n, n < model.stages → ∀ (d : History.{0,0} model.DrawPool n)
      (u : History.{0,0} model.UniformPool n), model.StageRegular n d u) :
    model.cellValue.{v,0,0} table 0 (PUnit.unit, PUnit.unit) ^
        (2 ^ upperDirectionTotal model.directions model.stages) ≤
      (causalJointLaw.{0,0,0,0} model.uniforms model.kernel model.stages).real
        (model.cellValue table model.stages) +
          upperIterationError model.directions model.errorConstant model.stages / model.radix := by
  apply causal_elimination_inverse_radix model.uniforms model.kernel model.directions model.errorConstant
    model.errorConstant_nonneg (show (0 : ℝ) ≤ (model.radix : ℝ) from Nat.cast_nonneg _)
    (model.cellValue table) (model.cellValue_bounds table hQ hbound) model.stages
  intro n hn h
  have reg := hregular n hn h.1 h.2
  have hstep := model.cell_stage_elimination table n hn h.1 h.2 reg
    (fun j hj => hQ j (Finset.mem_filter.1 hj).1)
    (fun j hj => hbound j (Finset.mem_filter.1 hj).1) (hunit n hn)
  exact hstep.trans
    (add_le_add (le_refl _) (model.stageError_le n h.1 h.2 reg.interval))

end UpperIterationModel
end GelfondSarnak.Local
