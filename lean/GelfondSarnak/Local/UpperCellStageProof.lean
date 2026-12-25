import GelfondSarnak.Local.UpperStageProof
import GelfondSarnak.Local.UpperCellSelectedTwist

/-! # Cell values on the unchanged original upper iteration geometry

The UpperIterationModel supplies every interval, prefix, law, copy, kernel, regularity condition,
and error. These parallel value functions replace only the actual digit values by finite cell
tables. No second iteration-model structure is introduced.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Probability
namespace UpperIterationModel
variable {κ : Type*} (model : UpperIterationModel κ)

/-- Actual finite cell values on the original polynomial phases and moduli. -/
def cellWindow (table : κ → ℕ → ℂ) (j : κ) (z : ℤ) : ℂ :=
  upperOriginalCellWindow model.windowRadix table
    (fun j z => (model.polynomial j).eval (z : ℝ) / model.modulus j) j z

/-- The original future mean with only the window values replaced by cells. -/
def cellValue (table : κ → ℕ → ℂ) (n : ℕ)
    (h : History model.DrawPool n × History model.UniformPool n) : ℝ :=
  ‖(upperUniformLaw model.length model.length_pos).complex (fun x =>
    e ((model.stageTwist n).eval ((model.state n h.2).eval (upperPoolInput model.length x) : ℝ)) *
      upperCopyProduct (model.copies n h.1)
        (fun z => ∏ j ∈ remainingUpperWindows model.windows model.owner n,
          model.cellWindow table j z)
        ((model.state n h.2).eval (upperPoolInput model.length x)))‖

/-- Paper: b:sp-iteration and b:thm-window-transfer. A cell window is bounded using only its
actual finite table entries, with no condition outside the readout range. -/
theorem norm_cellWindow_le_one (table : κ → ℕ → ℂ) (j : κ)
    (hQ : 0 < model.windowRadix j)
    (hbound : ∀ v, v < model.windowRadix j → ‖table j v‖ ≤ 1) (z : ℤ) :
    ‖model.cellWindow table j z‖ ≤ 1 :=
  norm_cellValue_le_one hQ (table j) hbound
    ((model.polynomial j).eval (z : ℝ) / model.modulus j)

/-- Paper: b:sp-iteration and b:thm-window-transfer. The actual bounded cell population remains
in the unit interval at every prefix, before the original Jensen step. -/
theorem cellValue_bounds (table : κ → ℕ → ℂ)
    (hQ : ∀ j ∈ model.windows, 0 < model.windowRadix j)
    (hbound : ∀ j ∈ model.windows, ∀ v, v < model.windowRadix j → ‖table j v‖ ≤ 1)
    (n : ℕ) (h : History model.DrawPool n × History model.UniformPool n) :
    0 ≤ model.cellValue table n h ∧ model.cellValue table n h ≤ 1 := by
  refine ⟨norm_nonneg _, ?_⟩
  apply FiniteLaw.norm_complex_le_const
  intro x
  rw [norm_mul, norm_e, one_mul]
  apply norm_upperCopyProduct_le_one
  intro z
  rw [norm_prod]
  apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro j hj
  have hj' : j ∈ model.windows := (Finset.mem_filter.1 hj).1
  exact model.norm_cellWindow_le_one table j (hQ j hj') (hbound j hj') z

/-- Paper: b:sp-iteration and b:thm-window-transfer. The initial cell value is precisely the
original twisted full cell product with the original normalization. -/
theorem cellValue_initial (table : κ → ℕ → ℂ) :
    model.cellValue table 0 (PUnit.unit, PUnit.unit) =
      ‖(upperUniformLaw model.length model.length_pos).complex (fun x =>
        e (model.twist.eval (model.original.eval (upperPoolInput model.length x) : ℝ)) *
          ∏ j ∈ model.windows,
            model.cellWindow table j (model.original.eval (upperPoolInput model.length x)))‖ := by
  unfold cellValue
  simp only [stageTwist, if_pos rfl, ite_true, state, upperHistoryState, copies,
    remainingUpperWindows_zero, upperHistoryCopies_initial]

/-- Paper: b:sp-iteration and b:thm-window-transfer. The terminal value retains exactly the
prescribed original lower cell population, with the twist removed. -/
theorem cellValue_terminal (table : κ → ℕ → ℂ) (hpos : 0 < model.stages)
    (lower : Finset κ)
    (hlower : remainingUpperWindows model.windows model.owner model.stages = lower)
    (h : History model.DrawPool model.stages × History model.UniformPool model.stages) :
    model.cellValue table model.stages h =
      ‖(upperUniformLaw model.length model.length_pos).complex (fun x =>
        upperCopyProduct (model.copies model.stages h.1)
          (fun z => ∏ j ∈ lower, model.cellWindow table j z)
          ((model.state model.stages h.2).eval (upperPoolInput model.length x)))‖ := by
  simp only [cellValue, stageTwist, if_neg (Nat.ne_of_gt hpos),
    Polynomial.eval_zero, e_zero, one_mul, hlower]

set_option backward.isDefEq.respectTransparency false in
/-- Paper: b:sp-iteration and b:thm-window-transfer. Actual cell populations obey the original
causal stage estimate with the same StageRegular geometry, kernel, future
uniforms, signed copies, and stageError. Only assigned finite cells are
unit; every surviving finite cell may be merely bounded by one. -/
theorem cell_stage_elimination (table : κ → ℕ → ℂ) (n : ℕ) (hn : n < model.stages)
    (d : History model.DrawPool n) (u : History model.UniformPool n)
    (regular : model.StageRegular n d u)
    (hQretained : ∀ j ∈ remainingUpperWindows model.windows model.owner (n + 1),
      0 < model.windowRadix j)
    (hbound : ∀ j ∈ remainingUpperWindows model.windows model.owner (n + 1),
      ∀ v, v < model.windowRadix j → ‖table j v‖ ≤ 1)
    (hunit : ∀ j ∈ assignedUpperWindows model.windows model.owner n,
      ∀ v, v < model.windowRadix j → ‖table j v‖ = 1) :
    model.cellValue table n (d,u) ^ (2 ^ model.directions n) ≤
      (model.kernel n d u).real (fun draw => (model.uniforms n).real (fun y =>
        model.cellValue table (n + 1) ((d,draw),(u,y)))) + model.stageError n d u := by
  let family := model.family n d u
  let copies := model.copies n d
  let state := model.state n u
  let V (z : ℤ) := ∏ j ∈ remainingUpperWindows model.windows model.owner (n + 1), model.cellWindow table j z
  have hcoefficient := model.state_current_coefficient n u regular.fresh
  have h := upper_cell_population_selected_twist model.length model.length_pos state (model.current n) copies
    model.windows model.owner n model.windowRadix model.comparisonBase table hQretained hbound hunit
    model.polynomial model.polynomial_degree model.modulus model.radix_ge (model.drawLength_pos n)
    regular.interval model.degree_pos (model.stageTwist n) (model.stageTwist_degree n)
    (model.directions_pos n) regular.cardinality regular.margin (model.futureRadius n)
    (model.futureRadius_ge n) regular.future regular.radix_ge regular.radix_le regular.comparison regular.size regular.affine
  dsimp only at h
  have hlen : (List.ofFn family).length = model.directions n := List.length_ofFn
  let f (pairs : Fin (model.directions n) → Fin (model.drawLength n) × Fin (model.drawLength n)) : ℝ :=
    (upperUniformLaw model.length model.length_pos).real (fun y =>
      ‖(upperUniformLaw model.length model.length_pos).complex (fun x =>
        upperCopyProduct (expandedUpperCopies copies (model.step n) (fun i => drawDifference (pairs i))) V
          ((state.fix (model.current n) ((y (model.current n)).val : ℤ)).eval (upperPoolInput model.length x)))‖)
  have hdist :
      (drawProductLaw (List.ofFn family)).real (fun draw =>
        (upperUniformLaw model.length model.length_pos).real (fun y =>
          ‖(upperUniformLaw model.length model.length_pos).complex (fun x =>
            upperCopyProduct (expandedUpperCopies copies (state.coefficient (model.current n)) (drawVector draw)) V
              ((state.fix (model.current n) ((y (model.current n)).val : ℤ)).eval (upperPoolInput model.length x)))‖)) =
        (FiniteLaw.independent (fun i => (family i).prod (family i))).real f := by
    have href := drawProductLaw_ofFn_real family f
    rw [← href]
    apply congrArg (FiniteLaw.real _)
    funext draw
    apply congrArg (FiniteLaw.real _)
    funext y
    congr 1
    apply congrArg (FiniteLaw.complex _)
    funext x
    rw [expandedUpperCopies_reindex hlen, drawVector_eq_pairVector]
    change upperCopyProduct (expandedUpperCopies copies (state.coefficient (model.current n)) _) V _ = _
    rw [hcoefficient]
  have hkernel : (model.kernel n d u).real (fun draw => (model.uniforms n).real (fun y =>
        model.cellValue table (n + 1) ((d,draw),(u,y)))) =
      (FiniteLaw.independent (fun i => (family i).prod (family i))).real f := by
    rw [kernel, dif_pos hn, upperStagePoolLaw_real]
    apply congrArg (FiniteLaw.real _)
    funext pairs
    apply congrArg (FiniteLaw.real _)
    funext y
    simp only [cellValue, stageTwist, if_neg (by omega : n + 1 ≠ 0), Polynomial.eval_zero, e_zero, one_mul]
    congr 1
    apply congrArg (FiniteLaw.complex _)
    funext x
    simp only [copies, UpperIterationModel.copies, upperHistoryCopies, state, UpperIterationModel.state,
      upperHistoryState, readDraw, upperDrawPoolVector_current]
    rfl
  rw [hkernel]
  dsimp only [family, UpperIterationModel.family, copies, state, assigned, V, cellWindow] at hdist h
  with_unfolding_all rw [hdist] at h
  simpa only [List.length_ofFn, stageError, family, UpperIterationModel.family, copies, state,
    assigned, V, cellWindow, cellValue, add_assoc] using h

end UpperIterationModel
end GelfondSarnak.Local
