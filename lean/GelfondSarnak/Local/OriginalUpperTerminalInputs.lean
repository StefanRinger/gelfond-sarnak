module

public import GelfondSarnak.Local.OriginalUpperTerminal
public import GelfondSarnak.Local.OriginalPoolFubini

@[expose] public section

/-! # The terminal origin is an actual original finite input sample -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators
namespace GelfondSarnak.Local
open Parameters Targets Probability

/-- The actual terminal original leaf sample, with the untouched inner coordinate set to zero. -/
def originalUpperTerminalSample {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (u : History.{0,0} (UpperUniformPool (originalUpperPoolLength fixed N)) (leafCount fixed)) :
    UpperUniformPool (originalUpperPoolLength fixed N) :=
  upperFrozenSample (originalUpperCurrent fixed) (originalUpperPoolLength fixed N) (leafCount fixed) u
    (fun j => ⟨0, originalUpperPoolLength_pos fixed N j⟩)

/-- Paper: b:sp-iteration. The terminal finite sample has inner coordinate zero because no original
upper stage touches it. -/
theorem originalUpperTerminalSample_zero {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (u : History.{0,0} (UpperUniformPool (originalUpperPoolLength fixed N)) (leafCount fixed)) :
    (originalUpperTerminalSample fixed N u (0 : OriginalUpperPoolIndex fixed)).val = 0 := by
  unfold originalUpperTerminalSample
  rw [upperFrozenSample_fresh]
  intro i hi
  rw [originalUpperCurrent_eq fixed i hi]
  exact Fin.succ_ne_zero _

/-- Paper: b:sp-iteration. The terminal affine origin is exactly X' at the actual original frozen
finite leaf sample, with all original internal inputs unchanged. -/
theorem originalUpperModel_terminal_origin {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (weights : LocalWeights shape) (datum : LocalDatum shape) (x : ℕ → ℤ)
    (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
    (u : History.{0,0} (originalUpperModel fixed hs grid weights datum x hQ).UniformPool (leafCount fixed)) :
    ((originalUpperModel fixed hs grid weights datum x hQ).state (leafCount fixed) u).origin =
      actualTreeTranslation fixed hs grid datum (originalPoolInput fixed x
        (upperPoolInput (originalUpperPoolLength fixed N) (originalUpperTerminalSample fixed N u))) := by
  let read (n : ℕ) (y : UpperUniformPool (originalUpperPoolLength fixed N)) : ℤ :=
    ((y (originalUpperCurrent fixed n)).val : ℤ)
  have heval := upperHistoryState_eval_original (originalUpperCurrent fixed) read
    (originalUpperState fixed hs grid datum x) (leafCount fixed) u (fun _ => 0)
    (fun i j hij hj => originalUpperCurrent_fresh fixed hj i hij)
  have hsample := upperFrozenSample_reader (originalUpperCurrent fixed) (originalUpperPoolLength fixed N)
    (leafCount fixed) u (fun j => ⟨0, originalUpperPoolLength_pos fixed N j⟩)
  have horigin : ((originalUpperModel fixed hs grid weights datum x hQ).state (leafCount fixed) u).origin =
      (originalUpperState fixed hs grid datum x).eval
        (upperPoolInput (originalUpperPoolLength fixed N) (originalUpperTerminalSample fixed N u)) := by
    calc
      _ = (upperHistoryState (originalUpperCurrent fixed) read (originalUpperState fixed hs grid datum x)
          (leafCount fixed) u).eval (fun _ => 0) := by simp [UpperLinearState.eval, read, UpperIterationModel.state, originalUpperModel]
      _ = _ := heval.trans (congrArg (originalUpperState fixed hs grid datum x).eval hsample.symm)
  rw [originalUpperState_eval] at horigin
  simpa only [upperPoolInput, originalUpperTerminalSample_zero, Nat.cast_zero, mul_zero, add_zero] using horigin

/-- Paper: b:sp-iteration. The final norm is exactly the original lower-copy interval mean at an
actual original replaced finite sample. -/
theorem originalUpperModel_terminal_original_sample {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (weights : LocalWeights shape) (datum : LocalDatum shape) (v : OriginalTreeSample fixed N)
    (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N) (hK : 0 < leafCount fixed)
    (hheight : ∀ a, grid.lowerHeight a ≤ localUpperHeight fixed (localEpsilon fixed) N a)
    (d : History.{0,0} (originalUpperModel fixed hs grid weights datum (originalSampleInput fixed N v) hQ).DrawPool (leafCount fixed))
    (u : History.{0,0} (originalUpperModel fixed hs grid weights datum (originalSampleInput fixed N v) hQ).UniformPool (leafCount fixed)) :
    let model := originalUpperModel fixed hs grid weights datum (originalSampleInput fixed N v) hQ
    model.value (leafCount fixed) (d,u) =
      ‖intervalMean 0 (localInnerLength fixed (localEpsilon fixed) N)
        (fun t => upperCopyProduct (model.copies (leafCount fixed) d)
          (fun z => ∏ j ∈ originalLowerWindows grid,
            originalWindowFunction fixed (localEpsilon fixed) N weights datum j z)
          (actualTreeTranslation fixed hs grid datum
            (originalSampleInput fixed N (originalReplaceLeaves fixed N v (originalUpperTerminalSample fixed N u))) +
              (datum.step : ℤ) * t))‖ := by
  dsimp only
  with_unfolding_all rw [originalUpperModel_terminal_interval fixed hs grid weights datum (originalSampleInput fixed N v) hQ hK hheight d u]
  with_unfolding_all rw [originalUpperModel_terminal_origin fixed hs grid weights datum (originalSampleInput fixed N v) hQ u,
    originalReplaceLeaves_reader]

end GelfondSarnak.Local
