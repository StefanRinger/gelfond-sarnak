module

public import GelfondSarnak.Local.OriginalUpperModel
public import GelfondSarnak.Local.UpperFrozenSamples

@[expose] public section

/-! # The final original pool is precisely the unchanged inner interval -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators
namespace GelfondSarnak.Local
open Parameters Targets Probability

/-- Paper: b:sp-iteration. When all other coefficients vanish, the original pooled average is
exactly the original remaining interval average. -/
theorem upperUniformLaw_single_variable {κ : Type*} [Fintype κ] [DecidableEq κ]
    (length : κ → ℕ) (hpos : ∀ j, 0 < length j) (state : UpperLinearState κ) (j : κ)
    (hzero : ∀ i, i ≠ j → state.coefficient i = 0) (f : ℤ → ℂ) :
    (upperUniformLaw length hpos).complex (fun x => f (state.eval (upperPoolInput length x))) =
      intervalMean 0 (length j) (fun t => f (state.origin + state.coefficient j * t)) := by
  have heval (x : UpperUniformPool length) :
      state.eval (upperPoolInput length x) = state.origin + state.coefficient j * (x j).val := by
    unfold UpperLinearState.eval
    congr 1
    exact Finset.sum_eq_single j (by intro i _ hij; simp only [hzero i hij, zero_mul]) (by simp)
  simp_rw [heval]
  rw [intervalMean_eq_uniform 0 (hpos j)]
  simp only [zero_add]
  unfold upperUniformLaw
  exact FiniteLaw.independentPi_reader_complex (α := fun i : κ => Fin (length i))
    (fun i => letI : Nonempty (Fin (length i)) := ⟨⟨0,hpos i⟩⟩; FiniteLaw.uniform (Fin (length i))) j
    (fun y => f (state.origin + state.coefficient j * (y.val : ℤ)))

/-- Paper: b:sp-iteration. All original leaf coordinates have zero future coefficient at the end of
the actual original schedule. -/
theorem originalUpperModel_terminal_leaf_coefficient {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (weights : LocalWeights shape) (datum : LocalDatum shape) (x : ℕ → ℤ)
    (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
    (u : History.{0,0} (originalUpperModel fixed hs grid weights datum x hQ).UniformPool (leafCount fixed))
    (e : Fin (leafCount fixed)) :
    ((originalUpperModel fixed hs grid weights datum x hQ).state (leafCount fixed) u).coefficient e.succ = 0 := by
  have hh := upperHistoryState_past_coefficient (originalUpperCurrent fixed)
    (fun n (y : UpperUniformPool (originalUpperPoolLength fixed N)) =>
      ((y (originalUpperCurrent fixed n)).val : ℤ))
    (originalUpperState fixed hs grid datum x) (leafCount fixed) u e.val e.isLt
  simpa only [originalUpperCurrent_eq fixed e.val e.isLt, UpperIterationModel.state, originalUpperModel] using hh

/-- Paper: b:sp-iteration. The last untouched inner coordinate still has its original coefficient d.
-/
theorem originalUpperModel_terminal_inner_coefficient {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (weights : LocalWeights shape) (datum : LocalDatum shape) (x : ℕ → ℤ)
    (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
    (u : History.{0,0} (originalUpperModel fixed hs grid weights datum x hQ).UniformPool (leafCount fixed)) :
    ((originalUpperModel fixed hs grid weights datum x hQ).state (leafCount fixed) u).coefficient (0 : OriginalUpperPoolIndex fixed) = (datum.step : ℤ) := by
  change (upperHistoryState (originalUpperCurrent fixed)
    (fun n (y : UpperUniformPool (originalUpperPoolLength fixed N)) =>
      ((y (originalUpperCurrent fixed n)).val : ℤ))
    (originalUpperState fixed hs grid datum x) (leafCount fixed) u).coefficient
      (0 : OriginalUpperPoolIndex fixed) = _
  apply upperHistoryState_future_coefficient
  intro i hi
  rw [originalUpperCurrent_eq fixed i hi]
  exact Fin.succ_ne_zero _

/-- Paper: b:sp-iteration. The terminal mean is the literal original t-interval mean of the
surviving signed lower copies. Every other original uniform coordinate is integrated out exactly. -/
theorem originalUpperModel_terminal_interval {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (weights : LocalWeights shape) (datum : LocalDatum shape) (x : ℕ → ℤ)
    (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N) (hK : 0 < leafCount fixed)
    (hheight : ∀ a, grid.lowerHeight a ≤ localUpperHeight fixed (localEpsilon fixed) N a)
    (d : History.{0,0} (originalUpperModel fixed hs grid weights datum x hQ).DrawPool (leafCount fixed))
    (u : History.{0,0} (originalUpperModel fixed hs grid weights datum x hQ).UniformPool (leafCount fixed)) :
    let model := originalUpperModel fixed hs grid weights datum x hQ
    model.value (leafCount fixed) (d,u) =
      ‖intervalMean 0 (localInnerLength fixed (localEpsilon fixed) N)
        (fun t => upperCopyProduct (model.copies (leafCount fixed) d)
          (fun z => ∏ j ∈ originalLowerWindows grid,
            originalWindowFunction fixed (localEpsilon fixed) N weights datum j z)
          ((model.state (leafCount fixed) u).origin + (datum.step : ℤ) * t))‖ := by
  let model := originalUpperModel fixed hs grid weights datum x hQ
  have hz (j : OriginalUpperPoolIndex fixed) (hj : j ≠ 0) :
      (model.state (leafCount fixed) u).coefficient j = 0 := by
    cases j using Fin.cases with
    | zero => exact (hj rfl).elim
    | succ e => exact originalUpperModel_terminal_leaf_coefficient fixed hs grid weights datum x hQ u e
  have ht := model.value_terminal hK (originalLowerWindows grid)
    (originalUpperModel_terminal_windows fixed hs grid weights datum x hQ hheight) (d,u)
  have hh := upperUniformLaw_single_variable (originalUpperPoolLength fixed N)
    (originalUpperPoolLength_pos fixed N) (model.state (leafCount fixed) u)
    (0 : OriginalUpperPoolIndex fixed) hz
    (fun z => upperCopyProduct (model.copies (leafCount fixed) d)
      (fun z => ∏ j ∈ originalLowerWindows grid, model.window j z) z)
  rw [originalUpperModel_terminal_inner_coefficient fixed hs grid weights datum x hQ u] at hh
  exact ht.trans (congrArg (fun z : ℂ => ‖z‖) hh)

end GelfondSarnak.Local
