module

public import GelfondSarnak.Local.UpperFrozenInputs
public import GelfondSarnak.Local.UpperIterationModel

@[expose] public section

/-! # The finite original sample behind every frozen upper input -/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Local

open Classical Probability

/-- Freeze the actual finite sample coordinates in their original chronological order. -/
def upperFrozenSample {κ : Type*} [DecidableEq κ] (coordinate : ℕ → κ) (length : κ → ℕ) :
    (n : ℕ) → History (UpperUniformPool length) n → UpperUniformPool length → UpperUniformPool length
  | 0, _, x => x
  | n + 1, h, x => Function.update (upperFrozenSample coordinate length n h.1 x) (coordinate n) (h.2 (coordinate n))

/-- Paper: b:sp-aff, b:sp-iteration. Reading the finite frozen original sample gives exactly the
proved frozen integer input, without any rounding or enlarged box. -/
theorem upperFrozenSample_reader {κ : Type*} [Fintype κ] [DecidableEq κ]
    (coordinate : ℕ → κ) (length : κ → ℕ) (n : ℕ)
    (h : History (UpperUniformPool length) n) (x : UpperUniformPool length) :
    upperPoolInput length (upperFrozenSample coordinate length n h x) =
      upperFrozenInput coordinate (fun n y => ((y (coordinate n)).val : ℤ)) n h (upperPoolInput length x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [upperFrozenSample, upperPoolInput_update, ih]; rfl

/-- Paper: b:sp-aff, b:sp-iteration. Every still-future finite original coordinate remains exactly
its supplied value. -/
theorem upperFrozenSample_fresh {κ : Type*} [DecidableEq κ]
    (coordinate : ℕ → κ) (length : κ → ℕ) (n : ℕ)
    (h : History (UpperUniformPool length) n) (x : UpperUniformPool length) (j : κ)
    (hfresh : ∀ i, i < n → coordinate i ≠ j) :
    upperFrozenSample coordinate length n h x j = x j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [upperFrozenSample, Function.update_of_ne (Ne.symm (hfresh n (by omega)))]
    exact ih h.1 (fun i hi => hfresh i (by omega))

namespace UpperIterationModel
variable {κ : Type*} (model : UpperIterationModel κ)

/-- The genuine finite frozen tuple with only the current original coordinate set to zero. -/
def deletedFrozenSample (n : ℕ) (u : History model.UniformPool n) (z : model.UniformPool) : model.UniformPool :=
  upperFrozenSample model.current model.length n u
    (Function.update z (model.current n) ⟨0, model.length_pos (model.current n)⟩)

/-- Paper: b:sp-aff, b:sp-iteration. The present-coordinate-deleted state is exactly the original
affine state at the actual finite frozen sample. -/
theorem deletedFrozenSample_eval (n : ℕ) (u : History model.UniformPool n) (z : model.UniformPool)
    (hfresh : ∀ i j, i < j → j < n → model.current i ≠ model.current j) :
    ((model.state n u).fix (model.current n) 0).eval (upperPoolInput model.length z) =
      model.original.eval (upperPoolInput model.length (model.deletedFrozenSample n u z)) := by
  rw [UpperLinearState.eval_fix]
  change (upperHistoryState model.current (fun n y => ((y (model.current n)).val : ℤ)) model.original n u).eval _ = _
  rw [upperHistoryState_eval_original _ _ _ n u _ hfresh]
  rw [deletedFrozenSample, upperFrozenSample_reader, upperPoolInput_update]
  rfl

/-- Paper: b:sp-aff, b:sp-iteration. The deleted frozen sample has current integer coordinate
exactly zero. -/
theorem deletedFrozenSample_current (n : ℕ) (u : History model.UniformPool n) (z : model.UniformPool)
    (hfresh : ∀ i, i < n → model.current i ≠ model.current n) :
    ((model.deletedFrozenSample n u z) (model.current n)).val = 0 := by
  rw [deletedFrozenSample, upperFrozenSample_fresh _ _ _ _ _ _ hfresh, Function.update_self]

end UpperIterationModel
end GelfondSarnak.Local
