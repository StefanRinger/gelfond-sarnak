module

public import GelfondSarnak.Local.UpperHistory
public import GelfondSarnak.Differencing.Interval

@[expose] public section

/-! # Exact original uniform pools for the upper elimination -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The dependent product of the original zero-based integer intervals. -/
abbrev UpperUniformPool (length : κ → ℕ) := (j : κ) → Fin (length j)

/-- Read the original finite sample as its unchanged integer tuple. -/
def upperPoolInput (length : κ → ℕ) (x : UpperUniformPool length) (j : κ) : ℤ := (x j).val

/-- The actual independent uniform interval law, before any prefix is fixed. -/
def upperUniformLaw (length : κ → ℕ) (hpos : ∀ j, 0 < length j) : FiniteLaw (UpperUniformPool length) :=
  FiniteLaw.independentPi (fun j =>
    letI : Nonempty (Fin (length j)) := ⟨⟨0,hpos j⟩⟩
    FiniteLaw.uniform (Fin (length j)))

/-- Paper: b:sp-iteration. Resampling a pooled coordinate changes precisely its original integer
input. -/
theorem upperPoolInput_update (length : κ → ℕ) (x : UpperUniformPool length)
    (j : κ) (y : Fin (length j)) :
    upperPoolInput length (Function.update x j y) = Function.update (upperPoolInput length x) j (y.val : ℤ) := by
  funext i
  by_cases hi : i = j
  · subst i
    simp [upperPoolInput]
  · simp [upperPoolInput, Function.update_of_ne hi]

/-- Paper: b:sp-iteration. The present uniform average is exposed exactly while all future averages
stay inside the same complex mean. -/
theorem upperUniformLaw_resample (length : κ → ℕ) (hpos : ∀ j, 0 < length j)
    (state : UpperLinearState κ) (j : κ) (f : ℤ → ℂ) :
    (upperUniformLaw length hpos).complex (fun x => f (state.eval (upperPoolInput length x))) =
      (upperUniformLaw length hpos).complex (fun x =>
        intervalMean 0 (length j) (fun y => f ((state.fix j 0).eval (upperPoolInput length x) + state.coefficient j * y))) := by
  unfold upperUniformLaw
  rw [FiniteLaw.independentPi_resample_complex _ j]
  apply congrArg (FiniteLaw.complex _)
  funext x
  rw [intervalMean_eq_uniform 0 (hpos j)]
  apply congrArg (FiniteLaw.complex _)
  funext y
  rw [upperPoolInput_update, ← state.eval_fix, state.eval_fix_split]
  simp only [zero_add]

/-- Paper: b:sp-iteration. Reading the current coordinate of a fresh pool gives exactly its original
interval distribution. -/
theorem upperUniformLaw_coordinate_real (length : κ → ℕ) (hpos : ∀ j, 0 < length j)
    (j : κ) (f : Fin (length j) → ℝ) :
    (upperUniformLaw length hpos).real (fun x => f (x j)) =
      letI : Nonempty (Fin (length j)) := ⟨⟨0,hpos j⟩⟩
      (FiniteLaw.uniform (Fin (length j))).real f :=
  FiniteLaw.independentPi_reader_real _ _ _

/-- Paper: b:sp-iteration. The sampled uniform value produces exactly the next actual cube
population, with no future average moved outside the modulus. -/
theorem upper_population_cube_update {ι : Type*} [Fintype ι] {a : ℕ}
    (length : κ → ℕ) (hpos : ∀ j, 0 < length j) (state : UpperLinearState κ) (j : κ)
    (copies : ι → UpperCopy) (b : Fin a → ℤ) (V : ℤ → ℂ) :
    (letI : Nonempty (Fin (length j)) := ⟨⟨0,hpos j⟩⟩;
      (FiniteLaw.uniform (Fin (length j))).real (fun y =>
        ‖(upperUniformLaw length hpos).complex (fun x =>
          complexCube (fun z => upperCopyProduct copies V
            ((state.fix j 0).eval (upperPoolInput length x) + state.coefficient j * z)) b (y.val : ℤ))‖)) =
      (upperUniformLaw length hpos).real (fun y =>
        ‖(upperUniformLaw length hpos).complex (fun x =>
          upperCopyProduct (expandedUpperCopies copies (state.coefficient j) b) V
            ((state.fix j ((y j).val : ℤ)).eval (upperPoolInput length x)))‖) := by
  letI : Nonempty (Fin (length j)) := ⟨⟨0,hpos j⟩⟩
  trans (FiniteLaw.uniform (Fin (length j))).real (fun y =>
    ‖(upperUniformLaw length hpos).complex (fun x =>
      upperCopyProduct (expandedUpperCopies copies (state.coefficient j) b) V
        ((state.fix j (y.val : ℤ)).eval (upperPoolInput length x)))‖)
  · apply congrArg (FiniteLaw.real _)
    funext y
    congr 1
    apply congrArg (FiniteLaw.complex _)
    funext x
    rw [complexCube_upperCopyProduct, state.eval_fix_split j (y.val : ℤ)]
  · exact (upperUniformLaw_coordinate_real length hpos j _).symm

end GelfondSarnak.Local
