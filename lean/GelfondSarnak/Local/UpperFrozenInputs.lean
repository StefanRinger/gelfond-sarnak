module

public import GelfondSarnak.Local.UpperHistory
public import GelfondSarnak.Local.UpperPool

@[expose] public section

/-! # Exact original input tuples at every frozen uniform prefix -/

set_option autoImplicit false
noncomputable section
open Classical
namespace GelfondSarnak.Local
open Probability

/-- The actual integer tuple after the preceding uniform variables have been sampled. -/
def upperFrozenInput {κ υ : Type*} [DecidableEq κ]
    (coordinate : ℕ → κ) (read : (n : ℕ) → υ → ℤ) :
    (n : ℕ) → History υ n → (κ → ℤ) → (κ → ℤ)
  | 0, _, x => x
  | n + 1, h, x => Function.update (upperFrozenInput coordinate read n h.1 x) (coordinate n) (read n h.2)

/-- Paper: b:sp-iteration. A still-future input can be changed before or after freezing the earlier
original coordinates, with identical result. -/
theorem upperFrozenInput_update {κ υ : Type*} [DecidableEq κ]
    (coordinate : ℕ → κ) (read : (n : ℕ) → υ → ℤ) (n : ℕ) (h : History υ n)
    (x : κ → ℤ) (j : κ) (y : ℤ) (hfresh : ∀ i, i < n → coordinate i ≠ j) :
    upperFrozenInput coordinate read n h (Function.update x j y) =
      Function.update (upperFrozenInput coordinate read n h x) j y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [upperFrozenInput]
    rw [ih h.1 (fun i hi => hfresh i (by omega))]
    exact (Function.update_comm (hfresh n (by omega)) _ _ _).symm

/-- Paper: b:sp-aff, b:sp-iteration. The evolving prefix affine state is exactly the original affine
form evaluated on the actual frozen tuple. -/
theorem upperHistoryState_eval_original {κ υ : Type*} [Fintype κ] [DecidableEq κ]
    (coordinate : ℕ → κ) (read : (n : ℕ) → υ → ℤ) (initial : UpperLinearState κ)
    (n : ℕ) (h : History υ n) (x : κ → ℤ)
    (hfresh : ∀ i j, i < j → j < n → coordinate i ≠ coordinate j) :
    (upperHistoryState coordinate read initial n h).eval x =
      initial.eval (upperFrozenInput coordinate read n h x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [upperHistoryState, UpperLinearState.eval_fix]
    rw [ih h.1 _ (fun i j hij hj => hfresh i j hij (by omega))]
    rw [upperFrozenInput_update coordinate read n h.1 x (coordinate n) (read n h.2)
      (fun i hi => hfresh i n hi (by omega))]
    rfl

/-- Paper: b:sp-aff, b:sp-iteration. Every prefix made from original finite uniform coordinates
remains in the same original coordinate box, uniformly over all histories. -/
theorem upperFrozenInput_pool_bounds {κ : Type*} [Fintype κ] [DecidableEq κ]
    (coordinate : ℕ → κ) (length : κ → ℕ) (n : ℕ)
    (h : History (UpperUniformPool length) n) (x : UpperUniformPool length) (j : κ) :
    |(upperFrozenInput coordinate (fun n y => ((y (coordinate n)).val : ℤ)) n h (upperPoolInput length x) j : ℝ)| ≤ length j := by
  induction n with
  | zero =>
    change |(((x j).val : ℤ) : ℝ)| ≤ length j
    simp only [Int.cast_natCast]
    rw [abs_of_nonneg (show (0 : ℝ) ≤ (x j).val from Nat.cast_nonneg _)]
    exact_mod_cast (x j).isLt.le
  | succ n ih =>
    by_cases hj : j = coordinate n
    · subst j
      simp only [upperFrozenInput, Function.update_self, Int.cast_natCast]
      rw [abs_of_nonneg (show (0 : ℝ) ≤ (h.2 (coordinate n)).val from Nat.cast_nonneg _)]
      exact_mod_cast (h.2 (coordinate n)).isLt.le
    · rw [upperFrozenInput, Function.update_of_ne hj]
      exact ih h.1

/-- Paper: b:sp-iteration. Still-future original variables are read unchanged at every preceding
prefix. -/
theorem upperFrozenInput_fresh {κ υ : Type*} [DecidableEq κ]
    (coordinate : ℕ → κ) (read : (n : ℕ) → υ → ℤ) (n : ℕ) (h : History υ n)
    (x : κ → ℤ) (j : κ) (hfresh : ∀ i, i < n → coordinate i ≠ j) :
    upperFrozenInput coordinate read n h x j = x j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [upperFrozenInput, Function.update_of_ne (Ne.symm (hfresh n (by omega)))]
    exact ih h.1 (fun i hi => hfresh i (by omega))

end GelfondSarnak.Local
