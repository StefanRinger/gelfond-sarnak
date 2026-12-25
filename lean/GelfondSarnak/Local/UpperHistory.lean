module

public import GelfondSarnak.Local.UpperPopulation
public import GelfondSarnak.Probability.CoordinatePool
public import GelfondSarnak.Probability.UniformHistories

@[expose] public section

/-! # The literal upper copies and affine input at every original prefix -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Probability

/-- The actual cube copies depend only on preceding draws, in their original order. -/
def upperHistoryCopies {δ : Type*} (directions : ℕ → ℕ) (D : ℕ → ℤ)
    (read : (n : ℕ) → δ → Fin (directions n) → ℤ) :
    (n : ℕ) → History δ n → UpperCopyIndex directions n → UpperCopy
  | 0, _, _ => ⟨0, 0⟩
  | n + 1, h, pair => expandedUpperCopies (upperHistoryCopies directions D read n h.1)
      (D n) (read n h.2) pair

/-- Paper: b:sp-iteration. Each chronological draw expands the exact preceding copies and retains
all original displacements. -/
theorem upperHistoryCopies_next {δ : Type*} (directions : ℕ → ℕ) (D : ℕ → ℤ)
    (read : (n : ℕ) → δ → Fin (directions n) → ℤ) (n : ℕ)
    (h : History δ n) (draw : δ) (V : ℤ → ℂ) (X y : ℤ) :
    complexCube (fun z => upperCopyProduct (upperHistoryCopies directions D read n h) V (X + D n * z))
      (read n draw) y =
      upperCopyProduct (upperHistoryCopies directions D read (n + 1) (h, draw)) V (X + D n * y) :=
  complexCube_upperCopyProduct _ _ _ _ _ _

/-- Paper: b:sp-iteration. Before the first draw the original factor is unchanged. -/
theorem upperHistoryCopies_initial {δ : Type*} (directions : ℕ → ℕ) (D : ℕ → ℤ)
    (read : (n : ℕ) → δ → Fin (directions n) → ℤ) (V : ℤ → ℂ) (X : ℤ) :
    upperCopyProduct (upperHistoryCopies directions D read 0 PUnit.unit) V X = V X := by
  have hc : Fintype.card (UpperCopyIndex directions 0) = 1 := by
    simpa [upperDirectionTotal] using upperCopyIndex_card directions 0
  simp [upperCopyProduct, upperHistoryCopies, conjugatePow, hc]

/-- A literal integer affine form for all not-yet-fixed leaf coordinates. -/
structure UpperLinearState (κ : Type*) where
  origin : ℤ
  coefficient : κ → ℤ

/-- Evaluate the unchanged affine form on integer coordinates. -/
def UpperLinearState.eval {κ : Type*} [Fintype κ] (state : UpperLinearState κ) (x : κ → ℤ) : ℤ :=
  state.origin + ∑ j, state.coefficient j * x j

/-- Fix one original coordinate and remove only that coordinate from the future affine form. -/
def UpperLinearState.fix {κ : Type*} [DecidableEq κ] (state : UpperLinearState κ) (j : κ) (value : ℤ) : UpperLinearState κ where
  origin := state.origin + state.coefficient j * value
  coefficient := Function.update state.coefficient j 0

/-- Paper: b:sp-aff, b:sp-iteration. The present coordinate is split off exactly, with no bound or
approximation. -/
theorem UpperLinearState.eval_split {κ : Type*} [Fintype κ] [DecidableEq κ]
    (state : UpperLinearState κ) (j : κ) (x : κ → ℤ) :
    state.eval x = (state.fix j 0).eval x + state.coefficient j * x j := by
  unfold eval fix
  rw [← Finset.add_sum_erase Finset.univ (fun i => state.coefficient i * x i) (Finset.mem_univ j)]
  rw [← Finset.add_sum_erase Finset.univ
    (fun i => Function.update state.coefficient j 0 i * x i) (Finset.mem_univ j)]
  simp only [Function.update_self, zero_mul, mul_zero, add_zero, zero_add]
  have heq : ∑ i ∈ Finset.univ.erase j, Function.update state.coefficient j 0 i * x i =
      ∑ i ∈ Finset.univ.erase j, state.coefficient i * x i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.mem_erase.1 hi).1]
  rw [heq]
  ring

/-- Paper: b:sp-iteration. Fixing a coordinate is exactly substituting its original integer value.
-/
theorem UpperLinearState.eval_fix {κ : Type*} [Fintype κ] [DecidableEq κ]
    (state : UpperLinearState κ) (j : κ) (value : ℤ) (x : κ → ℤ) :
    (state.fix j value).eval x = state.eval (Function.update x j value) := by
  rw [state.eval_split j (Function.update x j value)]
  simp only [Function.update_self]
  have heq : (state.fix j 0).eval (Function.update x j value) = (state.fix j 0).eval x := by
    unfold eval fix
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i = j
    · subst i
      simp
    · simp [Function.update_of_ne hi]
  rw [heq]
  unfold eval fix
  simp only [mul_zero, add_zero]
  ring

/-- Paper: b:sp-iteration. The next prefix evaluates at the precise current affine input plus its
freshly sampled coordinate. -/
theorem UpperLinearState.eval_fix_split {κ : Type*} [Fintype κ] [DecidableEq κ]
    (state : UpperLinearState κ) (j : κ) (value : ℤ) (x : κ → ℤ) :
    (state.fix j value).eval x = (state.fix j 0).eval x + state.coefficient j * value := by
  unfold eval fix
  simp only [mul_zero, add_zero]
  ring

/-- Paper: b:sp-iteration. Fixing a leaf cannot change any other actual step. -/
theorem UpperLinearState.fix_coefficient {κ : Type*} [DecidableEq κ] (state : UpperLinearState κ) {i j : κ}
    (hij : i ≠ j) (value : ℤ) : (state.fix j value).coefficient i = state.coefficient i :=
  Function.update_of_ne hij _ _

/-- The future affine form evolves only with the past uniform coordinates. -/
def upperHistoryState {κ : Type*} [DecidableEq κ] {υ : Type*} (coordinate : ℕ → κ)
    (read : (n : ℕ) → υ → ℤ) (initial : UpperLinearState κ) :
    (n : ℕ) → History υ n → UpperLinearState κ
  | 0, _ => initial
  | n + 1, h => (upperHistoryState coordinate read initial n h.1).fix (coordinate n) (read n h.2)

/-- Paper: b:sp-iteration. Every still-future step is the original step, independently of all
earlier uniform variables. -/
theorem upperHistoryState_future_coefficient {κ : Type*} [DecidableEq κ] {υ : Type*} (coordinate : ℕ → κ)
    (read : (n : ℕ) → υ → ℤ) (initial : UpperLinearState κ) (n : ℕ)
    (h : History υ n) (j : κ) (hfresh : ∀ i, i < n → coordinate i ≠ j) :
    (upperHistoryState coordinate read initial n h).coefficient j = initial.coefficient j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [upperHistoryState, UpperLinearState.fix_coefficient _ (Ne.symm (hfresh n (by omega)))]
    exact ih h.1 (fun i hi => hfresh i (by omega))

end GelfondSarnak.Local
