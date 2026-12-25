module

public import GelfondSarnak.Local.PopulationLowerWindows
public import GelfondSarnak.Local.UpperHistory

@[expose] public section

/-! # Original cube signs depend only on their finite pattern -/

set_option autoImplicit false
noncomputable section
namespace GelfondSarnak.Local
open Probability

/-- The exact number of conjugations in a chronological original cube pattern. -/
def upperCopyParity (directions : ℕ → ℕ) : (n : ℕ) → UpperCopyIndex directions n → ℕ
  | 0, _ => 0
  | n + 1, pair => upperCopyParity directions n pair.1 + pair.2.card

/-- A fixed zero-offset representative carrying all and only the original pattern signs. -/
def upperPatternCopies (directions : ℕ → ℕ) (n : ℕ) (copy : UpperCopyIndex directions n) : UpperCopy :=
  ⟨0, upperCopyParity directions n copy⟩

/-- Paper: b:sp-iteration. Original conjugation signs are independent of every draw, step and input
coefficient. -/
theorem upperHistoryCopies_parity {δ : Type*} (directions : ℕ → ℕ) (D : ℕ → ℤ)
    (read : (n : ℕ) → δ → Fin (directions n) → ℤ) (n : ℕ)
    (h : History δ n) (copy : UpperCopyIndex directions n) :
    (upperHistoryCopies directions D read n h copy).parity = upperCopyParity directions n copy := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (upperHistoryCopies directions D read n h.1 copy.1).parity + copy.2.card = _
    rw [ih]
    rfl

/-- Paper: b:sp-lowform. All retained digit weights are fixed before the original integration
variables. -/
theorem retainedPopulationWeights_history {shape : Targets.LocalShape} {fixed : Targets.LocalFixed shape}
    {N : ℝ} (grid : Targets.LocalGrid fixed (Parameters.localEpsilon fixed) N) (weights : Targets.LocalWeights shape)
    {δ : Type*} (directions : ℕ → ℕ) (D : ℕ → ℤ)
    (read : (n : ℕ) → δ → Fin (directions n) → ℤ) (n : ℕ) (h : History δ n) :
    retainedPopulationWeights grid (upperHistoryCopies directions D read n h) weights =
      retainedPopulationWeights grid (upperPatternCopies directions n) weights := by
  funext p digit
  simp only [retainedPopulationWeights, upperHistoryCopies_parity, upperPatternCopies]

/-- Paper: b:sp-lowform. Every discarded digit weight likewise depends only on its original finite
pattern and label. -/
theorem discardedPopulationWeights_history {shape : Targets.LocalShape} {fixed : Targets.LocalFixed shape}
    {N : ℝ} (grid : Targets.LocalGrid fixed (Parameters.localEpsilon fixed) N) (weights : Targets.LocalWeights shape)
    {δ : Type*} (directions : ℕ → ℕ) (D : ℕ → ℤ)
    (read : (n : ℕ) → δ → Fin (directions n) → ℤ) (n : ℕ) (h : History δ n) :
    discardedPopulationWeights grid (upperHistoryCopies directions D read n h) weights =
      discardedPopulationWeights grid (upperPatternCopies directions n) weights := by
  funext p digit
  simp only [discardedPopulationWeights, upperHistoryCopies_parity, upperPatternCopies]

end GelfondSarnak.Local
