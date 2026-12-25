module

public import GelfondSarnak.Local.OriginalWindowFactors
public import GelfondSarnak.Local.UpperCopies

@[expose] public section

/-! # Exact signed digit weights on every original cube copy -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Local

open Classical Parameters Targets

/-- The original conjugation count acts by a real sign on every digit weight. -/
def signedDigitWeight (parity : ℕ) (w : ℕ → ℝ) : ℕ → ℝ :=
  fun digit => (-1 : ℝ) ^ parity * w digit

/-- Paper: b:sp-iteration. Zero conjugations leave the exact original digit weight unchanged. -/
@[simp] theorem signedDigitWeight_zero (w : ℕ → ℝ) : signedDigitWeight 0 w = w := by
  funext digit
  change (-1 : ℝ) ^ 0 * w digit = w digit
  simp

/-- Paper: b:sp-iteration. Opposite cube faces negate every digit weight exactly. -/
theorem signedDigitWeight_succ (parity : ℕ) (w : ℕ → ℝ) :
    signedDigitWeight (parity + 1) w = fun digit => -signedDigitWeight parity w digit := by
  funext digit
  simp only [signedDigitWeight, pow_succ]
  ring

/-- Paper: b:sp-iteration. The two original signs combine by addition of their exact conjugation
counts. -/
theorem signedDigitWeight_add (a b : ℕ) (w : ℕ → ℝ) :
    signedDigitWeight a (signedDigitWeight b w) = signedDigitWeight (a + b) w := by
  funext digit
  simp only [signedDigitWeight, pow_add]
  ring

/-- Paper: b:sp-lowform. Signing a normalized digit weight preserves its zero-digit normalization.
-/
theorem signedDigitWeight_at_zero (parity : ℕ) (w : ℕ → ℝ) (hw : w 0 = 0) :
    signedDigitWeight parity w 0 = 0 := by
  simp [signedDigitWeight, hw]

/-- Paper: b:sp-iteration, b:sp-lowform. A copied conjugated digit window is exactly the same window
with its signed digit weight. -/
theorem conjugatePow_digitWindow (parity q Q : ℕ) (w : ℕ → ℝ) (x : ℝ) :
    conjugatePow parity (digitWindow q Q w x) = digitWindow q Q (signedDigitWeight parity w) x := by
  induction parity with
  | zero => rw [conjugatePow, signedDigitWeight_zero]
  | succ parity ih =>
    rw [conjugatePow, ih, signedDigitWeight_succ, digitWindow_neg]

/-- Paper: b:mb-defect, b:sp-lowform. Every cube sign preserves the original reference carry defect
exactly. -/
theorem carryDefect_signedDigitWeight (q parity : ℕ) (w : ℕ → ℝ) :
    carryDefect q (signedDigitWeight parity w) = carryDefect q w := by
  induction parity with
  | zero => rw [signedDigitWeight_zero]
  | succ parity ih => rw [signedDigitWeight_succ, carryDefect_neg, ih]

/-- Paper: b:sp-iteration, b:sp-lowform. The original group sign and all upper cube conjugations
give exactly the final copied digit weight, with the original polynomial and height unchanged. -/
theorem conjugatePow_originalWindowFunction {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) (weights : LocalWeights shape) (datum : LocalDatum shape)
    (j : OriginalWindowIndex shape) (z : ℤ) (parity : ℕ) :
    conjugatePow parity (originalWindowFunction fixed epsilon N weights datum j z) =
      digitWindow (shape.base j.1.2.1) (localBaseRadix fixed epsilon N j.1.2.1)
        (signedDigitWeight (parity + j.1.1.val) (weights j.1.2.1 j.1.2.2))
        ((datum.polynomial j.1).eval (z : ℝ) / (localBaseRadix fixed epsilon N j.1.2.1 : ℝ) ^ j.2) := by
  change conjugatePow parity (digitWindow _ _ (signedDigitWeight j.1.1.val _) _) = _
  rw [conjugatePow_digitWindow, signedDigitWeight_add]

end GelfondSarnak.Local
