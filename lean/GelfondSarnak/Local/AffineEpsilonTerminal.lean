import GelfondSarnak.Local.AffineEpsilonStep
import GelfondSarnak.Local.UpperCopyReindex
import GelfondSarnak.Probability.IndependentReindex

/-! # Actual affine terminal intervals at the supplied epsilon

The terminal values retain precisely the original outer sample and the
actual inner interval Q(epsilon)^300. Passing between recursive draw
lists and independent pairs changes neither law nor original factors.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets

/-- The literal original affine terminal mean at an original outer integer. -/
def affinePairTerminalAtEpsilon {shape : LocalShape} (fixed : LocalFixed shape)
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    (weights : LocalWeights shape) (datum : LocalDatum shape) {a : ℕ}
    (pairs : Fin a → AffineOriginalDrawSample fixed epsilon N ×
      AffineOriginalDrawSample fixed epsilon N) (x : ℤ) : ℝ :=
  ‖intervalMean 0 (localInnerLength fixed epsilon N) (fun t =>
    upperCopyProduct (expandedUpperCopies affineInitialCopy 1 (fun i => drawDifference (pairs i)))
      (fun z => ∏ j ∈ originalLowerWindows grid,
        originalWindowFunction fixed epsilon N weights datum j z)
      (x + (datum.step : ℤ) * t))‖

/-- Paper: b:sp-iteration, b:sp-lowform. The terminal affine pool
contains precisely the original t interval, with the original x sample fixed. -/
theorem affineTerminalValueAtEpsilon_interval {shape : LocalShape} (fixed : LocalFixed shape)
    {epsilon N : ℝ} (hN : 1 ≤ N) (grid : LocalGrid fixed epsilon N)
    (weights : LocalWeights shape) (datum : LocalDatum shape) {a : ℕ}
    (draw : DrawSamples (localRadix fixed epsilon N ^ 200) a)
    (y : UpperUniformPool (affinePoolLengthAtEpsilon fixed epsilon N)) :
    affineTerminalValueAtEpsilon fixed hN grid weights datum draw y =
      affinePairTerminalAtEpsilon fixed grid weights datum (drawPairVector draw) ((y 1).val : ℤ) := by
  unfold affineTerminalValueAtEpsilon affinePairTerminalAtEpsilon
  simp_rw [affineOriginalState_fix_eval, drawVector_eq_pairVector]
  congr 1
  let length := affinePoolLengthAtEpsilon fixed epsilon N
  let hpos := affinePoolLengthAtEpsilon_pos fixed epsilon hN
  let V (t : ℤ) := upperCopyProduct
    (expandedUpperCopies affineInitialCopy 1 (fun i => drawDifference (drawPairVector draw i)))
    (fun z => ∏ j ∈ originalLowerWindows grid,
      originalWindowFunction fixed epsilon N weights datum j z)
    ((y 1).val + (datum.step : ℤ) * t)
  change (upperUniformLaw length hpos).complex (fun x => V ((x 0).val : ℤ)) = intervalMean 0 _ V
  rw [upperUniformLaw_coordinate_complex length hpos 0 (fun x => V (x.val : ℤ))]
  have hT : 0 < localInnerLength fixed epsilon N := hpos 0
  rw [intervalMean_eq_uniform 0 hT V]
  simp only [zero_add]
  rfl

/-- Paper: b:sp-iteration, b:sp-lowform. Averaging the terminal
affine pool leaves exactly the original uniform outer x sample. -/
theorem affineTerminalValueAtEpsilon_outer {shape : LocalShape} (fixed : LocalFixed shape)
    {epsilon N : ℝ} (hN : 1 ≤ N) (grid : LocalGrid fixed epsilon N)
    (weights : LocalWeights shape) (datum : LocalDatum shape) {a : ℕ}
    (draw : DrawSamples (localRadix fixed epsilon N ^ 200) a) :
    (upperUniformLaw (affinePoolLengthAtEpsilon fixed epsilon N) (affinePoolLengthAtEpsilon_pos fixed epsilon hN)).real
      (affineTerminalValueAtEpsilon fixed hN grid weights datum draw) =
    letI : Nonempty (Fin (localOuterLength N)) := ⟨⟨0,affinePoolLengthAtEpsilon_pos fixed epsilon hN 1⟩⟩
    (FiniteLaw.uniform (Fin (localOuterLength N))).real
      (fun x => affinePairTerminalAtEpsilon fixed grid weights datum (drawPairVector draw) (x.val : ℤ)) := by
  have heq : affineTerminalValueAtEpsilon fixed hN grid weights datum draw =
      fun y => affinePairTerminalAtEpsilon fixed grid weights datum (drawPairVector draw) ((y 1).val : ℤ) :=
    funext (affineTerminalValueAtEpsilon_interval fixed hN grid weights datum draw)
  rw [heq]
  exact upperUniformLaw_coordinate_real (affinePoolLengthAtEpsilon fixed epsilon N)
    (affinePoolLengthAtEpsilon_pos fixed epsilon hN) (1 : Fin 2)
    (fun x => affinePairTerminalAtEpsilon fixed grid weights datum (drawPairVector draw) (x.val : ℤ))

/-- Paper: b:sp-iteration. Passing from the recursive draw list
to the literal independent pairs preserves the complete original affine
terminal average, including its original outer interval. -/
theorem affineTerminalValueAtEpsilon_ofFn {shape : LocalShape} (fixed : LocalFixed shape)
    {epsilon N : ℝ} (hN : 1 ≤ N) (grid : LocalGrid fixed epsilon N)
    (weights : LocalWeights shape) (datum : LocalDatum shape) {a : ℕ}
    (family : Fin a → FiniteLaw (AffineOriginalDrawSample fixed epsilon N)) :
    (drawProductLaw (List.ofFn family)).real (fun draw =>
      (upperUniformLaw (affinePoolLengthAtEpsilon fixed epsilon N) (affinePoolLengthAtEpsilon_pos fixed epsilon hN)).real
        (affineTerminalValueAtEpsilon fixed hN grid weights datum draw)) =
    letI : Nonempty (Fin (localOuterLength N)) := ⟨⟨0,affinePoolLengthAtEpsilon_pos fixed epsilon hN 1⟩⟩
    (FiniteLaw.independent (fun i => (family i).prod (family i))).real (fun pairs =>
      (FiniteLaw.uniform (Fin (localOuterLength N))).real
        (fun x => affinePairTerminalAtEpsilon fixed grid weights datum pairs (x.val : ℤ))) := by
  letI : Nonempty (Fin (localOuterLength N)) := ⟨⟨0,affinePoolLengthAtEpsilon_pos fixed epsilon hN 1⟩⟩
  let f (pairs : Fin a → AffineOriginalDrawSample fixed epsilon N ×
      AffineOriginalDrawSample fixed epsilon N) :=
    (FiniteLaw.uniform (Fin (localOuterLength N))).real
      (fun x => affinePairTerminalAtEpsilon fixed grid weights datum pairs (x.val : ℤ))
  rw [← drawProductLaw_ofFn_real family f]
  apply congrArg (FiniteLaw.real _)
  funext draw
  rw [affineTerminalValueAtEpsilon_outer]
  apply congrArg (FiniteLaw.real _)
  funext x
  unfold affinePairTerminalAtEpsilon
  congr 1
  apply congrArg (intervalMean 0 _)
  funext t
  exact expandedUpperCopies_reindex List.length_ofFn _ _ _ _ _

end GelfondSarnak.Local
