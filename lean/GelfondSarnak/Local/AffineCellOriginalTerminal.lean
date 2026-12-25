import GelfondSarnak.Local.AffineCellOriginalStep
import GelfondSarnak.Local.UpperCopyReindex
import GelfondSarnak.Probability.IndependentReindex

/-! # Exact original affine terminal intervals and independent drawing pairs -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets

/-- The literal original affine terminal mean at an original outer integer. -/
def affineOriginalCellPairTerminal {shape : LocalShape} (fixed : LocalFixed shape)
    {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (table : OriginalWindowIndex shape → ℕ → ℂ) (datum : LocalDatum shape) {a : ℕ}
    (pairs : Fin a → AffineOriginalDrawSample fixed (localEpsilon fixed) N ×
      AffineOriginalDrawSample fixed (localEpsilon fixed) N) (x : ℤ) : ℝ :=
  ‖intervalMean 0 (localInnerLength fixed (localEpsilon fixed) N) (fun t =>
    upperCopyProduct (expandedUpperCopies affineInitialCopy 1 (fun i => drawDifference (pairs i)))
      (fun z => ∏ j ∈ originalLowerWindows grid,
        originalCellWindowFunction fixed (localEpsilon fixed) N table datum j z)
      (x + (datum.step : ℤ) * t))‖

/-- Paper: b:sp-iteration, b:sp-lowform and b:thm-window-transfer. The terminal affine pool
contains precisely the original t interval, with the original x sample fixed. -/
theorem affineOriginalCellTerminalValue_interval {shape : LocalShape} (fixed : LocalFixed shape)
    {N : ℝ} (hN : 1 ≤ N) (grid : LocalGrid fixed (localEpsilon fixed) N)
    (table : OriginalWindowIndex shape → ℕ → ℂ) (datum : LocalDatum shape) {a : ℕ}
    (draw : DrawSamples (localRadix fixed (localEpsilon fixed) N ^ 200) a)
    (y : UpperUniformPool (affineOriginalPoolLength fixed N)) :
    affineOriginalCellTerminalValue fixed hN grid table datum draw y =
      affineOriginalCellPairTerminal fixed grid table datum (drawPairVector draw) ((y 1).val : ℤ) := by
  unfold affineOriginalCellTerminalValue affineOriginalCellPairTerminal
  simp_rw [affineOriginalState_fix_eval, drawVector_eq_pairVector]
  congr 1
  let length := affineOriginalPoolLength fixed N
  let hpos := affineOriginalPoolLength_pos fixed hN
  let V (t : ℤ) := upperCopyProduct
    (expandedUpperCopies affineInitialCopy 1 (fun i => drawDifference (drawPairVector draw i)))
    (fun z => ∏ j ∈ originalLowerWindows grid,
      originalCellWindowFunction fixed (localEpsilon fixed) N table datum j z)
    ((y 1).val + (datum.step : ℤ) * t)
  change (upperUniformLaw length hpos).complex (fun x => V ((x 0).val : ℤ)) = intervalMean 0 _ V
  rw [upperUniformLaw_coordinate_complex length hpos 0 (fun x => V (x.val : ℤ))]
  have hT : 0 < localInnerLength fixed (localEpsilon fixed) N := hpos 0
  rw [intervalMean_eq_uniform 0 hT V]
  simp only [zero_add]
  rfl

/-- Paper: b:sp-iteration, b:sp-lowform and b:thm-window-transfer. Averaging the terminal
affine pool leaves exactly the original uniform outer x sample. -/
theorem affineOriginalCellTerminalValue_outer {shape : LocalShape} (fixed : LocalFixed shape)
    {N : ℝ} (hN : 1 ≤ N) (grid : LocalGrid fixed (localEpsilon fixed) N)
    (table : OriginalWindowIndex shape → ℕ → ℂ) (datum : LocalDatum shape) {a : ℕ}
    (draw : DrawSamples (localRadix fixed (localEpsilon fixed) N ^ 200) a) :
    (upperUniformLaw (affineOriginalPoolLength fixed N) (affineOriginalPoolLength_pos fixed hN)).real
      (affineOriginalCellTerminalValue fixed hN grid table datum draw) =
    letI : Nonempty (Fin (localOuterLength N)) := ⟨⟨0,affineOriginalPoolLength_pos fixed hN 1⟩⟩
    (FiniteLaw.uniform (Fin (localOuterLength N))).real
      (fun x => affineOriginalCellPairTerminal fixed grid table datum (drawPairVector draw) (x.val : ℤ)) := by
  have heq : affineOriginalCellTerminalValue fixed hN grid table datum draw =
      fun y => affineOriginalCellPairTerminal fixed grid table datum (drawPairVector draw) ((y 1).val : ℤ) :=
    funext (affineOriginalCellTerminalValue_interval fixed hN grid table datum draw)
  rw [heq]
  exact upperUniformLaw_coordinate_real (affineOriginalPoolLength fixed N)
    (affineOriginalPoolLength_pos fixed hN) (1 : Fin 2)
    (fun x => affineOriginalCellPairTerminal fixed grid table datum (drawPairVector draw) (x.val : ℤ))

/-- Paper: b:sp-iteration and b:thm-window-transfer. Passing from the recursive draw list
to the literal independent pairs preserves the complete original affine
terminal average, including its original outer interval. -/
theorem affineOriginalCellTerminalValue_ofFn {shape : LocalShape} (fixed : LocalFixed shape)
    {N : ℝ} (hN : 1 ≤ N) (grid : LocalGrid fixed (localEpsilon fixed) N)
    (table : OriginalWindowIndex shape → ℕ → ℂ) (datum : LocalDatum shape) {a : ℕ}
    (family : Fin a → FiniteLaw (AffineOriginalDrawSample fixed (localEpsilon fixed) N)) :
    (drawProductLaw (List.ofFn family)).real (fun draw =>
      (upperUniformLaw (affineOriginalPoolLength fixed N) (affineOriginalPoolLength_pos fixed hN)).real
        (affineOriginalCellTerminalValue fixed hN grid table datum draw)) =
    letI : Nonempty (Fin (localOuterLength N)) := ⟨⟨0,affineOriginalPoolLength_pos fixed hN 1⟩⟩
    (FiniteLaw.independent (fun i => (family i).prod (family i))).real (fun pairs =>
      (FiniteLaw.uniform (Fin (localOuterLength N))).real
        (fun x => affineOriginalCellPairTerminal fixed grid table datum pairs (x.val : ℤ))) := by
  letI : Nonempty (Fin (localOuterLength N)) := ⟨⟨0,affineOriginalPoolLength_pos fixed hN 1⟩⟩
  let f (pairs : Fin a → AffineOriginalDrawSample fixed (localEpsilon fixed) N ×
      AffineOriginalDrawSample fixed (localEpsilon fixed) N) :=
    (FiniteLaw.uniform (Fin (localOuterLength N))).real
      (fun x => affineOriginalCellPairTerminal fixed grid table datum pairs (x.val : ℤ))
  rw [← drawProductLaw_ofFn_real family f]
  apply congrArg (FiniteLaw.real _)
  funext draw
  rw [affineOriginalCellTerminalValue_outer]
  apply congrArg (FiniteLaw.real _)
  funext x
  unfold affineOriginalCellPairTerminal
  congr 1
  apply congrArg (intervalMean 0 _)
  funext t
  exact expandedUpperCopies_reindex List.length_ofFn _ _ _ _ _

end GelfondSarnak.Local
