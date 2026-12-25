import GelfondSarnak.Local.AffineCellOriginalTerminal
import GelfondSarnak.Local.AffineOriginalUpper
import GelfondSarnak.Local.OriginalUpperModel
import GelfondSarnak.Local.OriginalUpperNonempty
import GelfondSarnak.Local.AffineOriginalInputs

/-! # The complete affine upper estimate with actual original independent laws -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets Filter

/-- Paper: b:sp-iteration and b:thm-window-transfer. The same affine estimate holds for
the literal nonempty law list, with no change in its original distribution. -/
theorem affine_original_upper_cell_list {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : shape.degree = 1) {N : ℝ} (hN : 1 ≤ N)
    (grid : LocalGrid fixed (localEpsilon fixed) N) (table : OriginalWindowIndex shape → ℕ → ℂ)
    (hbound : ∀ j ∈ originalFullWindows fixed (localEpsilon fixed) N,
      ∀ v, v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 → ‖table j v‖ ≤ 1)
    (hunit : ∀ j ∈ originalUpperWindows grid,
      ∀ v, v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 → ‖table j v‖ = 1)
    (datum : LocalDatum shape) (hroot : LocalRootTests grid datum)
    (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
    (hheight : ∀ a, grid.lowerHeight a ≤ localUpperHeight fixed (localEpsilon fixed) N a)
    (hbase : ∀ a, 2 + shape.base a ≤ localRadix fixed (localEpsilon fixed) N)
    (laws : List (FiniteLaw (AffineOriginalDrawSample fixed (localEpsilon fixed) N)))
    (hne : laws ≠ []) (htwist : datum.twist.natDegree < laws.length)
    (hmargin : (laws.length + 1) * localRadix fixed (localEpsilon fixed) N ^ 200 ≤ localOuterLength N)
    (hinterval : localRadix fixed (localEpsilon fixed) N ^ 6 *
      localRadix fixed (localEpsilon fixed) N ^ 200 ≤ localOuterLength N)
    (hQa : ∀ a, 4 ≤ localBaseRadix fixed (localEpsilon fixed) N a)
    (direction : OriginalWindowIndex shape → Fin laws.length)
    (hlaws : ∀ j (hj : j ∈ originalUpperWindows grid), laws.get (direction j) =
      selectedAffineOriginalLaw grid datum hs hroot hQ j hj) :
    ‖originalCellInnerMean fixed (localEpsilon fixed) N table datum‖ ^ (2 ^ laws.length) ≤
      (drawProductLaw laws).real (fun draw =>
        (upperUniformLaw (affineOriginalPoolLength fixed N) (affineOriginalPoolLength_pos fixed hN)).real
          (affineOriginalCellTerminalValue fixed hN grid table datum draw)) +
      (∑ j ∈ originalUpperWindows grid, (2 : ℝ) ^ (laws.length - 1) *
        (320 * (2 + (shape.base j.1.2.1 : ℝ)) / localRadix fixed (localEpsilon fixed) N)) +
      vdError laws.length (localRadix fixed (localEpsilon fixed) N ^ 200) (localOuterLength N) := by
  cases laws with
  | nil => exact False.elim (hne rfl)
  | cons p ps =>
      exact affine_original_upper_cell_step fixed hs hN grid table hbound hunit datum hroot hQ hheight hbase
        p ps htwist hmargin hinterval hQa direction hlaws

/-- Paper: b:sp-iteration and b:thm-window-transfer. The actual original affine family
gives the complete one-stage upper bound under its untouched independent
pair law, with precisely the original t and x intervals. -/
theorem affine_original_upper_cell_family {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : shape.degree = 1) {N : ℝ} (hN : 1 ≤ N)
    (grid : LocalGrid fixed (localEpsilon fixed) N) (table : OriginalWindowIndex shape → ℕ → ℂ)
    (hbound : ∀ j ∈ originalFullWindows fixed (localEpsilon fixed) N,
      ∀ v, v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 → ‖table j v‖ ≤ 1)
    (hunit : ∀ j ∈ originalUpperWindows grid,
      ∀ v, v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 → ‖table j v‖ = 1)
    (datum : LocalDatum shape) (hroot : LocalRootTests grid datum)
    (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
    (hheight : ∀ b, grid.lowerHeight b ≤ localUpperHeight fixed (localEpsilon fixed) N b)
    (hbase : ∀ b, 2 + shape.base b ≤ localRadix fixed (localEpsilon fixed) N)
    (hQa : ∀ b, 4 ≤ localBaseRadix fixed (localEpsilon fixed) N b)
    {a : ℕ} (ha : 0 < a) (htwist : shape.twistDegree < a)
    (hcard : (originalUpperWindows grid).card ≤ a)
    (hcount : (originalUpperWindows grid).card ≤ localWindowCap fixed)
    (hmargin : (a + 1) * localRadix fixed (localEpsilon fixed) N ^ 200 ≤ localOuterLength N)
    (hinterval : localRadix fixed (localEpsilon fixed) N ^ 6 *
      localRadix fixed (localEpsilon fixed) N ^ 200 ≤ localOuterLength N)
    (fallback : OriginalWindowIndex shape) (hfallback : fallback ∈ originalUpperWindows grid) :
    let family := affineOriginalFamily grid datum hs hroot hQ a fallback hfallback
    letI : Nonempty (Fin (localOuterLength N)) := ⟨⟨0,affineOriginalPoolLength_pos fixed hN 1⟩⟩
    ‖originalCellInnerMean fixed (localEpsilon fixed) N table datum‖ ^ (2 ^ a) ≤
      (FiniteLaw.independent (fun i => (family i).prod (family i))).real (fun pairs =>
        (FiniteLaw.uniform (Fin (localOuterLength N))).real
          (fun x => affineOriginalCellPairTerminal fixed grid table datum pairs (x.val : ℤ))) +
      affineOriginalUpperError fixed a / localRadix fixed (localEpsilon fixed) N := by
  dsimp only
  let family := affineOriginalFamily grid datum hs hroot hQ a fallback hfallback
  let laws := List.ofFn family
  have hlen : laws.length = a := List.length_ofFn
  have hne : laws ≠ [] := by intro hh; have := congrArg List.length hh; simp only [hlen, List.length_nil] at this; omega
  let direction (j : OriginalWindowIndex shape) : Fin laws.length :=
    Fin.cast hlen.symm (allocatedUpperDirection (originalUpperWindows grid) ha hcard j)
  have hlaws (j : OriginalWindowIndex shape) (hj : j ∈ originalUpperWindows grid) :
      laws.get (direction j) = selectedAffineOriginalLaw grid datum hs hroot hQ j hj := by
    have heq : laws.get (direction j) = family (allocatedUpperDirection (originalUpperWindows grid) ha hcard j) := by
      simp only [laws, direction, List.get_ofFn]
      congr 1
    rw [heq]
    exact affineOriginalFamily_assigned grid datum hs hroot hQ ha hcard fallback hfallback j hj
  have h := affine_original_upper_cell_list fixed hs hN grid table hbound hunit datum hroot hQ hheight hbase laws hne
    (by simpa only [hlen] using datum.twistDegree_le.trans_lt htwist)
    (by simpa only [hlen] using hmargin) hinterval hQa direction hlaws
  have hd := affineOriginalCellTerminalValue_ofFn fixed hN grid table datum family
  change (drawProductLaw laws).real _ = _ at hd
  rw [hd] at h
  simp only [hlen] at h
  have herr := affineOriginalUpperError_bound fixed grid a (by omega)
    (affineOriginalPoolLength_pos fixed hN 1) hcount hinterval
  exact h.trans (by rw [add_assoc]; exact add_le_add le_rfl herr)

end GelfondSarnak.Local
