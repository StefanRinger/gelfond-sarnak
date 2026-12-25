import GelfondSarnak.Local.ActualLowerData
import GelfondSarnak.Local.LowerCellData

/-! # The original lower-copy affine forms for literal cell values

The original integer congruence, scaled polynomial remainder, actual copy
starts and retained offsets are reused without adding a geometric test.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Targets Drawing

/-- Paper: b:sp-lowform, b:thm-window-transfer. The original common
modulus congruence gives equality of the actual lower readouts themselves. -/
theorem windowReadout_of_modulus_congruence {D M : ℕ} (hD : 0 < D)
    (hDM : D ∣ M) (Q : ℕ) {u v : ℝ} (z : ℤ)
    (huv : u = v + (z : ℝ) * M) :
    windowReadout Q (u / D) = windowReadout Q (v / D) := by
  obtain ⟨k, rfl⟩ := hDM
  have hDr : (D : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD)
  have heq : u / D = v / D + ((z * (k : ℤ) : ℤ) : ℝ) := by
    rw [huv]
    push_cast
    field_simp
  rw [heq, windowReadout_add_int]

/-- Paper: b:sp-lowform, b:thm-window-transfer. The unchanged
original affine test produces the same small polynomial remainder and
exactly the actual cell readout, uniformly in every table. -/
theorem localAffineForm_lower_cellValue {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) {count : ℕ}
    (data : LocalData shape count) (slopes : LocalSlopes shape count N)
    (hform : LocalAffineForm grid data slopes)
    (index : Fin count) (hindex : 0 < data.mass index)
    (x : Fin (localOuterLength N)) (z : ℤ) (hz : |(z : ℝ)| ≤ 2 * N ^ 2)
    (hzmod : Int.ModEq ((data.datum index).returnModulus : ℤ) z (x.val : ℤ))
    (label : LocalLabel shape) (height : ℕ)
    (hheight : height ≤ grid.lowerHeight label.2.1)
    (hradix : 1 ≤ localBaseRadix fixed epsilon N label.2.1) :
    ∃ g : Polynomial ℝ,
      g.natDegree ≤ shape.degree ∧
      (∀ u : ℝ, |u| ≤ 3 * (localInnerLength fixed epsilon N : ℝ) →
        |g.eval u| ≤ 1 / (localRadix fixed epsilon N : ℝ) ^ 10) ∧
      ∀ (table : ℕ → ℂ) (t : ℤ),
        |(t : ℝ)| ≤ 3 * (localInnerLength fixed epsilon N : ℝ) →
        table (windowReadout (localBaseRadix fixed epsilon N label.2.1)
          (((data.datum index).polynomial label).eval
            ((z : ℝ) + ((data.datum index).step : ℝ) * (t : ℝ)) /
              (localBaseRadix fixed epsilon N label.2.1 : ℝ) ^ height)) =
        table (windowReadout (localBaseRadix fixed epsilon N label.2.1)
          (((data.datum index).polynomial label).eval (z : ℝ) /
              (localBaseRadix fixed epsilon N label.2.1 : ℝ) ^ height +
            (slopes index x label / (localBaseRadix fixed epsilon N label.2.1 : ℝ) ^ height) *
              (t : ℝ) + g.eval (t : ℝ))) := by
  obtain ⟨g, hgdeg, hgeq, hgsmall⟩ := (hform index hindex x).2 z hz hzmod label
  let D := localBaseRadix fixed epsilon N label.2.1 ^ height
  have hD : 1 ≤ D := Nat.one_le_pow height _ hradix
  refine ⟨scaledRemainder g D, (scaledRemainder_degree g D).trans hgdeg, ?_, ?_⟩
  · intro u hu
    apply scaledRemainder_bound hD (by positivity)
    simpa only [one_div] using hgsmall u hu
  · intro table t ht
    obtain ⟨multiple, hmultiple⟩ := hgeq t ht
    have h := congrArg table (windowReadout_of_modulus_congruence (by omega : 0 < D)
      (lower_window_modulus_dvd grid label hheight)
      (localBaseRadix fixed epsilon N label.2.1) multiple hmultiple)
    convert h using 1 <;>
      simp only [D, Nat.cast_pow, scaledRemainder_eval] <;> congr 2 <;> ring

namespace LowerWindowCopy

/-- The actual original cell value of a lower copy, before affine rewriting. -/
def actualCellValue {shape : LocalShape} {fixed : LocalFixed shape} {epsilon N : ℝ}
    {grid : LocalGrid fixed epsilon N} {datum : LocalDatum shape}
    {x : Fin (localOuterLength N)} (copy : LowerWindowCopy grid datum x)
    (table : ℕ → ℂ) (t : ℤ) : ℂ :=
  table (windowReadout (localBaseRadix fixed epsilon N copy.label.2.1)
    ((datum.polynomial copy.label).eval
      ((copy.start : ℝ) + (datum.step : ℝ) * (t : ℝ)) / copy.modulus))

/-- Paper: b:sp-lowform, b:thm-window-transfer. Every actual copied
cell has the original remainder, small on the original complete interval. -/
theorem exists_cellRemainder {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} {grid : LocalGrid fixed epsilon N} {count : ℕ}
    (data : LocalData shape count) (slopes : LocalSlopes shape count N)
    (hform : LocalAffineForm grid data slopes)
    (index : Fin count) (hindex : 0 < data.mass index)
    (x : Fin (localOuterLength N)) (copy : LowerWindowCopy grid (data.datum index) x) :
    ∃ g : Polynomial ℝ,
      g.natDegree ≤ shape.degree ∧
      (∀ u : ℝ, |u| ≤ 3 * (localInnerLength fixed epsilon N : ℝ) →
        |g.eval u| ≤ 1 / (localRadix fixed epsilon N : ℝ) ^ 10) ∧
      ∀ (table : ℕ → ℂ) (t : ℤ),
        |(t : ℝ)| ≤ 3 * (localInnerLength fixed epsilon N : ℝ) →
        copy.actualCellValue table t =
          table (windowReadout (localBaseRadix fixed epsilon N copy.label.2.1)
            (copy.offset + copy.slope (slopes index x) * (t : ℝ) + g.eval (t : ℝ))) := by
  simpa only [actualCellValue, offset, slope, modulus, Nat.cast_pow] using
    localAffineForm_lower_cellValue grid data slopes hform index hindex x
      copy.start copy.start_bound copy.start_mod copy.label copy.height
      copy.height_le copy.radix_pos

end LowerWindowCopy

/-- The exact product of all actual retained and discarded lower cell copies. -/
def copiedLowerCellProduct {shape : LocalShape} {fixed : LocalFixed shape} {epsilon N : ℝ}
    {grid : LocalGrid fixed epsilon N} {datum : LocalDatum shape}
    {x : Fin (localOuterLength N)} {a r : ℕ}
    (retained : Fin r → LowerWindowCopy grid datum x)
    (discarded : Fin a → LowerWindowCopy grid datum x)
    (table : Fin r → ℕ → ℂ) (discardedTable : Fin a → ℕ → ℂ) (t : ℤ) : ℂ :=
  (∏ j, (retained j).actualCellValue (table j) t) *
    ∏ j, (discarded j).actualCellValue (discardedTable j) t

/-- Paper: b:sp-lowform, b:thm-window-transfer. The actual original lower copies give
the unchanged valid lower datum and the exact original interval mean for
arbitrary independently assigned cell tables on every original copy. -/
theorem exists_actual_lowerCellDatum {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) {count a r : ℕ}
    (data : LocalData shape count) (slopes : LocalSlopes shape count N)
    (hform : LocalAffineForm grid data slopes)
    (index : Fin count) (hindex : 0 < data.mass index)
    (x : Fin (localOuterLength N)) (referenceStart : ℤ)
    (retained : Fin r → LowerWindowCopy grid (data.datum index) x)
    (discarded : Fin a → LowerWindowCopy grid (data.datum index) x)
    (hretained : ∀ j, (retained j).IsRetained)
    (hretainedTest : SlopeNonresonance (localRadix fixed epsilon N) 50
      (slopes index x fixed.reference / grid.targetModulus) 30)
    (hdiscardedTest : ∀ j, LowerSlopeAlternative (localRadix fixed epsilon N) 50
      ((discarded j).slope (slopes index x)) (slopes index x fixed.reference / grid.targetModulus)) :
    ∃ (retainedRemainder : Fin r → Polynomial ℝ)
      (discardedRemainder : Fin a → Polynomial ℝ),
      let actual := copiedLowerDatum (slopes index x) referenceStart retained discarded
        retainedRemainder discardedRemainder
      actual.Valid (localRadix fixed epsilon N)
        (localInnerLength fixed epsilon N) shape.degree ∧
      ∀ (table : Fin r → ℕ → ℂ) (discardedTable : Fin a → ℕ → ℂ),
        ‖intervalMean 0 (localInnerLength fixed epsilon N)
            (copiedLowerCellProduct retained discarded table discardedTable)‖ =
          lowerCellAffineQuantity (localRadix fixed epsilon N)
            (localInnerLength fixed epsilon N) table
            (fun j => localBaseRadix fixed epsilon N (discarded j).label.2.1)
            discardedTable actual := by
  choose rg hrgdeg hrgsmall hrgeq using fun j =>
    (retained j).exists_cellRemainder data slopes hform index hindex x
  choose dg hdgdeg hdgsmall hdgeq using fun j =>
    (discarded j).exists_cellRemainder data slopes hform index hindex x
  refine ⟨rg, dg, ?_, ?_⟩
  · exact ⟨fun j t ht => hrgsmall j (t : ℝ) ht, hdgdeg, hdgsmall,
      hretainedTest, hdiscardedTest⟩
  · intro table discardedTable
    let actual := copiedLowerDatum (slopes index x) referenceStart retained discarded rg dg
    have heq (t : ℤ) (ht : |(t : ℝ)| ≤ 3 * (localInnerLength fixed epsilon N : ℝ)) :
        copiedLowerCellProduct retained discarded table discardedTable t =
          (∏ j, table j (windowReadout (localRadix fixed epsilon N)
            (actual.retainedOrigin + actual.retainedSlope * (t : ℝ) +
              actual.retainedOffsets j + actual.retainedResidual j t))) *
          ∏ j, discardedTable j (windowReadout
            (localBaseRadix fixed epsilon N (discarded j).label.2.1)
            ((Stability.perturbedAffine (actual.discardedOffsets j)
              (actual.discardedSlopes j) (actual.discardedResidual j)).eval (t : ℝ))) := by
      apply congrArg₂ (· * ·)
      · apply Finset.prod_congr rfl
        intro j _
        rw [hrgeq j (table j) t ht, ((retained j).retained_base_radix (hretained j)).2,
          retained_copy_slope (retained j) (hretained j) (slopes index x)
            (hform index hindex x).1]
        apply congrArg (table j)
        apply congrArg (windowReadout (localRadix fixed epsilon N))
        have ho := copiedLowerDatum_origin_offset (slopes index x) referenceStart
          retained discarded rg dg j (hretained j)
        dsimp only [actual, copiedLowerDatum] at ho ⊢
        linarith
      · apply Finset.prod_congr rfl
        intro j _
        rw [hdgeq j (discardedTable j) t ht]
        simp only [actual, copiedLowerDatum, Stability.perturbedAffine, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    unfold lowerCellAffineQuantity intervalMean intervalSum
    congr 2
    apply Finset.sum_congr rfl
    intro n hn
    have hnlt := Finset.mem_range.mp hn
    apply heq
    simp only [zero_add, Int.cast_natCast, Nat.abs_cast]
    exact_mod_cast (show n ≤ 3 * localInnerLength fixed epsilon N by omega)

end GelfondSarnak.Local
