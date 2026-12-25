import GelfondSarnak.Local.ActualLowerCellData
import GelfondSarnak.Local.CubeLowerData

/-! # The unchanged original good event for actual lower cell cubes

The original tests and actual upper leaf shifts construct the same valid
lower affine datum. The following exact identities hold for every later
choice of complex cell tables, with no extra affine hypothesis.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets Drawing Filter

/-- Paper: b:sp-lowform, b:sp-marg, b:sp-mix, b:thm-window-transfer.
The same original good event constructs valid lower cell data at every
actual finite frontier, before any retained or discarded table is chosen. -/
theorem localTests_actual_lowerCellData {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) {count : ℕ}
    (data : LocalData shape count) (slopes : LocalSlopes shape count N)
    (hform : LocalAffineForm grid data slopes) (htests : LocalSlopeTests grid data slopes)
    (hQ : 1 ≤ localRadix fixed epsilon N) :
    ∃ event : Finset (Fin count × Fin (localOuterLength N)),
      localEventMass data N event ≤ fixed.badBound / (localRadix fixed epsilon N : ℝ) ∧
      ∀ index : Fin count, 0 < data.mass index →
      ∀ x : Fin (localOuterLength N), (index, x) ∉ event →
      ∀ (a r : ℕ) (referenceStart : ℤ)
        (retained : Fin r → LowerWindowCopy grid (data.datum index) x)
        (discarded : Fin a → LowerWindowCopy grid (data.datum index) x),
        (∀ j, (retained j).IsRetained) → (∀ j, (discarded j).IsDiscarded) →
        ∃ (retainedRemainder : Fin r → Polynomial ℝ)
          (discardedRemainder : Fin a → Polynomial ℝ),
          let actual := copiedLowerDatum (slopes index x) referenceStart retained discarded
            retainedRemainder discardedRemainder
          actual.Valid (localRadix fixed epsilon N) (localInnerLength fixed epsilon N) shape.degree ∧
          ∀ (table : Fin r → ℕ → ℂ) (discardedTable : Fin a → ℕ → ℂ),
            ‖intervalMean 0 (localInnerLength fixed epsilon N)
              (copiedLowerCellProduct retained discarded table discardedTable)‖ =
              lowerCellAffineQuantity (localRadix fixed epsilon N)
                (localInnerLength fixed epsilon N) table
                (fun j => localBaseRadix fixed epsilon N (discarded j).label.2.1)
                discardedTable actual := by
  obtain ⟨event, hmass, hgood⟩ :=
    localSlopeTests_to_lowerDraw grid data slopes hform htests hQ
  refine ⟨event, hmass, ?_⟩
  intro index hindex x hx a r referenceStart retained discarded hretained hdiscarded
  have ht := hgood index hindex x hx
  apply exists_actual_lowerCellDatum grid data slopes hform index hindex x referenceStart
    retained discarded hretained ht.1
  intro j
  have hh := ht.2 (discarded j).label (discarded j).height (discarded j).height_pos
    (discarded j).height_le (hdiscarded j)
  simpa only [LowerWindowCopy.slope, LowerWindowCopy.modulus, Nat.cast_pow] using hh

namespace CubeLowerWindow

/-- The literal original cell at the actual upper cube point. -/
def actualCellValue {shape : LocalShape} {fixed : LocalFixed shape} {N : ℝ}
    {grid : LocalGrid fixed (localEpsilon fixed) N} (window : CubeLowerWindow grid)
    (hs : 2 ≤ shape.degree) (datum : LocalDatum shape) (v : OriginalTreeSample fixed N)
    (table : ℕ → ℂ) (t : ℤ) : ℂ :=
  table (windowReadout (localBaseRadix fixed (localEpsilon fixed) N window.label.2.1)
    ((datum.polynomial window.label).eval
      ((window.start hs datum v : ℝ) + (datum.step : ℝ) * (t : ℝ)) / window.modulus))

/-- Paper: b:sp-lowform, b:thm-window-transfer. Constructing the
proof-bearing lower copy leaves the actual original cell unchanged. -/
theorem toLowerCopy_actualCellValue {shape : LocalShape} {fixed : LocalFixed shape}
    {N : ℝ} {grid : LocalGrid fixed (localEpsilon fixed) N}
    (window : CubeLowerWindow grid) (hs : 2 ≤ shape.degree)
    (datum : LocalDatum shape) (v : OriginalTreeSample fixed N)
    (hbound : |(window.start hs datum v : ℝ)| ≤ 2 * N ^ (2 : ℕ))
    (table : ℕ → ℂ) (t : ℤ) :
    (window.toLowerCopy hs datum v hbound).actualCellValue table t =
      window.actualCellValue hs datum v table t := rfl

end CubeLowerWindow

/-- The exact cell product on all original retained and discarded cube copies. -/
def cubeLowerCellProduct {shape : LocalShape} {fixed : LocalFixed shape}
    (hs : 2 ≤ shape.degree) {N : ℝ} {grid : LocalGrid fixed (localEpsilon fixed) N}
    (datum : LocalDatum shape) (v : OriginalTreeSample fixed N) {a r : ℕ}
    (retained : Fin r → CubeLowerWindow grid) (discarded : Fin a → CubeLowerWindow grid)
    (table : Fin r → ℕ → ℂ) (discardedTable : Fin a → ℕ → ℂ) (t : ℤ) : ℂ :=
  (∏ j, (retained j).actualCellValue hs datum v (table j) t) *
    ∏ j, (discarded j).actualCellValue hs datum v (discardedTable j) t

/-- Paper: b:sp-lowform, b:sp-marg, b:sp-mix, b:thm-window-transfer. The original tests give valid
lower data at all actual upper cube vertices outside one unchanged bad event, with the exact cell
product and all tables quantified after the construction. -/
theorem eventually_originalCube_lowerCellData {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (count : ℕ) (data : LocalData shape count) (slopes : LocalSlopes shape count N),
      LocalAffineForm grid data slopes → LocalSlopeTests grid data slopes →
      (∀ index, 0 < data.mass index →
        (data.datum index).returnModulus ≤ N ^ (19 / 25 : ℝ) ∧ LocalRootTests grid (data.datum index)) →
      ∃ event : Finset (Fin count × Fin (localOuterLength N)),
        localEventMass data N event ≤ fixed.badBound / (localRadix fixed (localEpsilon fixed) N : ℝ) ∧
        ∀ index : Fin count, 0 < data.mass index →
        ∀ v : OriginalTreeSample fixed N, (index, v 0) ∉ event →
        ∀ (a r : ℕ) (retained : Fin r → CubeLowerWindow grid)
          (discarded : Fin a → CubeLowerWindow grid),
          (∀ j, (retained j).IsRetained) → (∀ j, (discarded j).IsDiscarded) →
          ∃ (rg : Fin r → Polynomial ℝ) (dg : Fin a → Polynomial ℝ),
            let actual := cubeLowerDatum hs (data.datum index) v (slopes index (v 0))
              retained discarded rg dg
            actual.Valid (localRadix fixed (localEpsilon fixed) N)
              (localInnerLength fixed (localEpsilon fixed) N) shape.degree ∧
            ∀ (table : Fin r → ℕ → ℂ) (discardedTable : Fin a → ℕ → ℂ),
              ‖intervalMean 0 (localInnerLength fixed (localEpsilon fixed) N)
                (cubeLowerCellProduct hs (data.datum index) v retained discarded table discardedTable)‖ =
                lowerCellAffineQuantity (localRadix fixed (localEpsilon fixed) N)
                  (localInnerLength fixed (localEpsilon fixed) N) table
                  (fun j => localBaseRadix fixed (localEpsilon fixed) N (discarded j).label.2.1)
                  discardedTable actual := by
  filter_upwards [eventually_shiftedTreePoint_bound fixed hs] with N hbound
  intro grid count data slopes hform htests hroot
  have hQ : 1 ≤ localRadix fixed (localEpsilon fixed) N := by
    exact Nat.one_le_pow _ _ (by have := shape.base_ge_two fixed.reference.2.1; omega)
  obtain ⟨event, hmass, hgood⟩ :=
    localTests_actual_lowerCellData grid data slopes hform htests hQ
  refine ⟨event, hmass, ?_⟩
  intro index hindex v hv a r retained discarded hretained hdiscarded
  have hb (window : CubeLowerWindow grid) :
      |(window.start hs (data.datum index) v : ℝ)| ≤ 2 * N ^ (2 : ℕ) :=
    hbound grid (data.datum index) (hroot index hindex).2 (hroot index hindex).1
      v window.shift window.admissible
  let retainedCopy j := (retained j).toLowerCopy hs (data.datum index) v (hb (retained j))
  let discardedCopy j := (discarded j).toLowerCopy hs (data.datum index) v (hb (discarded j))
  obtain ⟨rg, dg, hvalid, heq⟩ := hgood index hindex (v 0) hv a r
    (actualTreeTranslation fixed hs grid (data.datum index) (originalSampleInput fixed N v))
    retainedCopy discardedCopy hretained hdiscarded
  exact ⟨rg, dg, hvalid, heq⟩

end GelfondSarnak.Local
