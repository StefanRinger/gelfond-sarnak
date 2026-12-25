import GelfondSarnak.Local.AffineLowerData
import GelfondSarnak.Local.CubeLowerCellData

/-! # Actual affine lower data for arbitrary finite cell tables -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets Drawing Filter

namespace AffineLowerWindow

/-- The unchanged affine original cell at the actual copied start. -/
def actualCellValue {shape : LocalShape} {fixed : LocalFixed shape} {N : ℝ}
    {grid : LocalGrid fixed (localEpsilon fixed) N} (window : AffineLowerWindow grid)
    (datum : LocalDatum shape) (x : Fin (localOuterLength N))
    (table : ℕ → ℂ) (t : ℤ) : ℂ :=
  table (windowReadout (localBaseRadix fixed (localEpsilon fixed) N window.label.2.1)
    ((datum.polynomial window.label).eval
      ((window.start x : ℝ) + (datum.step : ℝ) * (t : ℝ)) / window.modulus))

/-- Paper: b:sp-lowform and b:thm-window-transfer. The proof-bearing affine lower copy
preserves the literal original cell readout. -/
theorem toLowerCopy_actualCellValue {shape : LocalShape} {fixed : LocalFixed shape}
    {N : ℝ} {grid : LocalGrid fixed (localEpsilon fixed) N}
    (window : AffineLowerWindow grid) (datum : LocalDatum shape)
    (hR : datum.returnModulus = 1) (x : Fin (localOuterLength N))
    (table : ℕ → ℂ) (t : ℤ) :
    (window.toLowerCopy datum hR x).actualCellValue table t =
      window.actualCellValue datum x table t := rfl

end AffineLowerWindow

/-- The actual affine retained and discarded cell product on the same copies. -/
def affineLowerCellProduct {shape : LocalShape} {fixed : LocalFixed shape} {N : ℝ}
    {grid : LocalGrid fixed (localEpsilon fixed) N} (datum : LocalDatum shape)
    (x : Fin (localOuterLength N)) {a r : ℕ}
    (retained : Fin r → AffineLowerWindow grid) (discarded : Fin a → AffineLowerWindow grid)
    (table : Fin r → ℕ → ℂ) (discardedTable : Fin a → ℕ → ℂ) (t : ℤ) : ℂ :=
  (∏ j, (retained j).actualCellValue datum x (table j) t) *
    ∏ j, (discarded j).actualCellValue datum x (discardedTable j) t

/-- Paper: b:sp-lowform, b:sp-marg, b:sp-mix, b:thm-window-transfer. The actual degree-one
branch constructs a complete valid lower datum outside the original bad event,
simultaneously for all actual copied windows and all later complex cell tables. The starts
are exactly `x+rσ`, the reference is the original `x`, and `R₀=1` is derived from the
original root test. -/
theorem originalAffine_lowerCellData {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : shape.degree = 1) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    {count : ℕ} (data : LocalData shape count) (slopes : LocalSlopes shape count N)
    (hform : LocalAffineForm grid data slopes) (htests : LocalSlopeTests grid data slopes)
    (hroot : ∀ index, 0 < data.mass index → LocalRootTests grid (data.datum index)) :
    ∃ event : Finset (Fin count × Fin (localOuterLength N)),
      localEventMass data N event ≤ fixed.badBound / (localRadix fixed (localEpsilon fixed) N : ℝ) ∧
      ∀ index : Fin count, 0 < data.mass index →
      ∀ x : Fin (localOuterLength N), (index, x) ∉ event →
      ∀ (a r : ℕ) (retained : Fin r → AffineLowerWindow grid) (discarded : Fin a → AffineLowerWindow grid),
        (∀ j, (retained j).IsRetained) → (∀ j, (discarded j).IsDiscarded) →
        ∃ (rg : Fin r → Polynomial ℝ) (dg : Fin a → Polynomial ℝ),
          let actual := affineLowerDatum (data.datum index) x (slopes index x) retained discarded rg dg
          actual.Valid (localRadix fixed (localEpsilon fixed) N)
            (localInnerLength fixed (localEpsilon fixed) N) shape.degree ∧
          ∀ (table : Fin r → ℕ → ℂ) (discardedTable : Fin a → ℕ → ℂ),
            ‖intervalMean 0 (localInnerLength fixed (localEpsilon fixed) N)
              (affineLowerCellProduct (data.datum index) x retained discarded table discardedTable)‖ =
              lowerCellAffineQuantity (localRadix fixed (localEpsilon fixed) N)
                (localInnerLength fixed (localEpsilon fixed) N) table
                (fun j => localBaseRadix fixed (localEpsilon fixed) N (discarded j).label.2.1) discardedTable actual := by
  have hQ : 1 ≤ localRadix fixed (localEpsilon fixed) N :=
    Nat.one_le_pow _ _ (by have := shape.base_ge_two fixed.reference.2.1; omega)
  obtain ⟨event, hmass, hgood⟩ := localTests_actual_lowerCellData grid data slopes hform htests hQ
  refine ⟨event, hmass, ?_⟩
  intro index hindex x hx a r retained discarded hretained hdiscarded
  have hr := hroot index hindex
  rw [LocalRootTests, if_pos hs] at hr
  let retainedCopy j := (retained j).toLowerCopy (data.datum index) hr.1 x
  let discardedCopy j := (discarded j).toLowerCopy (data.datum index) hr.1 x
  obtain ⟨rg, dg, hvalid, heq⟩ := hgood index hindex x hx a r (x.val : ℤ)
    retainedCopy discardedCopy hretained hdiscarded
  exact ⟨rg, dg, hvalid, heq⟩

end GelfondSarnak.Local
