module

public import GelfondSarnak.Local.CellValueProducts
public import GelfondSarnak.Local.WindowPartition

@[expose] public section

/-! # Exact Haar replacement for bounded values on the original cell grids

The common partition uses every actual shifted grid boundary. Its size,
half-open endpoints, and all sample atoms are exactly the original ones.
Tables may vanish and are bounded only on their actual readout range.
-/

set_option autoImplicit false
noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators

namespace GelfondSarnak.Local

/-- The actual product of the original shifted finite cell tables. -/
def shiftedCellProduct {ι : Type*} (s : Finset ι) (Q : ι → ℕ)
    (table : ι → ℕ → ℂ) (offset : ι → ℝ) (x : UnitAddCircle) : ℂ :=
  ∏ i ∈ s, circleCellValue (Q i) (table i) (x + (offset i : UnitAddCircle))

/-- Paper: b:thm-window-transfer. The actual shifted cell
product is bounded by one, including tables with zero entries. -/
theorem norm_shiftedCellProduct_le_one {ι : Type*} (s : Finset ι) (Q : ι → ℕ)
    (hQ : ∀ i ∈ s, 0 < Q i) (table : ι → ℕ → ℂ)
    (hbound : ∀ i ∈ s, ∀ v, v < Q i → ‖table i v‖ ≤ 1)
    (offset : ι → ℝ) (x : UnitAddCircle) :
    ‖shiftedCellProduct s Q table offset x‖ ≤ 1 :=
  norm_circleCellProduct_le_one s Q hQ table hbound offset x

/-- Paper: lower elimination in b:local-window, b:thm-window-transfer.
The original readout partition makes each actual cell product constant. -/
theorem shiftedCellProduct_cell_constant {ι : Type*} (s : Finset ι) (Q : ι → ℕ)
    (hQ : ∀ i ∈ s, 0 < Q i) (table : ι → ℕ → ℂ) (offset : ι → ℝ)
    (a : (windowPartition s Q offset).points) (x : ℝ) (hax : a.val ≤ x)
    (hxnext : x < (windowPartition s Q offset).next a.val) :
    shiftedCellProduct s Q table offset (x : UnitAddCircle) =
      shiftedCellProduct s Q table offset (a.val : UnitAddCircle) := by
  unfold shiftedCellProduct
  apply Finset.prod_congr rfl
  intro i hi
  rw [← AddCircle.coe_add, ← AddCircle.coe_add, circleCellValue_coe, circleCellValue_coe]
  rw [windowReadout_cell_constant s Q offset hi (hQ i hi) a x hax hxnext]

/-- Paper: lower elimination in b:local-window, b:thm-window-transfer.
The actual bounded cell product has the same exact finite arc expansion. -/
theorem shiftedCellProduct_expansion {ι : Type*} (s : Finset ι) (Q : ι → ℕ)
    (hQ : ∀ i ∈ s, 0 < Q i) (table : ι → ℕ → ℂ) (offset : ι → ℝ)
    (x : UnitAddCircle) :
    shiftedCellProduct s Q table offset x =
      ∑ a : (windowPartition s Q offset).points,
        arcStep ((windowPartition s Q offset).cell a)
          (shiftedCellProduct s Q table offset (a.val : UnitAddCircle)) x :=
  (windowPartition s Q offset).expansion _
    (shiftedCellProduct_cell_constant s Q hQ table offset) x

/-- Paper: lower elimination in b:local-window, b:thm-window-transfer. Haar replacement of
arbitrary bounded cell values keeps the original linear jump budget and the original finite
law. -/
theorem shiftedCellProduct_haar_error {ι κ : Type*} [Fintype κ]
    (p : FiniteLaw κ) (u : κ → UnitAddCircle) (s : Finset ι) (Q : ι → ℕ)
    (hQ : ∀ i ∈ s, 0 < Q i) (table : ι → ℕ → ℂ)
    (hbound : ∀ i ∈ s, ∀ v, v < Q i → ‖table i v‖ ≤ 1)
    (offset : ι → ℝ) {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (hdiscrepancy : ∀ A : ArcSet,
      |p.real (fun k => if u k ∈ A.carrier then 1 else 0) - A.length| ≤ epsilon) :
    ‖p.complex (fun k => shiftedCellProduct s Q table offset (u k)) -
      ∫ x, shiftedCellProduct s Q table offset x‖ ≤
        (2 + ∑ i ∈ s, (Q i : ℝ)) * epsilon := by
  let P := windowPartition s Q offset
  have h := represented_window_discrepancy p u (shiftedCellProduct s Q table offset)
    P.cell (fun a => shiftedCellProduct s Q table offset (a.val : UnitAddCircle))
    (shiftedCellProduct_expansion s Q hQ table offset)
    (fun _ => norm_shiftedCellProduct_le_one s Q hQ table hbound offset _)
    hepsilon hdiscrepancy
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ hepsilon
  have hc := windowPartition_card_le s Q offset
  simpa only [Fintype.card_coe, P, Nat.cast_add, Nat.cast_ofNat, Nat.cast_sum] using
    (show ((windowPartition s Q offset).points.card : ℝ) ≤
      ((2 + ∑ i ∈ s, Q i : ℕ) : ℝ) by exact_mod_cast hc)

end GelfondSarnak.Local
