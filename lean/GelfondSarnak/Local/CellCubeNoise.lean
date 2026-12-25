import GelfondSarnak.Local.CellValueProducts
import GelfondSarnak.Local.CubeWindows
import GelfondSarnak.Automata.CellCubes

/-! # Original linear noise budgets for bounded cell-table cubes

The cube is the actual `Automata.realCellCube`, including zero entries.
Its factors are reindexed exactly as conjugated cell tables. Each noisy
cube increment produces its literal subset-sum shift at every vertex.
-/

set_option autoImplicit false
noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators

namespace GelfondSarnak.Local

/-- The literal conjugated table at one actual cube vertex and position. -/
def cellCubeTable {a s : ℕ} (table : Fin s → ℕ → ℂ)
    (index : CubeVertex a × Fin s) (v : ℕ) : ℂ :=
  conjugatePow index.1.card (table index.2 v)

/-- The actual translated readout offset at one cube vertex. -/
def cellCubeOffset {a s : ℕ} (offset : Fin s → ℝ) (z : Fin a → ℝ)
    (index : CubeVertex a × Fin s) : ℝ :=
  (∑ i ∈ index.1, z i) + offset index.2

/-- Paper: b:thm-window-transfer.
The actual cell-table cube is exactly its finite product of conjugated
circle-cell values, with every original offset still present. -/
theorem realCellCube_eq_circleCellProduct {a s : ℕ} (Q : ℕ)
    (table : Fin s → ℕ → ℂ) (offset : Fin s → ℝ) (z : Fin a → ℝ)
    (x : UnitAddCircle) :
    Automata.realCellCube Q table offset (circleRepresentative x) z =
      ∏ index : CubeVertex a × Fin s,
        circleCellValue Q (cellCubeTable table index)
          (x + (cellCubeOffset offset z index : UnitAddCircle)) := by
  unfold Automata.realCellCube Automata.functionCube Automata.cellWindowProduct
  simp_rw [conjugatePow_prod]
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro vertex _
  apply Finset.prod_congr rfl
  intro j _
  rw [circleCellValue_add_real]
  simp only [cellCubeTable, cellCubeOffset, add_assoc]

/-- Paper: b:thm-window-transfer.
Conjugation preserves the bound on each actual readout cell. -/
theorem norm_cellCubeTable_le_one {a s Q : ℕ}
    (table : Fin s → ℕ → ℂ)
    (hbound : ∀ j v, v < Q → ‖table j v‖ ≤ 1)
    (index : CubeVertex a × Fin s) (v : ℕ) (hv : v < Q) :
    ‖cellCubeTable table index v‖ ≤ 1 := by
  simpa only [cellCubeTable, norm_conjugatePow] using hbound index.2 v hv

/-- Paper: b:thm-window-transfer.
Actual bounded cell cubes are Haar integrable in their original base point. -/
theorem integrable_realCellCube {a s Q : ℕ} (hQ : 0 < Q)
    (table : Fin s → ℕ → ℂ)
    (hbound : ∀ j v, v < Q → ‖table j v‖ ≤ 1)
    (offset : Fin s → ℝ) (z : Fin a → ℝ) :
    Integrable (fun x : UnitAddCircle =>
      Automata.realCellCube Q table offset (circleRepresentative x) z) := by
  simp_rw [realCellCube_eq_circleCellProduct]
  exact integrable_circleCellProduct (Finset.univ : Finset (CubeVertex a × Fin s))
    (fun _ => Q) (fun _ _ => hQ) (cellCubeTable table)
    (fun index _ v hv => norm_cellCubeTable_le_one table hbound index v hv)
    (cellCubeOffset offset z)

/-- Paper: b:thm-window-transfer.
Noise in the cube increments induces precisely the original subset-sum shift. -/
theorem cellCubeOffset_add {a s : ℕ} (offset : Fin s → ℝ) (z eta : Fin a → ℝ)
    (index : CubeVertex a × Fin s) :
    cellCubeOffset offset (fun i => z i + eta i) index =
      cellCubeOffset offset z index + ∑ i ∈ index.1, eta i := by
  simp only [cellCubeOffset, Finset.sum_add_distrib]
  ring

/-- Paper: b:thm-window-transfer.
Bounded cell cubes have the same original linear noise budget as digit
phase cubes. No division by a possibly zero cell value is performed. -/
theorem integral_norm_cellCube_noise_error {a s Q : ℕ} (hQ : 0 < Q)
    (table : Fin s → ℕ → ℂ)
    (hbound : ∀ j v, v < Q → ‖table j v‖ ≤ 1)
    (offset : Fin s → ℝ) (z eta : Fin a → ℝ)
    {delta : ℝ} (hdelta : 0 ≤ delta) (heta : ∀ i, |eta i| ≤ delta) :
    (∫ x : UnitAddCircle,
      ‖Automata.realCellCube Q table offset (circleRepresentative x) z -
        Automata.realCellCube Q table offset (circleRepresentative x)
          (fun i => z i + eta i)‖) ≤
      4 * (Q : ℝ) * s * 2 ^ a * a * delta := by
  have h := integral_norm_circleCellProduct_sub_translate_le
    (Finset.univ : Finset (CubeVertex a × Fin s)) (fun _ => Q)
    (fun _ _ => hQ) (cellCubeTable table)
    (fun index _ v hv => norm_cellCubeTable_le_one table hbound index v hv)
    (cellCubeOffset offset z) (fun index => ∑ i ∈ index.1, eta i)
  simp_rw [realCellCube_eq_circleCellProduct]
  have heq : cellCubeOffset offset (fun i => z i + eta i) =
      fun index => cellCubeOffset offset z index + ∑ i ∈ index.1, eta i :=
    funext (cellCubeOffset_add offset z eta)
  rw [heq]
  apply h.trans
  calc
    (∑ index : CubeVertex a × Fin s, 4 * (Q : ℝ) * |∑ i ∈ index.1, eta i|) ≤
        ∑ _index : CubeVertex a × Fin s, 4 * (Q : ℝ) * ((a : ℝ) * delta) :=
      Finset.sum_le_sum (fun index _ => mul_le_mul_of_nonneg_left
        (cube_subset_shift_le eta hdelta heta index.1) (by positivity))
    _ = _ := by simp [CubeVertex, Fintype.card_finset]; ring

/-- Paper: b:thm-window-transfer.
The norm of the actual Haar cube integral changes by the same uniform
noise budget, without discarding the retained cell values. -/
theorem cellCube_norm_noise_error {a s Q : ℕ} (hQ : 0 < Q)
    (table : Fin s → ℕ → ℂ)
    (hbound : ∀ j v, v < Q → ‖table j v‖ ≤ 1)
    (offset : Fin s → ℝ) (z eta : Fin a → ℝ)
    {delta : ℝ} (hdelta : 0 ≤ delta) (heta : ∀ i, |eta i| ≤ delta) :
    |‖∫ x : UnitAddCircle,
        Automata.realCellCube Q table offset (circleRepresentative x) z‖ -
      ‖∫ x : UnitAddCircle,
        Automata.realCellCube Q table offset (circleRepresentative x)
          (fun i => z i + eta i)‖| ≤
      4 * (Q : ℝ) * s * 2 ^ a * a * delta := by
  apply (abs_norm_sub_norm_le _ _).trans
  rw [← integral_sub (integrable_realCellCube hQ table hbound offset z)
    (integrable_realCellCube hQ table hbound offset (fun i => z i + eta i))]
  exact (norm_integral_le_integral_norm _).trans
    (integral_norm_cellCube_noise_error hQ table hbound offset z eta hdelta heta)

end GelfondSarnak.Local
