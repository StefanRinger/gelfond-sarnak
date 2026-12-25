import GelfondSarnak.Automata.FunctionCubes
import GelfondSarnak.Carry.WindowModels

/-!
# Exact cell-table cubes and finite carry averages

Every table is evaluated at the actual floor readout. The finite average
retains all offsets and all initial fractional carries. The identities
apply to arbitrary bounded tables, including the actual centered entries.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical MeasureTheory
open scoped BigOperators ComplexConjugate

/-- The actual product of shifted cell tables. -/
def cellWindowProduct {s : ℕ} (Q : ℕ) (table : Fin s → ℕ → ℂ)
    (c : Fin s → ℝ) (x : ℝ) : ℂ :=
  ∏ j, table j (windowReadout Q (x + c j))

/-- The actual real cube of the cell-table product. -/
def realCellCube {a s : ℕ} (Q : ℕ) (table : Fin s → ℕ → ℂ)
    (c : Fin s → ℝ) (x₀ : ℝ) (x : Fin a → ℝ) : ℂ :=
  functionCube (cellWindowProduct Q table c) x x₀

/-- The same vertex product, read through the actual finite carry arithmetic. -/
def finiteCellCube {a s : ℕ} (Q : ℕ) (table : Fin s → ℕ → ℂ)
    (u : CarryInput a Q) (D : Fin s → Fin Q) (r : CarryState a s) : ℂ :=
  ∏ ω : CubeVertex a, conjugatePow ω.card
    (∏ j, table j (carryRemainder Q u.1.val (fun i => (u.2 i).val)
      (D j).val (r j ω).val ω))

/-- The normalized complete finite cube average, including every initial carry. -/
def finiteCellAverage {a s : ℕ} (Q : ℕ) (table : Fin s → ℕ → ℂ)
    (D : Fin s → Fin Q) (r : CarryState a s) : ℂ :=
  ((Q ^ (a + 1) : ℕ) : ℂ)⁻¹ * ∑ u : CarryInput a Q, finiteCellCube Q table u D r

/-- Paper: b:finite-window. Every table cube is bounded by one
whenever its actual individual entries are bounded by one. -/
theorem norm_cellWindowProduct_le_one {s : ℕ} (Q : ℕ)
    (table : Fin s → ℕ → ℂ) (hbound : ∀ j n, ‖table j n‖ ≤ 1)
    (c : Fin s → ℝ) (x : ℝ) : ‖cellWindowProduct Q table c x‖ ≤ 1 := by
  unfold cellWindowProduct
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hbound j _)

/-- Actual cell-table products are measurable, including all boundary cells. -/
theorem measurable_cellWindowProduct {s : ℕ} (Q : ℕ)
    (table : Fin s → ℕ → ℂ) (c : Fin s → ℝ) : Measurable (cellWindowProduct Q table c) := by
  apply Finset.measurable_prod
  intro j _
  exact (measurable_of_countable (table j)).comp
    ((measurable_windowReadout Q).comp (measurable_id.add_const (c j)))

/-- Paper: b:finite-window. Adding an integer preserves every actual
cell table and therefore its complete shifted product. -/
theorem cellWindowProduct_add_int {s : ℕ} (Q : ℕ)
    (table : Fin s → ℕ → ℂ) (c : Fin s → ℝ) (x : ℝ) (z : ℤ) :
    cellWindowProduct Q table c (x + z) = cellWindowProduct Q table c x := by
  unfold cellWindowProduct
  apply Finset.prod_congr rfl
  intro j _
  rw [show (x + (z : ℝ)) + c j = (x + c j) + z by ring, windowReadout_add_int]

/-- The canonical representative preserves the actual cell-table product. -/
theorem cellWindowProduct_fract {s : ℕ} (Q : ℕ)
    (table : Fin s → ℕ → ℂ) (c : Fin s → ℝ) (x : ℝ) :
    cellWindowProduct Q table c (Int.fract x) = cellWindowProduct Q table c x := by
  have h := cellWindowProduct_add_int Q table c (Int.fract x) ⌊x⌋
  simpa only [Int.fract_add_floor] using h.symm

/-- Paper: b:finite-window. Arbitrary integer changes in all cube
inputs preserve the exact cell-table cube. -/
theorem realCellCube_add_ints {a s : ℕ} (Q : ℕ) (table : Fin s → ℕ → ℂ)
    (c : Fin s → ℝ) (x₀ : ℝ) (x : Fin a → ℝ) (z₀ : ℤ) (z : Fin a → ℤ) :
    realCellCube Q table c (x₀ + z₀) (fun i => x i + z i) =
      realCellCube Q table c x₀ x := by
  unfold realCellCube functionCube
  apply Finset.prod_congr rfl
  intro ω _
  apply congrArg (conjugatePow ω.card)
  rw [Finset.sum_add_distrib]
  have heq : x₀ + (z₀ : ℝ) + ((∑ i ∈ ω, x i) + ∑ i ∈ ω, (z i : ℝ)) =
      (x₀ + ∑ i ∈ ω, x i) + ((z₀ + ∑ i ∈ ω, z i : ℤ) : ℝ) := by
    push_cast
    ring
  rw [heq, cellWindowProduct_add_int]

/-- Paper: b:finite-window. On every real input cell, the actual
entry-table cube is exactly the finite carry cube. -/
theorem realCellCube_cell {a s Q : ℕ} (hQ : 0 < Q) (table : Fin s → ℕ → ℂ)
    (c : Fin s → ℝ) (u : CarryInput a Q) (v₀ : ℝ) (v : Fin a → ℝ)
    (hv₀ : 0 ≤ v₀ ∧ v₀ < 1) (hv : ∀ i, 0 ≤ v i ∧ v i < 1) :
    realCellCube Q table c (((u.1.val : ℝ) + v₀) / Q)
      (fun i => (((u.2 i).val : ℝ) + v i) / Q) =
      finiteCellCube Q table u (windowOffsetResidues hQ c)
        (fractionalCarryState Q c v₀ v hv₀ hv) := by
  unfold realCellCube functionCube finiteCellCube cellWindowProduct
  apply Finset.prod_congr rfl
  intro ω _
  apply congrArg (conjugatePow ω.card)
  apply Finset.prod_congr rfl
  intro j _
  rw [windowReadout_cube_offset hQ _ _ v₀ v (c j) hv₀.1 (fun i => (hv i).1)]
  rfl

/-- Paper: b:finite-window. Translating arbitrary real inputs by all
finite grid points gives the exact finite carry average. Fractional
carries remain explicit and are never conditioned away. -/
theorem finite_realCellCube_translates {a s Q : ℕ} (hQ : 0 < Q)
    (table : Fin s → ℕ → ℂ) (c : Fin s → ℝ) (v₀ : ℝ) (v : Fin a → ℝ) :
    ((Q ^ (a + 1) : ℕ) : ℂ)⁻¹ * ∑ u : CarryInput a Q,
      realCellCube Q table c (v₀ + (u.1.val : ℝ) / Q)
        (fun i => v i + ((u.2 i).val : ℝ) / Q) =
      finiteCellAverage Q table (windowOffsetResidues hQ c)
        (fractionalCarryState Q c (Int.fract ((Q : ℝ) * v₀))
          (fun i => Int.fract ((Q : ℝ) * v i))
          ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
          (fun i => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩)) := by
  let D : CarryInput a Q :=
    (⟨windowReadout Q v₀, windowReadout_lt hQ v₀⟩,
      fun i => ⟨windowReadout Q (v i), windowReadout_lt hQ (v i)⟩)
  let ρ₀ := Int.fract ((Q : ℝ) * v₀)
  let ρ := fun i => Int.fract ((Q : ℝ) * v i)
  have heq (u : CarryInput a Q) :
      realCellCube Q table c (v₀ + (u.1.val : ℝ) / Q)
        (fun i => v i + ((u.2 i).val : ℝ) / Q) =
      realCellCube Q table c
        ((((carryInputTranslateEquiv hQ D u).1.val : ℝ) + ρ₀) / Q)
        (fun i => ((((carryInputTranslateEquiv hQ D u).2 i).val : ℝ) + ρ i) / Q) := by
    simp_rw [translate_cell_decomposition hQ]
    exact realCellCube_add_ints Q table c _ _ _ _
  simp_rw [heq]
  rw [(carryInputTranslateEquiv hQ D).sum_comp
    (fun u => realCellCube Q table c (((u.1.val : ℝ) + ρ₀) / Q)
      (fun i => (((u.2 i).val : ℝ) + ρ i) / Q))]
  simp only [realCellCube_cell hQ table c _ ρ₀ ρ
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (fun i => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩), finiteCellAverage]
  rfl

end
end GelfondSarnak.Automata
