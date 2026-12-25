import GelfondSarnak.Local.CellCubeNoise
import GelfondSarnak.Local.CubeNorm
import GelfondSarnak.Automata.HaarCellBound

/-! # The actual measurable retained cube norm for bounded cell tables

The norm is taken after the base-point Haar integral and before the increment integral. The
resulting correlation is the bounded function correlation, with no scalar phase representation.
-/

set_option autoImplicit false
noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators

namespace GelfondSarnak.Local

/-- The base-point Haar norm of the actual retained cell-table cube. -/
def cellCubeNorm {a s : ℕ} (Q : ℕ) (table : Fin s → ℕ → ℂ)
    (offset : Fin s → ℝ) (z : Fin a → UnitAddCircle) : ℝ :=
  ‖∫ x : UnitAddCircle,
    Automata.functionCube
      (Automata.haarCellProduct (AddMonoidHom.id UnitAddCircle) Q table offset) z x‖

/-- Paper: b:thm-window-transfer. Only the actual readout range
is used to bound the retained Haar cell product. -/
theorem norm_haarCellProduct_of_cell_bound {s Q : ℕ} (hQ : 0 < Q)
    (table : Fin s → ℕ → ℂ) (hbound : ∀ j v, v < Q → ‖table j v‖ ≤ 1)
    (offset : Fin s → ℝ) (x : UnitAddCircle) :
    ‖Automata.haarCellProduct (AddMonoidHom.id UnitAddCircle) Q table offset x‖ ≤ 1 := by
  unfold Automata.haarCellProduct Automata.cellWindowProduct
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun j _ => norm_cellValue_le_one hQ (table j) (hbound j) _)

/-- Paper: b:thm-window-transfer. The retained Haar cube norm is nonnegative. -/
theorem cellCubeNorm_nonneg {a s : ℕ} (Q : ℕ) (table : Fin s → ℕ → ℂ)
    (offset : Fin s → ℝ) (z : Fin a → UnitAddCircle) :
    0 ≤ cellCubeNorm Q table offset z := norm_nonneg _

/-- Paper: b:thm-window-transfer. Bounded actual tables give
a retained Haar cube norm at most one, including zero entries. -/
theorem cellCubeNorm_le_one {a s Q : ℕ} (hQ : 0 < Q)
    (table : Fin s → ℕ → ℂ) (hbound : ∀ j v, v < Q → ‖table j v‖ ≤ 1)
    (offset : Fin s → ℝ) (z : Fin a → UnitAddCircle) :
    cellCubeNorm Q table offset z ≤ 1 := by
  letI : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    ⟨UnitAddCircle.measure_univ⟩
  apply (norm_integral_le_of_norm_le_const (μ := (volume : Measure UnitAddCircle))
    (C := (1 : ℝ)) (Filter.Eventually.of_forall (fun x =>
      Automata.norm_functionCube_le_one _
        (norm_haarCellProduct_of_cell_bound hQ table hbound offset) z x))).trans_eq
  simp

/-- Paper: b:thm-window-transfer. The actual retained cube norm is measurable in all circle
increments. -/
theorem measurable_cellCubeNorm {a s : ℕ} (Q : ℕ) (table : Fin s → ℕ → ℂ)
    (offset : Fin s → ℝ) : Measurable (cellCubeNorm (a := a) Q table offset) := by
  have hm := Automata.measurable_functionCube (a := a)
    (Automata.haarCellProduct (AddMonoidHom.id UnitAddCircle) Q table offset)
    (Automata.measurable_haarCellProduct (AddMonoidHom.id UnitAddCircle)
      measurable_id Q table offset)
  exact hm.stronglyMeasurable.integral_prod_right'.norm.measurable

/-- Paper: b:lem-randomoffsets, b:thm-window-transfer. Integrating the actual cube norm
gives exactly the bounded-function correlation. -/
theorem integral_cellCubeNorm {a s : ℕ} (Q : ℕ) (table : Fin s → ℕ → ℂ)
    (offset : Fin s → ℝ) :
    (∫ z, cellCubeNorm (a := a) Q table offset z) =
      Automata.functionWindowCorrelation (volume : Measure UnitAddCircle)
        (Automata.haarCellProduct (AddMonoidHom.id UnitAddCircle) Q table offset) a := rfl

/-- Paper: b:thm-window-transfer. The circle cell cube uses
the original real lifts, with the canonical base-point representative. -/
theorem haarCellCube_eq_real_lifts {a s : ℕ} (Q : ℕ) (table : Fin s → ℕ → ℂ)
    (offset : Fin s → ℝ) (x : UnitAddCircle) (z : Fin a → ℝ) :
    Automata.functionCube
      (Automata.haarCellProduct (AddMonoidHom.id UnitAddCircle) Q table offset)
      (fun i => (z i : UnitAddCircle)) x =
      Automata.realCellCube Q table offset (circleRepresentative x) z :=
  Automata.haarCellCube_eq_real (AddMonoidHom.id UnitAddCircle) Q table offset
    x (fun i => (z i : UnitAddCircle)) (circleRepresentative x) z
    (coe_circleRepresentative x).symm (fun _ => rfl)

/-- Paper: b:thm-window-transfer. Any real lifts of the actual
circle increments give the same retained cell cube under the Haar integral. -/
theorem cellCubeNorm_real_lifts {a s : ℕ} (Q : ℕ) (table : Fin s → ℕ → ℂ)
    (offset : Fin s → ℝ) (z : Fin a → ℝ) :
    cellCubeNorm Q table offset (fun i => (z i : UnitAddCircle)) =
      ‖∫ x : UnitAddCircle,
        Automata.realCellCube Q table offset (circleRepresentative x) z‖ := by
  simp only [cellCubeNorm, haarCellCube_eq_real_lifts]

/-- Paper: lower elimination in b:local-window, b:thm-window-transfer.
Actual bounded retained cubes have the original linear increment-noise cost. -/
theorem cellCubeNorm_add_noise_le {a s Q : ℕ} (hQ : 0 < Q)
    (table : Fin s → ℕ → ℂ) (hbound : ∀ j v, v < Q → ‖table j v‖ ≤ 1)
    (offset : Fin s → ℝ) (z : Fin a → ℝ) (y : Fin a → UnitAddCircle)
    {delta : ℝ} (hdelta : 0 ≤ delta)
    (hy : ∀ i, |circleRepresentative (y i)| ≤ delta) :
    cellCubeNorm Q table offset (fun i => (z i : UnitAddCircle)) ≤
      cellCubeNorm Q table offset (fun i => y i + (z i : UnitAddCircle)) +
        4 * (Q : ℝ) * s * 2 ^ a * a * delta := by
  have h := cellCube_norm_noise_error hQ table hbound offset z
    (fun i => circleRepresentative (y i)) hdelta hy
  rw [← cellCubeNorm_real_lifts, ← cellCubeNorm_real_lifts] at h
  have heq : (fun i => ((z i + circleRepresentative (y i) : ℝ) : UnitAddCircle)) =
      fun i => y i + (z i : UnitAddCircle) := by
    funext i
    rw [AddCircle.coe_add, coe_circleRepresentative, add_comm]
  rw [heq] at h
  linarith [(le_abs_self _).trans h]

end GelfondSarnak.Local
