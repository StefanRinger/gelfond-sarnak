import GelfondSarnak.Local.LowerCellElimination
import GelfondSarnak.Local.LowerData

/-! # The original lower affine data with actual bounded cell tables

The original datum and validity tests are reused literally. The resulting
moment bound retains its actual Haar cell correlation; it assumes no
contraction bound for that correlation or for the original inner mean.
-/

set_option autoImplicit false
noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators

namespace GelfondSarnak.Local

/-- The original lower-window average after replacing actual cell values. -/
def lowerCellAffineQuantity {a r : ℕ} (Q L : ℕ) (table : Fin r → ℕ → ℂ)
    (grid : Fin a → ℕ) (discarded : Fin a → ℕ → ℂ)
    (data : LowerAffineDatum a r) : ℝ :=
  ‖intervalMean 0 L (fun t =>
    (∏ j, table j (windowReadout Q
      (data.retainedOrigin + data.retainedSlope * (t : ℝ) +
        data.retainedOffsets j + data.retainedResidual j t))) *
    ∏ j, discarded j (windowReadout (grid j)
      ((Stability.perturbedAffine (data.discardedOffsets j) (data.discardedSlopes j)
        (data.discardedResidual j)).eval (t : ℝ))))‖

/-- Paper: b:local-window, b:thm-window-transfer. The actual lower cell average is nonnegative. -/
theorem lowerCellAffineQuantity_nonneg {a r : ℕ} (Q L : ℕ)
    (table : Fin r → ℕ → ℂ) (grid : Fin a → ℕ) (discarded : Fin a → ℕ → ℂ)
    (data : LowerAffineDatum a r) :
    0 ≤ lowerCellAffineQuantity Q L table grid discarded data := norm_nonneg _

/-- Paper: b:thm-window-transfer. Bounds only on the actual cells
bound the original lower mean, including zero entries in either family. -/
theorem lowerCellAffineQuantity_le_one {a r Q : ℕ} (hQ : 0 < Q) (L : ℕ)
    (table : Fin r → ℕ → ℂ) (htable : ∀ j v, v < Q → ‖table j v‖ ≤ 1)
    (grid : Fin a → ℕ) (hgrid : ∀ j, 0 < grid j)
    (discarded : Fin a → ℕ → ℂ)
    (hdiscarded : ∀ j v, v < grid j → ‖discarded j v‖ ≤ 1)
    (data : LowerAffineDatum a r) :
    lowerCellAffineQuantity Q L table grid discarded data ≤ 1 := by
  apply norm_intervalMean_le
  intro t
  rw [norm_mul, norm_prod, norm_prod]
  apply (mul_le_mul
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun j _ => norm_cellValue_le_one hQ (table j) (htable j) _))
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun j _ => norm_cellValue_le_one (hgrid j) (discarded j) (hdiscarded j) _))
    (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) zero_le_one).trans_eq
  exact one_mul 1

/-- Paper: lower elimination in b:local-window, b:thm-window-transfer.
The unchanged actual lower-data tests give the bounded retained cell
estimate with the structural error constant. -/
theorem lowerCellAffineQuantity_power_le {a r Q W L d : ℕ}
    (ha : 0 < a) (hQ : 4 ≤ Q)
    (hW : (Q : ℝ) ^ (100 : ℝ) ≤ (W : ℝ)) (hL : Q ^ 6 * W ≤ L)
    (hsize : (a + 1) * W ≤ L) (hd : 1 ≤ d)
    (table : Fin r → ℕ → ℂ) (htable : ∀ j v, v < Q → ‖table j v‖ ≤ 1)
    (grid : Fin a → ℕ) (hgrid : ∀ j, 4 ≤ grid j ∧ grid j ≤ Q)
    (discarded : Fin a → ℕ → ℂ)
    (hunit : ∀ j v, v < grid j → ‖discarded j v‖ = 1)
    {C sigma : ℝ} (hC : 1 ≤ C) (hcompare : ∀ j, (Q : ℝ) ≤ C * grid j)
    (hsigma : (Q : ℝ) ^ (-1 / 10 : ℝ) ≤ sigma) (hsigmaone : sigma ≤ 1)
    (data : LowerAffineDatum a r) (hdata : data.Valid Q L d) :
    lowerCellAffineQuantity Q L table grid discarded data ^ (2 ^ a) ≤
      (24 / sigma) ^ a * Automata.functionWindowCorrelation
        (volume : Measure UnitAddCircle)
        (Automata.haarCellProduct (AddMonoidHom.id UnitAddCircle) Q table data.retainedOffsets) a +
          lowerErrorConstant a r d C * sigma := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hWpos : 0 < W := by
    exact_mod_cast (Real.rpow_pos_of_pos hQr 100).trans_le hW
  have hsigmaWeak : 1 / (Q : ℝ) ≤ sigma := by
    apply (div_le_iff₀ hQr).2
    simpa only [mul_comm] using
      Drawing.lowerDraw_linear_budget (by omega : 1 ≤ Q) hsigma hsigmaone
  have h := lower_affine_cellValue_elimination ha hQ hW hL hsize hd table htable
    data.retainedOffsets data.retainedOrigin data.retainedSlope
    data.retainedResidual hdata.1 grid hgrid discarded hunit
    data.discardedOffsets data.discardedSlopes data.discardedResidual
    hdata.2.1 hdata.2.2.1 hsigma hsigmaone hdata.2.2.2.1 hdata.2.2.2.2
  have herr := lower_error_budget (a := a) (r := r) (d := d) hQ hWpos hL grid
    hgrid hC hcompare hsigmaWeak
  unfold lowerCellAffineQuantity
  linarith

/-- Paper: lower elimination in b:local-window, b:thm-window-transfer. The concrete bounded retained
estimate integrates under the original finite data measure on its original good event. The actual
Haar cell correlation remains inside the same event integral; neither the event nor the data measure
is renormalized. -/
theorem integrated_lowerCellAffineQuantity_power_le {Omega : Type*} [Fintype Omega]
    [MeasurableSpace Omega] [MeasurableSingletonClass Omega] {a r Q W L d : ℕ}
    (measure : Measure Omega) [IsFiniteMeasure measure]
    (event : Set Omega) (hevent : MeasurableSet event)
    (ha : 0 < a) (hQ : 4 ≤ Q)
    (hW : (Q : ℝ) ^ (100 : ℝ) ≤ (W : ℝ)) (hL : Q ^ 6 * W ≤ L)
    (hsize : (a + 1) * W ≤ L) (hd : 1 ≤ d)
    (table : Fin r → ℕ → ℂ) (htable : ∀ j v, v < Q → ‖table j v‖ ≤ 1)
    (grid : Fin a → ℕ) (hgrid : ∀ j, 4 ≤ grid j ∧ grid j ≤ Q)
    (discarded : Fin a → ℕ → ℂ)
    (hunit : ∀ j v, v < grid j → ‖discarded j v‖ = 1)
    (data : Omega → LowerAffineDatum a r)
    (hdata : ∀ point ∈ event, (data point).Valid Q L d)
    {C sigma : ℝ} (hC : 1 ≤ C) (hcompare : ∀ j, (Q : ℝ) ≤ C * grid j)
    (hsigma : (Q : ℝ) ^ (-1 / 10 : ℝ) ≤ sigma) (hsigmaone : sigma ≤ 1) :
    (∫ point in event,
      lowerCellAffineQuantity Q L table grid discarded (data point) ^ (2 ^ a) ∂measure) ≤
        (24 / sigma) ^ a *
          (∫ point in event, Automata.functionWindowCorrelation
            (volume : Measure UnitAddCircle)
            (Automata.haarCellProduct (AddMonoidHom.id UnitAddCircle) Q table
              (data point).retainedOffsets) a ∂measure) +
          lowerErrorConstant a r d C * sigma * measure.real event := by
  letI : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    ⟨UnitAddCircle.measure_univ⟩
  let F (point : Omega) :=
    lowerCellAffineQuantity Q L table grid discarded (data point) ^ (2 ^ a)
  let A (point : Omega) := Automata.functionWindowCorrelation
    (volume : Measure UnitAddCircle)
    (Automata.haarCellProduct (AddMonoidHom.id UnitAddCircle) Q table
      (data point).retainedOffsets) a
  let M : ℝ := (24 / sigma) ^ a
  let E : ℝ := lowerErrorConstant a r d C * sigma
  have hQpos : 0 < Q := by omega
  have hFnonneg (point : Omega) : 0 ≤ F point :=
    pow_nonneg (lowerCellAffineQuantity_nonneg ..) _
  have hFone (point : Omega) : F point ≤ 1 :=
    pow_le_one₀ (lowerCellAffineQuantity_nonneg ..)
      (lowerCellAffineQuantity_le_one hQpos L table htable grid
        (fun j => by have h := (hgrid j).1; omega) discarded
        (fun j v hv => (hunit j v hv).le) (data point))
  have hFi : Integrable F measure :=
    Integrable.of_bound (measurable_of_countable F).aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun point => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (hFnonneg point)] using hFone point))
  have hAnonneg (point : Omega) : 0 ≤ A point :=
    Automata.functionWindowCorrelation_nonneg _ _ _
  have hAone (point : Omega) : A point ≤ 1 := by
    have h := integral_mono_of_nonneg
      (μ := (volume : Measure (Fin a → UnitAddCircle)))
      (Filter.Eventually.of_forall
        (cellCubeNorm_nonneg (a := a) Q table (data point).retainedOffsets))
      (integrable_const (1 : ℝ))
      (Filter.Eventually.of_forall
        (cellCubeNorm_le_one hQpos table htable (data point).retainedOffsets))
    rw [integral_cellCubeNorm] at h
    simpa only [A, integral_const, probReal_univ, one_smul] using h
  have hAi : Integrable A measure :=
    Integrable.of_bound (measurable_of_countable A).aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun point => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (hAnonneg point)] using hAone point))
  have hpoint (point : Omega) (hpoint : point ∈ event) : F point ≤ M * A point + E :=
    lowerCellAffineQuantity_power_le ha hQ hW hL hsize hd table htable grid hgrid
      discarded hunit hC hcompare hsigma hsigmaone (data point) (hdata point hpoint)
  have hRHS : IntegrableOn (fun x => M * A x + E) event measure :=
    ((hAi.const_mul M).add (integrable_const E)).integrableOn
  have h := setIntegral_mono_on hFi.integrableOn hRHS hevent hpoint
  rw [integral_add (hAi.const_mul M).integrableOn (integrable_const E).integrableOn,
    integral_const_mul, setIntegral_const, smul_eq_mul] at h
  simpa only [F, A, M, E, mul_comm (measure.real event) E] using h

end GelfondSarnak.Local
