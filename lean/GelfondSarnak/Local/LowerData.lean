module

public import GelfondSarnak.Local.LowerErrorBudget

@[expose] public section

/-! # The complete lower-elimination estimate as a function of original data -/

set_option autoImplicit false
noncomputable section
open Classical MeasureTheory
open scoped BigOperators

namespace GelfondSarnak.Local

/-- The data remaining after the upper windows have been eliminated. -/
structure LowerAffineDatum (a r : ℕ) where
  retainedOffsets : Fin r → ℝ
  retainedOrigin : ℝ
  retainedSlope : ℝ
  retainedResidual : Fin r → ℤ → ℝ
  discardedOffsets : Fin a → ℝ
  discardedSlopes : Fin a → ℝ
  discardedResidual : Fin a → Polynomial ℝ

/-- The original lower tests and residual bounds. -/
def LowerAffineDatum.Valid {a r : ℕ} (data : LowerAffineDatum a r) (Q L d : ℕ) : Prop :=
  (∀ j (y : ℤ), |(y : ℝ)| ≤ 3 * L → |data.retainedResidual j y| ≤ 1 / (Q : ℝ) ^ 10) ∧
  (∀ j, (data.discardedResidual j).natDegree ≤ d) ∧
  (∀ j (y : ℝ), |y| ≤ 3 * L → |(data.discardedResidual j).eval y| ≤ 1 / (Q : ℝ) ^ 10) ∧
  Drawing.SlopeNonresonance Q 50 data.retainedSlope 30 ∧
  (∀ j, Drawing.LowerSlopeAlternative Q 50 (data.discardedSlopes j) data.retainedSlope)

/-- The actual lower-window average, retaining the original interval. -/
def lowerAffineQuantity {a r : ℕ} (q Q L : ℕ) (w : Fin r → ℕ → ℝ)
    (base grid : Fin a → ℕ) (weight : Fin a → ℕ → ℝ) (data : LowerAffineDatum a r) : ℝ :=
  ‖intervalMean 0 L (fun t =>
    (∏ j, digitWindow q Q (w j) (data.retainedOrigin + data.retainedSlope * (t : ℝ) +
      data.retainedOffsets j + data.retainedResidual j t)) *
    ∏ j, digitWindow (base j) (grid j) (weight j)
      ((Stability.perturbedAffine (data.discardedOffsets j) (data.discardedSlopes j)
        (data.discardedResidual j)).eval (t : ℝ)))‖

theorem lowerAffineQuantity_nonneg {a r : ℕ} (q Q L : ℕ) (w : Fin r → ℕ → ℝ)
    (base grid : Fin a → ℕ) (weight : Fin a → ℕ → ℝ) (data : LowerAffineDatum a r) :
    0 ≤ lowerAffineQuantity q Q L w base grid weight data := norm_nonneg _

theorem lowerAffineQuantity_le_one {a r : ℕ} (q Q L : ℕ) (w : Fin r → ℕ → ℝ)
    (base grid : Fin a → ℕ) (weight : Fin a → ℕ → ℝ) (data : LowerAffineDatum a r) :
    lowerAffineQuantity q Q L w base grid weight data ≤ 1 := by
  apply norm_intervalMean_le
  intro t
  simp only [norm_mul, norm_prod, norm_digitWindow, Finset.prod_const_one, one_mul, le_refl]

/-- Paper: lower elimination in b:local-window.
The original data tests imply the full concrete lower bound with one
structural error constant, uniform in every digit weight and coefficient. -/
theorem lowerAffineQuantity_power_le {a r Q W L d : ℕ} (ha : 0 < a) (hQ : 4 ≤ Q)
    (hW : (Q : ℝ) ^ (100 : ℝ) ≤ (W : ℝ)) (hL : Q ^ 6 * W ≤ L)
    (hsize : (a + 1) * W ≤ L) (hd : 1 ≤ d)
    (q : ℕ) (w : Fin r → ℕ → ℝ) (base grid : Fin a → ℕ)
    (hgrid : ∀ j, 4 ≤ grid j ∧ grid j ≤ Q) (weight : Fin a → ℕ → ℝ)
    {C σ : ℝ} (hC : 1 ≤ C) (hcompare : ∀ j, (Q : ℝ) ≤ C * grid j)
    (hσ : (Q : ℝ) ^ (-1 / 10 : ℝ) ≤ σ) (hσone : σ ≤ 1)
    (data : LowerAffineDatum a r) (hdata : data.Valid Q L d) :
    lowerAffineQuantity q Q L w base grid weight data ^ (2 ^ a) ≤
      (24 / σ) ^ a * haarWindowCorrelation (volume : Measure UnitAddCircle)
        (AddMonoidHom.id UnitAddCircle) q Q w data.retainedOffsets a +
          lowerErrorConstant a r d C * σ := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hWpos : 0 < W := by exact_mod_cast (Real.rpow_pos_of_pos hQr 100).trans_le hW
  have hσweak : 1 / (Q : ℝ) ≤ σ := by
    apply (div_le_iff₀ hQr).2
    simpa only [mul_comm] using Drawing.lowerDraw_linear_budget (by omega : 1 ≤ Q) hσ hσone
  have h := lower_affine_elimination ha hQ hW hL hsize hd q w data.retainedOffsets
    data.retainedOrigin data.retainedSlope data.retainedResidual hdata.1
    base grid hgrid weight data.discardedOffsets data.discardedSlopes data.discardedResidual
    hdata.2.1 hdata.2.2.1 hσ hσone hdata.2.2.2.1 hdata.2.2.2.2
  have herr := lower_error_budget (a := a) (r := r) (d := d) hQ hWpos hL grid hgrid hC hcompare hσweak
  unfold lowerAffineQuantity
  linarith

end GelfondSarnak.Local
