module

public import GelfondSarnak.Local.LowerData
public import GelfondSarnak.Local.FiniteCarryMeasure
public import GelfondSarnak.Local.PowerClosing

@[expose] public section

/-! # The complete lower moment saving under the original data measure -/

set_option autoImplicit false
noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators

namespace GelfondSarnak.Local

/-- Paper: lower elimination in b:local-window.
The actual lower data tests and original single-offset marginals imply
the power-saving moment bound. The good event is never renormalized;
its contribution is bounded using the total original data mass. -/
theorem lower_moment_power_saving {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {a r Q W L d q : ℕ}
    (μ : Measure Ω) [IsFiniteMeasure μ] (E : Set Ω) (hE : MeasurableSet E)
    (ha : 0 < a) (hQ : 4 ≤ Q) (hq : 2 ≤ q) (k : ℕ) (hQeq : q ^ k = Q)
    (hW : (Q : ℝ) ^ (100 : ℝ) ≤ (W : ℝ)) (hL : Q ^ 6 * W ≤ L)
    (hsize : (a + 1) * W ≤ L) (hd : 1 ≤ d)
    (w : Fin r → ℕ → ℝ) (hw : ∀ j, w j 0 = 0) (j₀ : Fin r)
    (hactive : 0 < carryDefect q (w j₀)) (base grid : Fin a → ℕ)
    (hgrid : ∀ j, 4 ≤ grid j ∧ grid j ≤ Q) (weight : Fin a → ℕ → ℝ)
    (data : Ω → LowerAffineDatum a r) (hdata : ∀ x ∈ E, (data x).Valid Q L d)
    (hc₀ : ∀ x, (data x).retainedOffsets j₀ = 0)
    {C C₀ ξ : ℝ} (hC : 1 ≤ C) (hcompare : ∀ j, (Q : ℝ) ≤ C * grid j)
    (hC₀ : 0 ≤ C₀) (hξ : 0 < ξ) (hξcap : ξ ≤ 1 / 10)
    (hbudget : ((a : ℝ) + 1) * ξ ≤ carrySavingExponent (a + 1) r q (w j₀))
    (hmargin : ∀ j, j ≠ j₀ → OriginalMarginalBound μ E
      (fun x => windowResiduesModulo (pow_pos (by omega : 0 < q) k) Q
        (data x).retainedOffsets j) C₀) :
    (∫ x in E, lowerAffineQuantity q Q L w base grid weight (data x) ^ (2 ^ a) ∂μ) ≤
      ((24 : ℝ) ^ a * (max (μ.real univ) C₀ * Real.exp (3 / 4 : ℝ)) +
        lowerErrorConstant a r d C * μ.real univ) * (Q : ℝ) ^ (-ξ) := by
  letI : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  have hQr : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hQone : (1 : ℝ) ≤ Q := by exact_mod_cast (by omega : 1 ≤ Q)
  let σ : ℝ := (Q : ℝ) ^ (-ξ)
  let F (x : Ω) := lowerAffineQuantity q Q L w base grid weight (data x) ^ (2 ^ a)
  let A (x : Ω) := haarWindowCorrelation (volume : Measure UnitAddCircle)
    (AddMonoidHom.id UnitAddCircle) q Q w (data x).retainedOffsets a
  let M := (24 / σ) ^ a
  let K := lowerErrorConstant a r d C
  have hK : 0 ≤ K := lowerErrorConstant_nonneg a r d (zero_le_one.trans hC)
  have hσpos : 0 < σ := Real.rpow_pos_of_pos hQr _
  have hσone : σ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hQone (by linarith)
  have hσlower : (Q : ℝ) ^ (-1 / 10 : ℝ) ≤ σ :=
    Real.rpow_le_rpow_of_exponent_le hQone (by linarith)
  have hFnonneg (x : Ω) : 0 ≤ F x := pow_nonneg (lowerAffineQuantity_nonneg ..) _
  have hFone (x : Ω) : F x ≤ 1 :=
    pow_le_one₀ (lowerAffineQuantity_nonneg ..) (lowerAffineQuantity_le_one ..)
  have hFi : Integrable F μ := Integrable.of_bound (measurable_of_countable F).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hFnonneg x)] using hFone x))
  have hAi : Integrable A μ := integrable_haarWindowCorrelation μ volume
    (AddMonoidHom.id UnitAddCircle) measurable_id q Q w (fun x => (data x).retainedOffsets)
    (fun _ => measurable_of_countable _)
  have hp (x : Ω) (hx : x ∈ E) : F x ≤ M * A x + K * σ :=
    lowerAffineQuantity_power_le ha hQ hW hL hsize hd q w base grid hgrid weight
      hC hcompare hσlower hσone (data x) (hdata x hx)
  have hi := setIntegral_mono_on hFi.integrableOn
    ((hAi.const_mul M).add (integrable_const (K * σ))).integrableOn hE hp
  change (∫ x in E, F x ∂μ) ≤ ∫ x in E, (M * A x + K * σ) ∂μ at hi
  rw [integral_add (hAi.const_mul M).integrableOn (integrable_const (K * σ)),
    integral_const_mul, setIntegral_const, smul_eq_mul] at hi
  have hcarry := randomOffsetPowerSaving_finiteMeasure (n := a) μ E hq
    (by omega : 0 < Q) k (by rw [hQeq]) w hw j₀ hactive (fun x => (data x).retainedOffsets)
    (fun _ => measurable_of_countable _) hc₀ C₀ hC₀ hmargin
  have hQreal : (q : ℝ) ^ k = Q := by exact_mod_cast hQeq
  rw [hQreal] at hcarry
  have hcarry' : (∫ x in E, A x ∂μ) ≤
      (max (μ.real univ) C₀ * Real.exp (3 / 4 : ℝ)) *
        (Q : ℝ) ^ (-carrySavingExponent (a + 1) r q (w j₀)) := by
    apply hcarry.trans
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hQr.le _)
    exact mul_le_mul_of_nonneg_left (carry_exponential_le (a + 1) r hq (w j₀))
      (le_trans hC₀ (le_max_right _ _))
  have hpower := noise_carry_power_budget hQone
    (show 0 ≤ max (μ.real univ) C₀ * Real.exp (3 / 4 : ℝ) by positivity) a hbudget
  have hmain := (mul_le_mul_of_nonneg_left hcarry' (by positivity : 0 ≤ M)).trans hpower
  have hmass := measureReal_mono (subset_univ E) (μ := μ)
  have herr := mul_le_mul_of_nonneg_left hmass (mul_nonneg hK hσpos.le)
  dsimp only [F, K, σ] at *
  nlinarith

end GelfondSarnak.Local
