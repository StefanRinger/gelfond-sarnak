module

public import GelfondSarnak.Local.LowerMoment
public import GelfondSarnak.Local.FiniteMoments
public import GelfondSarnak.Local.DefectGain

@[expose] public section

/-! # Uniform lower contraction under the original data measure -/

set_option autoImplicit false
noncomputable section
open Classical MeasureTheory Set

namespace GelfondSarnak.Local

/-- Paper: lower elimination and final roots in b:local-window.
All constants precede the digit weights, original data space, good event,
and affine coefficients. Defect zero and zero data mass are included.
The only distribution inputs are the original one-offset marginals and
the original bad-event mass; the whole lower elimination is proved.
-/
theorem exists_uniform_lower_contraction (a r d q : ℕ)
    (ha : 0 < a) (hr : 0 < r) (hd : 1 ≤ d) (hq : 2 ≤ q)
    (C M C₀ B : ℝ) (hC : 1 ≤ C) (hM : 0 ≤ M) (hC₀ : 0 ≤ C₀) (hB : 0 ≤ B) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
    ∀ (Ω : Type) [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
      (μ : Measure Ω) [IsFiniteMeasure μ], μ.real univ ≤ M →
    ∀ (E : Set Ω), MeasurableSet E →
    ∀ (Q W L k : ℕ), 4 ≤ Q → q ^ k = Q →
      (Q : ℝ) ^ (100 : ℝ) ≤ (W : ℝ) → Q ^ 6 * W ≤ L → (a + 1) * W ≤ L →
    ∀ (w : Fin r → ℕ → ℝ), (∀ j, w j 0 = 0) →
    ∀ (j₀ : Fin r) (base grid : Fin a → ℕ),
      (∀ j, 4 ≤ grid j ∧ grid j ≤ Q) → (∀ j, (Q : ℝ) ≤ C * grid j) →
    ∀ (weight : Fin a → ℕ → ℝ) (data : Ω → LowerAffineDatum a r),
      (∀ x ∈ E, (data x).Valid Q L d) →
      (∀ x, (data x).retainedOffsets j₀ = 0) →
      μ.real Eᶜ ≤ B / Q →
      (∀ j, j ≠ j₀ → OriginalMarginalBound μ E
        (fun x => windowResiduesModulo (pow_pos (by omega : 0 < q) k) Q
          (data x).retainedOffsets j) C₀) →
      (∫ x, lowerAffineQuantity q Q L w base grid weight (data x) ∂μ) ≤
        K * (Q : ℝ) ^ (-c * carryDefect q (w j₀)) := by
  obtain ⟨c₀, hc₀, hgain⟩ := exists_uniform_local_gain a r ha hr q hq
  let E₀ := lowerErrorConstant a r d C
  have hE₀ : 0 ≤ E₀ := lowerErrorConstant_nonneg a r d (zero_le_one.trans hC)
  let K₀ := (24 : ℝ) ^ a * (max M C₀ * Real.exp (3 / 4 : ℝ)) + E₀ * M
  have hK₀ : 0 ≤ K₀ := by dsimp [K₀]; positivity
  let K := max M (K₀ + B) + 1
  have hKpos : 0 < K := by dsimp [K]; have := le_max_left M (K₀ + B); linarith
  refine ⟨c₀ / ((2 : ℝ) ^ a), K, div_pos hc₀ (by positivity), hKpos, ?_⟩
  intro Ω _ _ _ μ _ hmass E hE Q W L k hQ hQeq hW hL hsize w hw j₀ base grid hgrid hcompare weight data hdata hzero hbad hmargin
  let f := fun x => lowerAffineQuantity q Q L w base grid weight (data x)
  have hf : Measurable f := measurable_of_countable _
  have hfnonneg : ∀ x, 0 ≤ f x := fun _ => lowerAffineQuantity_nonneg ..
  have hfone : ∀ x, f x ≤ 1 := fun _ => lowerAffineQuantity_le_one ..
  have hQr : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hQone : (1 : ℝ) ≤ Q := by exact_mod_cast (by omega : 1 ≤ Q)
  have hD := carryDefect_nonneg q (w j₀)
  by_cases hzeroD : carryDefect q (w j₀) = 0
  · have hi : (∫ x, f x ∂μ) ≤ μ.real univ := by
      have h := integral_mono_of_nonneg
        (Filter.Eventually.of_forall hfnonneg) (integrable_const (μ := μ) (1 : ℝ))
        (Filter.Eventually.of_forall hfone)
      simpa only [integral_const, smul_eq_mul, mul_one] using h
    rw [hzeroD, mul_zero, Real.rpow_zero, mul_one]
    have hMK : M ≤ K := by dsimp [K]; exact (le_max_left _ _).trans (by linarith)
    exact hi.trans (hmass.trans hMK)
  · have hactive : 0 < carryDefect q (w j₀) := lt_of_le_of_ne hD (Ne.symm hzeroD)
    let ξ := c₀ * carryDefect q (w j₀)
    have hξ : 0 < ξ := mul_pos hc₀ hactive
    have hcap : ξ ≤ 1 / 10 := (hgain (w j₀)).1
    have hbudget : ((a : ℝ) + 1) * ξ ≤ carrySavingExponent (a + 1) r q (w j₀) := by
      have h := (hgain (w j₀)).2 a r (by omega) le_rfl (by omega) le_rfl
      have hden : 0 < 2 * ((a : ℝ) + 1) := by positivity
      have hmul := (le_div_iff₀ hden).1 h
      dsimp only [ξ]
      nlinarith
    have hm := lower_moment_power_saving μ E hE ha hQ hq k hQeq hW hL hsize hd
      w hw j₀ hactive base grid hgrid weight data hdata hzero hC hcompare hC₀ hξ hcap hbudget hmargin
    have hKle : (24 : ℝ) ^ a * (max (μ.real univ) C₀ * Real.exp (3 / 4 : ℝ)) +
        E₀ * μ.real univ ≤ K₀ := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (max_le_max hmass le_rfl) (Real.exp_pos _).le) (by positivity)
      · exact mul_le_mul_of_nonneg_left hmass hE₀
    have hgood : (∫ x in E, f x ^ (2 ^ a) ∂μ) ≤ K₀ * (Q : ℝ) ^ (-ξ) :=
      hm.trans (mul_le_mul_of_nonneg_right hKle (Real.rpow_nonneg hQr.le _))
    have hsmall : 1 / (Q : ℝ) ≤ (Q : ℝ) ^ (-ξ) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hQone (by linarith)
    have hbad' : μ.real Eᶜ ≤ B * (Q : ℝ) ^ (-ξ) := by
      apply hbad.trans
      simpa only [div_eq_mul_inv, one_div, one_mul] using mul_le_mul_of_nonneg_left hsmall hB
    have hwhole := complete_good_event_moment μ f hf hfnonneg hfone (2 ^ a) E hE hgood hbad'
    have hroot := finite_measure_power_bound μ f hf hfnonneg hfone hQr (add_nonneg hK₀ hB)
      (pow_pos (by omega : 0 < 2) a) hwhole
    have hconst : max (μ.real univ) (K₀ + B) ≤ K := by
      exact (max_le_max hmass le_rfl).trans (by dsimp [K]; linarith)
    apply hroot.trans
    have hexp : -ξ / ((2 ^ a : ℕ) : ℝ) = -(c₀ / (2 : ℝ) ^ a) * carryDefect q (w j₀) := by
      dsimp only [ξ]
      push_cast
      ring
    rw [hexp]
    exact mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg hQr.le _)

end GelfondSarnak.Local
