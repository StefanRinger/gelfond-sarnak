import GelfondSarnak.LocalLaws.MixedMomentsC

/-!
# Mixed laws: smoothing errors of one retained digit

Paper, Section `cllt:jointcentral`: "Put `Δ = D₁^{-1/8}`. Normalize the centred readouts by
`q` and apply Lemma `a:readout-smoothing` with dimension `1` or `2`, `B = O_q(1)` and `K = D₁`.
It gives mean absolute replacement error `O_q(D₁^{-1/8}) = O_q(Δ)`". With our Fejér order `K`:
* `mixed_zeck_arith_smooth`, `mixed_ord_arith_smooth`: on the arithmetic sample, the error is
  `C(B K^{-1/8} + K^d η)` when all nonzero single-mode means are at most `η`;
* `mixed_zeck_model_smooth`, `mixed_ord_model_smooth`: in the model the single-mode means vanish
  (`F_h > K`, `q^j > K`) and the error is `C B K^{-1/8}`.
The constants come from `readoutSmoothing_holds` through `ost_readout_finite` and do not depend on
the sample, the height or `K`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst UnitAddTorus
open scoped goldenRatio

theorem ostProj_continuous {ι : Type} : Continuous (ostProj (ι := ι)) := by
  unfold ostProj
  exact continuous_pi fun m => (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply m)

theorem mixedZeckPt0_continuous (h : ℕ) : Continuous (mixedZeckPt0 h) := by
  unfold mixedZeckPt0
  exact ostProj_continuous.comp (continuous_id.smul continuous_const)

theorem mixed_sample_wt_sum (b : Bool) (X : ℝ) (hX : 2 ≤ X) :
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (sampleWeight b).value n / sampleSize b X = 1 := by
  rw [← Finset.sum_div, mixed_sum_sampleWeight, div_self (mixed_sampleSize_pos b hX).ne']

theorem mixed_sample_wt_nonneg (b : Bool) (X : ℝ) (n : ℕ) :
    0 ≤ (sampleWeight b).value n / sampleSize b X :=
  div_nonneg (mixed_sampleWeight_nonneg b n) (mixed_sampleSize_nonneg b X)

theorem mixed_sample_sum_complex (b : Bool) (X : ℝ) (F : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (((sampleWeight b).value n / sampleSize b X : ℝ) : ℂ) * F n =
      ∫ n, F n ∂(mixedSampleMeasure b X) := by
  rw [mixed_integral_sampleMeasure]
  exact Finset.sum_congr rfl fun n _ => by rw [Complex.real_smul]

theorem mixed_sample_sum_real (b : Bool) (X : ℝ) (F : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ((sampleWeight b).value n / sampleSize b X) * F n =
      ∫ n, F n ∂(mixedSampleMeasure b X) := by
  rw [mixed_integral_sampleMeasure]
  exact Finset.sum_congr rfl fun n _ => by rw [smul_eq_mul]

/-- Paper: the smoothing error of a Zeckendorf digit on the arithmetic sample. -/
theorem mixed_zeck_arith_smooth : ∃ C B : ℝ, 0 ≤ C ∧ 1 ≤ B ∧
    ∀ (q : ℕ) (b : Bool) (X : ℝ), 2 ≤ X → ∀ h K : ℕ, 3 ≤ h → 2 ≤ K →
    ∀ (η : ℝ) (v : ℕ → ℕ),
      (∀ k : Fin 2 → ℤ, k ≠ 0 → (∀ i, |k i| ≤ (K : ℤ)) →
        ‖∫ n, eR ((v n : ℝ) * MixedMode.freq q (zeckMode h k)) ∂(mixedSampleMeasure b X)‖ ≤ η) →
      ∫ n, ‖mixedZeckRd h (mixedZeckPt h (v n)) -
          fejerSmooth K (mixedZeckRd h) (mixedZeckPt h (v n))‖ ∂(mixedSampleMeasure b X) ≤
        C * (B * (K : ℝ) ^ (-(1 / 8 : ℝ)) + (K : ℝ) ^ 2 * η) := by
  obtain ⟨C, hC0, hC⟩ := ost_readout_finite readoutSmoothing_holds (Fin 2)
  obtain ⟨B, hB1, hB⟩ := ostDigitRd_thick 1
  refine ⟨C, B, hC0, hB1, fun q b X hX h K hh hK η v hfour => ?_⟩
  have := (hC (mixedZeckRd h) B K η (Finset.Icc 1 ⌊X⌋₊)
    (fun n => (sampleWeight b).value n / sampleSize b X) (fun n => mixedZeckPt h (v n))
    (mixedZeckRd_measurable h) (mixedZeckRd_norm_le h hh) hB1
    (fun δ hδ _ => hB fibOneA fibOneA_bounded (h - 2) (by omega) δ hδ)
    (fun n _ => mixed_sample_wt_nonneg b X n) (mixed_sample_wt_sum b X hX).le hK
    (fun k hk hkK => by
      rw [mixed_sample_sum_complex]
      simp_rw [mixed_zeck_phase q h hh]
      exact hfour k hk hkK)).1
  rw [mixed_sample_sum_real] at this
  simpa [Fintype.card_fin] using this

/-- Paper: the smoothing error of an ordinary digit on the arithmetic sample. -/
theorem mixed_ord_arith_smooth : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : ℕ), 1 ≤ q → ∀ (b : Bool) (X : ℝ), 2 ≤ X → ∀ j K : ℕ, 2 ≤ K →
    ∀ (η : ℝ) (v : ℕ → ℕ),
      (∀ c : Fin 1 → ℤ, c ≠ 0 → (∀ i, |c i| ≤ (K : ℤ)) →
        ‖∫ n, eR ((v n : ℝ) * MixedMode.freq q (.ord j (c 0))) ∂(mixedSampleMeasure b X)‖ ≤ η) →
      ∫ n, ‖mixedOrdRd q (mixedOrdPt q j (v n)) -
          fejerSmooth K (mixedOrdRd q) (mixedOrdPt q j (v n))‖ ∂(mixedSampleMeasure b X) ≤
        C * (2 * q * (K : ℝ) ^ (-(1 / 8 : ℝ)) + (K : ℝ) * η) := by
  obtain ⟨C, hC0, hC⟩ := ost_readout_finite readoutSmoothing_holds (Fin 1)
  refine ⟨C, hC0, fun q hq b X hX j K hK η v hfour => ?_⟩
  have hq1 : (1 : ℝ) ≤ 2 * q := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have := (hC (mixedOrdRd q) (2 * q) K η (Finset.Icc 1 ⌊X⌋₊)
    (fun n => (sampleWeight b).value n / sampleSize b X) (fun n => mixedOrdPt q j (v n))
    (mixedOrdRd_measurable q) (mixedOrdRd_norm_le q hq) hq1
    (fun δ hδ _ => mixedOrdRd_thick q hq δ hδ)
    (fun n _ => mixed_sample_wt_nonneg b X n) (mixed_sample_wt_sum b X hX).le hK
    (fun c hc hcK => by
      rw [mixed_sample_sum_complex]
      simp_rw [mixed_ord_phase]
      exact hfour c hc hcK)).1
  rw [mixed_sample_sum_real] at this
  simpa [Fintype.card_fin] using this

/-- Paper: the smoothing error of a Zeckendorf digit in the model ("coprimality with
`F_h > D₁` on the circle side"). -/
theorem mixed_zeck_model_smooth : ∃ C B : ℝ, 0 ≤ C ∧ 1 ≤ B ∧
    ∀ h K : ℕ, 3 ≤ h → 2 ≤ K → (K : ℤ) < Nat.fib h →
      ∫ s in Set.Ico (0 : ℝ) 1, ‖mixedZeckRd h (mixedZeckPt0 h s) -
          fejerSmooth K (mixedZeckRd h) (mixedZeckPt0 h s)‖ ≤
        C * (B * (K : ℝ) ^ (-(1 / 8 : ℝ))) := by
  obtain ⟨C, hC0, hC⟩ := readoutSmoothing_holds (Fin 2)
  obtain ⟨B, hB1, hB⟩ := ostDigitRd_thick 1
  refine ⟨C, B, hC0, hB1, fun h K hh hK hKF => ?_⟩
  set f := mixedZeckRd h
  set ν : Measure (UnitAddTorus (Fin 2)) :=
    Measure.map (mixedZeckPt0 h) (volume.restrict (Set.Ico (0 : ℝ) 1))
  have hmeas : AEMeasurable (mixedZeckPt0 h) (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    (mixedZeckPt0_continuous h).measurable.aemeasurable
  have hν : ν Set.univ ≤ 1 := by
    rw [Measure.map_apply (mixedZeckPt0_continuous h).measurable MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      Real.volume_Ico]
    simp
  have hfour : ∀ k : Fin 2 → ℤ, k ≠ 0 → (∀ i, |k i| ≤ (K : ℤ)) →
      ‖∫ x, mFourier k x ∂ν‖ ≤ 0 := by
    intro k hk hkK
    rw [integral_map hmeas (continuous_mFourier_apply k).aestronglyMeasurable]
    simp_rw [mixed_zeck_phase0 h hh]
    rw [mixed_integral_eR_int, if_neg (mixed_zeckU_ne_zero h hh k hk
      (fun i => lt_of_le_of_lt (hkK i) hKF))]
    simp
  have := (hC f (ostJump f) B ν K 0 (mixedZeckRd_measurable h) (mixedZeckRd_norm_le h hh)
    (ostJump_closed f) (ostJump_const f) hB1
    (fun δ hδ _ => hB fibOneA fibOneA_bounded (h - 2) (by omega) δ hδ) hν hK hfour).1
  have hint : ∫ x, ‖f x - fejerSmooth K f x‖ ∂ν =
      ∫ s in Set.Ico (0 : ℝ) 1, ‖f (mixedZeckPt0 h s) - fejerSmooth K f (mixedZeckPt0 h s)‖ := by
    rw [integral_map hmeas]
    exact ((mixedZeckRd_measurable h).aestronglyMeasurable.sub
      (continuous_fejerSmooth (by omega) (mixedZeckRd_measurable h).aestronglyMeasurable
        (mixedZeckRd_norm_le h hh)).aestronglyMeasurable).norm
  rw [← hint]
  have h2 := norm_nonneg ((∫ x, f x ∂ν) - ((ν Set.univ).toReal : ℂ) * ∫ x, f x)
  simp only [mul_zero, add_zero] at this
  linarith

/-- Paper: the smoothing error of an ordinary digit in the model ("`q^j > D₁` on the
ordinary side"). -/
theorem mixed_ord_model_smooth : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : ℕ), 2 ≤ q → ∀ j J K : ℕ, j ≤ J → 2 ≤ K → (K : ℤ) < (q : ℤ) ^ j →
      ∑ V ∈ range (q ^ J), ((q : ℝ) ^ J)⁻¹ * ‖mixedOrdRd q (mixedOrdPt q j V) -
          fejerSmooth K (mixedOrdRd q) (mixedOrdPt q j V)‖ ≤
        C * (2 * q * (K : ℝ) ^ (-(1 / 8 : ℝ))) := by
  obtain ⟨C, hC0, hC⟩ := ost_readout_finite readoutSmoothing_holds (Fin 1)
  refine ⟨C, hC0, fun q hq j J K hjJ hK hKq => ?_⟩
  have hq1 : 1 ≤ q := by omega
  have hq1' : (1 : ℝ) ≤ 2 * q := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    linarith
  have hqJ : (0 : ℝ) < (q : ℝ) ^ J := by positivity
  have := (hC (mixedOrdRd q) (2 * q) K 0 (range (q ^ J)) (fun _ => ((q : ℝ) ^ J)⁻¹)
    (fun V => mixedOrdPt q j V) (mixedOrdRd_measurable q) (mixedOrdRd_norm_le q hq1) hq1'
    (fun δ hδ _ => mixedOrdRd_thick q hq1 δ hδ) (fun _ _ => (inv_pos.2 hqJ).le)
    (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      rw [mul_inv_cancel₀ hqJ.ne'])
    hK
    (fun c hc hcK => by
      unfold mixedOrdPt
      have h0 := mixedOrd_model_coeff q hq hjJ c hc (lt_of_le_of_lt (hcK 0) hKq)
      push_cast at h0 ⊢
      rw [h0, norm_zero])).1
  simpa using this

end GelfondSarnak.LocalLaws
