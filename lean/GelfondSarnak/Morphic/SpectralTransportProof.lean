import GelfondSarnak.Morphic.SpectralCalculus
import GelfondSarnak.Morphic.TransferStatements
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Proof of `d:spectral-transport` (last clause)

Let `ν` be `R`-invariant, `ξ ≪ ν` be `S = R^a`-invariant and `r = dξ/dν`. The level sets of
`r` are `S`-invariant mod `ν`. On `A_m = {r ≥ 1/m}` one has `ν|_{A_m} ≤ m ξ`, hence
`‖P(U_S) (1_{A_m} F)‖²_{L²(ν)} ≤ m ‖P(U_S) F‖²_{L²(ξ)}` for every analytic polynomial `P`;
spectral domination (Fejér–Riesz) gives absolutely continuous `S`-spectrum of `1_{A_m} F`
in `L²(ν)`, and the covering `t ↦ at` gives absolutely continuous `R`-spectrum.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate BigOperators ENNReal

variable {Z : Type*} [MeasurableSpace Z]

/-! ### Level sets of an invariant density -/

/-- The level sets `{c ≤ dξ/dν}` of the density of an `S`-invariant `ξ ≪ ν` with respect to
an `S`-invariant `ν` are `S`-invariant mod `ν` (`0 < c < ∞`). -/
theorem preimage_levelSet_ae_eq {S : Z → Z} {ν ξ : Measure Z} [IsFiniteMeasure ν]
    [IsFiniteMeasure ξ] (hSν : MeasurePreserving S ν ν) (hSξ : MeasurePreserving S ξ ξ)
    (hξν : ξ ≪ ν) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) :
    S ⁻¹' {z | c ≤ ξ.rnDeriv ν z} =ᵐ[ν] {z | c ≤ ξ.rnDeriv ν z} := by
  set r := ξ.rnDeriv ν with hr
  have hrm : Measurable r := Measure.measurable_rnDeriv ξ ν
  set A := {z | c ≤ r z} with hA
  have hAm : MeasurableSet A := measurableSet_le measurable_const hrm
  set B := S ⁻¹' A with hB
  have hBm : MeasurableSet B := hSν.measurable hAm
  have hνB : ν B = ν A := hSν.measure_preimage hAm.nullMeasurableSet
  have hξB : ξ B = ξ A := hSξ.measure_preimage hAm.nullMeasurableSet
  have hset : ∀ s, MeasurableSet s → ξ s = ∫⁻ z in s, r z ∂ν := fun s hs =>
    (Measure.setLIntegral_rnDeriv hξν s).symm
  -- the two differences have the same `ν`- and `ξ`-measure
  have hdiff : ∀ (μ : Measure Z) [IsFiniteMeasure μ], μ B = μ A → μ (B \ A) = μ (A \ B) := by
    intro μ _ h
    have e1 := measure_inter_add_diff B hAm (μ := μ)
    have e2 := measure_inter_add_diff A hBm (μ := μ)
    rw [Set.inter_comm] at e2
    rw [h, ← e2] at e1
    exact (ENNReal.add_right_inj (measure_ne_top _ _)).mp e1
  have hν1 := hdiff ν hνB
  have hξ1 := hdiff ξ hξB
  -- on `A \ B`, `r ≥ c`
  have hlow : c * ν (A \ B) ≤ ξ (A \ B) := by
    rw [hset _ (hAm.diff hBm), ← setLIntegral_const]
    exact setLIntegral_mono hrm fun z hz => hz.1
  -- `ν (B \ A) = 0`
  have h0 : ν (B \ A) = 0 := by
    by_contra hne
    have hlt : ∫⁻ z in B \ A, r z ∂ν < ∫⁻ z in B \ A, c ∂ν := by
      refine setLIntegral_strict_mono (hBm.diff hAm) hne measurable_const ?_ ?_
      · rw [← hset _ (hBm.diff hAm)]; exact measure_ne_top _ _
      · exact Eventually.of_forall fun z hz => lt_of_not_ge hz.2
    rw [← hset _ (hBm.diff hAm), setLIntegral_const] at hlt
    have : ξ (B \ A) < ξ (B \ A) := by
      calc ξ (B \ A) < c * ν (B \ A) := hlt
        _ = c * ν (A \ B) := by rw [hν1]
        _ ≤ ξ (A \ B) := hlow
        _ = ξ (B \ A) := hξ1.symm
    exact lt_irrefl _ this
  have h1 : ν (A \ B) = 0 := hν1 ▸ h0
  exact (ae_eq_set.mpr ⟨h0, h1⟩)

/-- `ν|_{A_m} ≤ m ξ` on `A_m = {1/m ≤ dξ/dν}`. -/
theorem restrict_levelSet_le {ν ξ : Measure Z} [IsFiniteMeasure ν] [IsFiniteMeasure ξ]
    (hξν : ξ ≪ ν) {m : ℕ} (hm : 1 ≤ m) :
    ν.restrict {z | (m : ℝ≥0∞)⁻¹ ≤ ξ.rnDeriv ν z} ≤ (m : ℝ≥0∞) • ξ := by
  set r := ξ.rnDeriv ν with hr
  have hrm : Measurable r := Measure.measurable_rnDeriv ξ ν
  set A := {z | (m : ℝ≥0∞)⁻¹ ≤ r z} with hA
  have hAm : MeasurableSet A := measurableSet_le measurable_const hrm
  have hm0 : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [Measure.le_iff]
  intro s hs
  rw [Measure.restrict_apply hs, Measure.smul_apply, smul_eq_mul]
  have h1 : (m : ℝ≥0∞)⁻¹ * ν (s ∩ A) ≤ ξ (s ∩ A) := by
    rw [← Measure.setLIntegral_rnDeriv hξν, ← setLIntegral_const]
    exact setLIntegral_mono hrm fun z hz => hz.2
  calc ν (s ∩ A) = (m : ℝ≥0∞) * ((m : ℝ≥0∞)⁻¹ * ν (s ∩ A)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hm0 (ENNReal.natCast_ne_top m), one_mul]
    _ ≤ (m : ℝ≥0∞) * ξ (s ∩ A) := by gcongr
    _ ≤ (m : ℝ≥0∞) * ξ s := by gcongr; exact Set.inter_subset_left

/-! ### Koopman iterates as functions -/

theorem koopman_iterate_ae {μ : Measure Z} {S : Z → Z} (hS : MeasurePreserving S μ μ)
    {G : Z → ℂ} (hG : MemLp G 2 μ) (k : ℕ) :
    (((⇑(koopman hS))^[k] (hG.toLp G) : Lp ℂ 2 μ) : Z → ℂ) =ᵐ[μ] G ∘ S^[k] := by
  induction k with
  | zero => exact MemLp.coeFn_toLp hG
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      have h1 := Lp.coeFn_compMeasurePreserving ((⇑(koopman hS))^[k] (hG.toLp G)) hS
      have h2 := ih.comp_tendsto hS.quasiMeasurePreserving.tendsto_ae
      refine h1.trans (h2.trans (Eventually.of_forall fun z => ?_))
      simp only [Function.comp_apply]
      rw [Function.iterate_succ_apply]

theorem koopman_poly_ae {μ : Measure Z} {S : Z → Z} (hS : MeasurePreserving S μ μ)
    {G : Z → ℂ} (hG : MemLp G 2 μ) (K : ℕ) (c : ℕ → ℂ) :
    ((∑ k ∈ Finset.range K, c k • (⇑(koopman hS))^[k] (hG.toLp G) : Lp ℂ 2 μ) : Z → ℂ)
      =ᵐ[μ] fun z => ∑ k ∈ Finset.range K, c k * G (S^[k] z) := by
  induction K with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact Lp.coeFn_zero ℂ 2 μ
  | succ K ih =>
      simp only [Finset.sum_range_succ]
      refine (Lp.coeFn_add _ _).trans ?_
      filter_upwards [ih, Lp.coeFn_smul (c K) ((⇑(koopman hS))^[K] (hG.toLp G)),
        koopman_iterate_ae hS hG K] with z h1 h2 h3
      rw [Pi.add_apply, h1, h2, Pi.smul_apply, h3, smul_eq_mul]
      rfl

theorem norm_koopman_poly {μ : Measure Z} {S : Z → Z} (hS : MeasurePreserving S μ μ)
    {G : Z → ℂ} (hG : MemLp G 2 μ) (K : ℕ) (c : ℕ → ℂ) :
    ‖∑ k ∈ Finset.range K, c k • (⇑(koopman hS))^[k] (hG.toLp G)‖ =
      (eLpNorm (fun z => ∑ k ∈ Finset.range K, c k * G (S^[k] z)) 2 μ).toReal := by
  rw [Lp.norm_def, eLpNorm_congr_ae (koopman_poly_ae hS hG K c)]

/-! ### The transport -/

/-- Paper: d:spectral-transport (last clause), proved from the standard facts of
`MorphicInputs/SpectralFacts.lean`. This proves `SpectralTransport`. -/
theorem spectralTransport_of (hHg : MorphicInputs.HerglotzIsometry)
    (hD : MorphicInputs.SpectralDomination) (hC : MorphicInputs.CoveringAbsCont) :
    SpectralTransport := by
  intro Z _ R S a ha hSR ν ξ _ _ hR hS hξν F hF hAC m hm
  have hSeq : S = R^[a] := funext hSR
  have hSν : MeasurePreserving S ν ν := by rw [hSeq]; exact hR.iterate a
  set r := ξ.rnDeriv ν with hr
  have hrm : Measurable r := Measure.measurable_rnDeriv ξ ν
  set A := {z | (m : ℝ≥0∞)⁻¹ ≤ r z} with hA
  have hAm : MeasurableSet A := measurableSet_le measurable_const hrm
  have hm0 : (m : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top m)
  have hmt : (m : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (by exact_mod_cast (by omega : m ≠ 0))
  have hle := restrict_levelSet_le hξν hm
  have hmK : (m : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top m
  -- `1_A F ∈ L²(ν)`
  have hFA : MemLp (A.indicator F) 2 ν :=
    (memLp_indicator_iff_restrict hAm).mpr (hF.of_measure_le_smul hmK hle)
  refine ⟨hFA, ?_⟩
  -- invariance of `A` under the iterates of `S`
  have hinv : ∀ k : ℕ, (S^[k]) ⁻¹' A =ᵐ[ν] A := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [Function.iterate_succ, Set.preimage_comp]
        exact (hSν.quasiMeasurePreserving.preimage_ae_eq ih).trans
          (preimage_levelSet_ae_eq hSν hS hξν hm0 hmt)
  -- the polynomial domination for `U_S`
  have hpoly : ∀ (K : ℕ) (c : ℕ → ℂ),
      ‖∑ k ∈ Finset.range K, c k • (⇑(koopman hSν))^[k] (hFA.toLp (A.indicator F))‖ ^ 2 ≤
        (m : ℝ) * ‖∑ k ∈ Finset.range K, c k • (⇑(koopman hS))^[k] (hF.toLp F)‖ ^ 2 := by
    intro K c
    rw [norm_koopman_poly, norm_koopman_poly]
    set Q : Z → ℂ := fun z => ∑ k ∈ Finset.range K, c k * F (S^[k] z) with hQ
    have hQA : (fun z => ∑ k ∈ Finset.range K, c k * A.indicator F (S^[k] z)) =ᵐ[ν]
        A.indicator Q := by
      have hall : ∀ᵐ z ∂ν, ∀ k ∈ Finset.range K, (z ∈ (S^[k]) ⁻¹' A ↔ z ∈ A) := by
        refine (Filter.eventually_all_finset _).mpr fun k _ => ?_
        filter_upwards [hinv k] with z hz
        exact Iff.of_eq hz
      filter_upwards [hall] with z hz
      by_cases hzA : z ∈ A
      · rw [Set.indicator_of_mem hzA]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Set.indicator_of_mem (show S^[k] z ∈ A from (hz k hk).mpr hzA)]
      · rw [Set.indicator_of_notMem hzA]
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Set.indicator_of_notMem (show S^[k] z ∉ A from fun h => hzA ((hz k hk).mp h)),
          mul_zero]
    rw [eLpNorm_congr_ae hQA, eLpNorm_indicator_eq_eLpNorm_restrict hAm]
    have hb := eLpNorm_le_of_measure_le_smul (f := Q) (p := 2) hle
    have hfin : eLpNorm Q 2 ξ ≠ ∞ := by
      have := norm_koopman_poly hS hF K c
      have hmem := (Lp.memLp (∑ k ∈ Finset.range K, c k • (⇑(koopman hS))^[k] (hF.toLp F)))
      rw [← eLpNorm_congr_ae (koopman_poly_ae hS hF K c)]
      exact hmem.eLpNorm_ne_top
    have hpow : ((m : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞)).toReal).toReal = Real.sqrt m := by
      rw [show (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) by norm_num, ← ENNReal.toReal_rpow,
        ENNReal.toReal_natCast, Real.sqrt_eq_rpow]
    have h1 : (eLpNorm Q 2 (ν.restrict A)).toReal ≤ Real.sqrt m * (eLpNorm Q 2 ξ).toReal := by
      rw [← hpow, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hmK) hfin) hb
    have h0 : 0 ≤ (eLpNorm Q 2 (ν.restrict A)).toReal := ENNReal.toReal_nonneg
    calc (eLpNorm Q 2 (ν.restrict A)).toReal ^ 2
        ≤ (Real.sqrt m * (eLpNorm Q 2 ξ).toReal) ^ 2 := by gcongr
      _ = (m : ℝ) * (eLpNorm Q 2 ξ).toReal ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  have hACS : HasACSpectrum (koopman hSν) (hFA.toLp (A.indicator F)) :=
    hasACSpectrum_of_poly_le hD hHg hAC (Nat.cast_nonneg m) hpoly
  -- from `S = R^a` to `R`
  obtain ⟨σS, hσS, hσSac⟩ := hACS
  obtain ⟨σR, hσR⟩ := hHg _ (koopman hR) (hFA.toLp (A.indicator F))
  have := hσR.1
  have := hσS.1
  refine ⟨σR, hσR, ?_⟩
  have hpowv : ∀ n : ℕ, (⇑(koopman hSν))^[n] (hFA.toLp (A.indicator F)) =
      (⇑(koopman hR))^[a * n] (hFA.toLp (A.indicator F)) := by
    intro n
    refine Lp.ext ?_
    refine (koopman_iterate_ae hSν hFA n).trans
      ((koopman_iterate_ae hR hFA (a * n)).trans (Eventually.of_forall fun z => ?_)).symm
    simp only [Function.comp_apply]
    rw [hSeq, ← Function.iterate_mul, mul_comm]
  have hmap := isSpectralMeasure_map_nsmul hσR a hpowv
  have := hmap.1
  have heq : σR.map (fun t => a • t) = σS :=
    measure_eq_of_fourier_eq fun n => by rw [hmap.2 n, hσS.2 n]
  exact hC a ha σR (heq ▸ hσSac)

end

end GelfondSarnak.Morphic
