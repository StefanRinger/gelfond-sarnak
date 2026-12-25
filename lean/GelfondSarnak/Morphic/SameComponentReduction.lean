import GelfondSarnak.Morphic.SpectralTransportProof
import GelfondSarnak.Morphic.TransferStatements
import GelfondSarnak.Morphic.ACReduction

/-!
# `d:same-component` in the form of the paper, and its restricted use

The proof of `d:ac-transfer` restricts a pair limit `τ_{p,q}` to `X_i × X_i`,
normalizes it and applies Theorem `d:same-component` to the ergodic component `ν_i`.
This file states `d:same-component` for an ergodic invariant probability, as in the paper,
and proves from it the restricted form `SameComponentRestricted` used in
`acTransferInvariant_of`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology ComplexConjugate
open scoped BigOperators ENNReal

/-- Paper: d:same-component (Theorem "Two speeds on the same component") on the tagged
system with finitely many tags; proved from the statement on `X_w` (`SameComponentX`) in
`SameComponentTagged.lean`. For every ergodic invariant probability `ν` of the tagged system and
fixed `D ≥ 1` there is `p₀` such that for distinct primes `p, q > p₀`, every
`T^{Dp} × T^{Dq}`-invariant probability `τ` with both marginals dominated by `ν`, every `F ∈ L²(ν)`
with absolutely continuous `T`-spectrum and every `G ∈ L²(ν)` satisfy `∫ F(x) conj(G(y)) dτ = 0`.
The threshold does not depend on the observables or on `τ`.

Formalization: the paper writes `F_ac` for arbitrary `F`; the statement for all `F` with
absolutely continuous spectrum is the same statement. The paper assumes the marginals
absolutely continuous; its proof first bounds them by `Dp ν, Dq ν` (d:spectral-transport).
Here the bound `≤ K ν` is a hypothesis, which only weakens the statement. -/
def SameComponent : Prop :=
  ∀ (P : MorphicPresentation) (D : ℕ), 1 ≤ D →
    ∀ (ν : Measure P.SysPoint) [IsProbabilityMeasure ν] (hν : Ergodic (P.sysStep 1) ν),
    (∃ T : Set ℂ, T.Finite ∧ ν {p | p.2 ∉ T} = 0) →
    ∃ p₀ : ℕ, ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → p₀ < p → p₀ < q →
    ∀ (τ : Measure (P.SysPoint × P.SysPoint)) [IsProbabilityMeasure τ],
      MeasurePreserving (Prod.map (P.sysStep (D * p)) (P.sysStep (D * q))) τ τ →
    ∀ K : ℝ≥0∞, K ≠ ∞ → τ.map Prod.fst ≤ K • ν → τ.map Prod.snd ≤ K • ν →
    ∀ (F G : P.SysPoint → ℂ) (hF : MemLp F 2 ν), MemLp G 2 ν →
      HasACSpectrum (koopman hν.toMeasurePreserving) (hF.toLp F) →
      ∫ z, F z.1 * conj (G z.2) ∂τ = 0

variable {Z : Type} [MeasurableSpace Z]

/-- Polynomial norms under a dominated invariant measure: if `μ ≤ c ν`, then
`‖∑ a_k U_μ^k G‖² ≤ c ‖∑ a_k U_ν^k G‖²`. -/
theorem poly_norm_sq_le_of_le_smul {μ ν : Measure Z} {S : Z → Z}
    (hSμ : MeasurePreserving S μ μ) (hSν : MeasurePreserving S ν ν) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hle : μ ≤ c • ν) {G : Z → ℂ} (hGμ : MemLp G 2 μ) (hGν : MemLp G 2 ν) (K : ℕ)
    (a : ℕ → ℂ) :
    ‖∑ k ∈ Finset.range K, a k • (⇑(koopman hSμ))^[k] (hGμ.toLp G)‖ ^ 2 ≤
      c.toReal * ‖∑ k ∈ Finset.range K, a k • (⇑(koopman hSν))^[k] (hGν.toLp G)‖ ^ 2 := by
  rw [norm_koopman_poly, norm_koopman_poly]
  set Q : Z → ℂ := fun z => ∑ k ∈ Finset.range K, a k * G (S^[k] z) with hQ
  have hb := eLpNorm_le_of_measure_le_smul (f := Q) (p := 2) hle
  have hfin : eLpNorm Q 2 ν ≠ ∞ := by
    have hmem := (Lp.memLp (∑ k ∈ Finset.range K, a k • (⇑(koopman hSν))^[k] (hGν.toLp G)))
    rw [← eLpNorm_congr_ae (koopman_poly_ae hSν hGν K a)]
    exact hmem.eLpNorm_ne_top
  have hpow : (c ^ (1 / (2 : ℝ≥0∞)).toReal).toReal = Real.sqrt c.toReal := by
    rw [show (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) by norm_num, ← ENNReal.toReal_rpow,
      Real.sqrt_eq_rpow]
  have h1 : (eLpNorm Q 2 μ).toReal ≤ Real.sqrt c.toReal * (eLpNorm Q 2 ν).toReal := by
    rw [← hpow, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hc) hfin) hb
  have h0 : 0 ≤ (eLpNorm Q 2 μ).toReal := ENNReal.toReal_nonneg
  calc (eLpNorm Q 2 μ).toReal ^ 2
      ≤ (Real.sqrt c.toReal * (eLpNorm Q 2 ν).toReal) ^ 2 := by gcongr
    _ = c.toReal * (eLpNorm Q 2 ν).toReal ^ 2 := by
        rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]

/-- Absolutely continuous spectrum passes to a dominated invariant measure. -/
theorem hasACSpectrum_of_le_smul (hD : MorphicInputs.SpectralDomination)
    (hHg : MorphicInputs.HerglotzIsometry) {μ ν : Measure Z} {S : Z → Z}
    (hSμ : MeasurePreserving S μ μ) (hSν : MeasurePreserving S ν ν) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hle : μ ≤ c • ν) {G : Z → ℂ} (hGμ : MemLp G 2 μ) (hGν : MemLp G 2 ν)
    (hAC : HasACSpectrum (koopman hSν) (hGν.toLp G)) :
    HasACSpectrum (koopman hSμ) (hGμ.toLp G) :=
  hasACSpectrum_of_poly_le hD hHg hAC ENNReal.toReal_nonneg
    (poly_norm_sq_le_of_le_smul hSμ hSν hc hle hGμ hGν)

omit [MeasurableSpace Z] in
/-- An invariant set stays invariant under all iterates. -/
theorem preimage_iterate_eq_of_preimage_eq {T : Z → Z} {A : Set Z} (hA : T ⁻¹' A = A) :
    ∀ n : ℕ, T^[n] ⁻¹' A = A
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ, Set.preimage_comp, preimage_iterate_eq_of_preimage_eq hA n, hA]

/-- Paper: the restriction step in the proof of d:ac-transfer: "Restrict to
`X_i × X_i` and normalize if the mass is positive. Theorem d:same-component gives zero
pairing there." Proves `SameComponentRestricted` from `SameComponent`. -/
theorem sameComponentRestricted_of (hHg : MorphicInputs.HerglotzIsometry)
    (hD : MorphicInputs.SpectralDomination) (hSC : SameComponent) :
    SameComponentRestricted := by
  classical
  intro P D hD1 ν _ hν htags A hAm hAinv hApos hAerg
  set νA : Measure P.SysPoint := (ν A)⁻¹ • ν.restrict A with hνA
  have hνA0 : (ν A)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hApos.ne'
  have : IsProbabilityMeasure νA := by
    constructor
    rw [hνA, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      smul_eq_mul, ENNReal.inv_mul_cancel hApos.ne' (measure_ne_top _ _)]
  have htagsA : ∃ T : Set ℂ, T.Finite ∧ νA {p | p.2 ∉ T} = 0 := by
    obtain ⟨T, hT, hνT⟩ := htags
    refine ⟨T, hT, ?_⟩
    rw [hνA, Measure.smul_apply, smul_eq_mul]
    exact mul_eq_zero_of_right _ (le_antisymm ((Measure.restrict_le_self _).trans_eq hνT)
      bot_le)
  obtain ⟨p₀, hp₀⟩ := hSC P D hD1 νA hAerg htagsA
  refine ⟨p₀, fun p q hp hq hpq hp0 hq0 τ _ hτ K hK h1 h2 F hF hAC => ?_⟩
  have hiter : ∀ n, P.sysStep n = (P.sysStep 1)^[n] := fun n =>
    funext fun z => (P.sysStep_one_iterate n z).symm
  have hAn : ∀ n, P.sysStep n ⁻¹' A = A := fun n => by
    rw [hiter]; exact preimage_iterate_eq_of_preimage_eq hAinv n
  set AA : Set (P.SysPoint × P.SysPoint) := A ×ˢ A with hAA
  have hAAm : MeasurableSet AA := hAm.prod hAm
  -- the integrand lives on `A × A`
  have hint : (fun z : P.SysPoint × P.SysPoint => A.indicator F z.1 * conj (A.indicator F z.2))
      = AA.indicator (fun z => F z.1 * conj (F z.2)) := by
    funext z
    by_cases h1 : z.1 ∈ A <;> by_cases h2 : z.2 ∈ A <;>
      simp [Set.indicator, hAA, Set.mem_prod, h1, h2]
  rw [hint, integral_indicator hAAm]
  set c := τ AA with hc
  by_cases hc0 : c = 0
  · rw [Measure.restrict_eq_zero.mpr hc0, integral_zero_measure]
  have hcT : c ≠ ∞ := measure_ne_top _ _
  set τ'' := c⁻¹ • τ.restrict AA with hτdef
  have : IsProbabilityMeasure τ'' := by
    constructor
    rw [hτdef, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      smul_eq_mul, ENNReal.inv_mul_cancel hc0 hcT]
  have hrestr : τ.restrict AA = c • τ'' := by
    rw [hτdef, smul_smul, ENNReal.mul_inv_cancel hc0 hcT, one_smul]
  -- invariance of `τ''`
  have hpre : Prod.map (P.sysStep (D * p)) (P.sysStep (D * q)) ⁻¹' AA = AA := by
    rw [hAA, Set.preimage_prod_map_prod, hAn, hAn]
  have hτ'' : MeasurePreserving (Prod.map (P.sysStep (D * p)) (P.sysStep (D * q))) τ'' τ'' := by
    have := hτ.restrict_preimage hAAm
    rw [hpre] at this
    exact this.smul_measure c⁻¹
  -- marginals
  have hK'' : c⁻¹ * K * ν A ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hc0) hK) (measure_ne_top _ _)
  have hmarg : ∀ (π : P.SysPoint × P.SysPoint → P.SysPoint), Measurable π →
      (∀ z ∈ AA, π z ∈ A) → τ.map π ≤ K • ν → τ''.map π ≤ (c⁻¹ * K * ν A) • νA := by
    intro π hπ hπA hle
    refine Measure.le_iff.mpr fun B hB => ?_
    rw [Measure.map_apply hπ hB, hτdef, Measure.smul_apply, Measure.restrict_apply (hπ hB),
      Measure.smul_apply, hνA, Measure.smul_apply, Measure.restrict_apply hB, smul_eq_mul,
      smul_eq_mul, smul_eq_mul]
    have hsub : π ⁻¹' B ∩ AA ⊆ π ⁻¹' (B ∩ A) := fun z hz => ⟨hz.1, hπA z hz.2⟩
    have h3 : τ (π ⁻¹' B ∩ AA) ≤ K * ν (B ∩ A) := by
      calc τ (π ⁻¹' B ∩ AA) ≤ τ (π ⁻¹' (B ∩ A)) := measure_mono hsub
        _ = τ.map π (B ∩ A) := (Measure.map_apply hπ (hB.inter hAm)).symm
        _ ≤ (K • ν) (B ∩ A) := hle _
        _ = K * ν (B ∩ A) := by rw [Measure.smul_apply, smul_eq_mul]
    calc c⁻¹ * τ (π ⁻¹' B ∩ AA) ≤ c⁻¹ * (K * ν (B ∩ A)) := by gcongr
      _ = c⁻¹ * K * ν A * ((ν A)⁻¹ * ν (B ∩ A)) := by
          rw [show c⁻¹ * K * ν A * ((ν A)⁻¹ * ν (B ∩ A)) =
            c⁻¹ * K * (ν A * (ν A)⁻¹) * ν (B ∩ A) by ring,
            ENNReal.mul_inv_cancel hApos.ne' (measure_ne_top _ _), mul_one, mul_assoc]
  have hm1 := hmarg Prod.fst measurable_fst (fun z hz => hz.1) h1
  have hm2 := hmarg Prod.snd measurable_snd (fun z hz => hz.2) h2
  -- `F` on the component
  have hleA : νA ≤ (ν A)⁻¹ • ν := by
    intro s
    simp only [hνA, Measure.smul_apply, smul_eq_mul]
    gcongr
    exact Measure.restrict_le_self
  have hFA : MemLp F 2 νA := hF.of_measure_le_smul hνA0 hleA
  have hACA : HasACSpectrum (koopman hAerg.toMeasurePreserving) (hFA.toLp F) :=
    hasACSpectrum_of_le_smul hD hHg hAerg.toMeasurePreserving hν hνA0 hleA hFA hF hAC
  have hzero := hp₀ p q hp hq hpq hp0 hq0 τ'' hτ'' _ hK'' hm1 hm2 F F hFA hFA hACA
  rw [hrestr, integral_smul_measure, hzero, smul_zero]

end

end GelfondSarnak.Morphic
