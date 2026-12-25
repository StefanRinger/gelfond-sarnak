import GelfondSarnak.MorphicSystems.Statements
import GelfondSarnak.Morphic.CyclicTuples
import GelfondSarnak.MorphicInputs.HerglotzProof
import GelfondSarnak.MorphicInputs.SpectralDominationProof
import GelfondSarnak.MorphicInputs.CoveringAbsContProof

/-!
# `d:spectral-transport`, all clauses

Paper, sections/morphic-transport (Lemma "Change of measure and power"). Proof of the paper:
"For an analytic trigonometric polynomial `P`, `∫|P|² dσ_{F,ξ,T^a} = ‖P(U_{T^a})F‖²_{L²(ξ)}
≤ K ‖P(U_{T^a})F‖²_{L²(ν)} = K ∫|P(at)|² dσ_{F,ν,T}`. Fejér–Riesz and positivity give the
inequality. Images and dominated measures under `t ↦ at` keep the four types. Factor pullback
preserves autocorrelations exactly. For ergodic `ν`, the `T`-average of the push-forwards of `ξ`
is `T`-invariant and absolutely continuous, hence equals `ν`."

* `transportDomination_holds`: `σ_{F,ξ,T^a} ≤ K (a·)_* σ_{F,ν,T}`.
* `transportTypes_holds`, `pullbackTypes_holds`: the four spectral types.
* `ergodicDomination_holds`: `ν` ergodic, `ξ ≪ ν` ⇒ `ξ ≤ aν`.
* `truncationL2_holds`: `F 1_{r ≥ 1/m} → F` in `L²(ξ)`.
* `spectralTransportFull_holds`: all clauses (the spectral part of the last clause is
  `Morphic.spectralTransport_of`).
* `isSpectralMeasure_iff_twoSided`: for invertible `T` the forward spectral measures of
  `Morphic.Spectral` are exactly the measures with the two-sided Fourier coefficients
  `∫ e(nt) dσ = ∫ F∘Tⁿ · conj F dν`, `n ∈ ℤ`, used in the paper. So the statements, which do not
  assume invertibility, give the paper's statements for invertible `T` with the same measures.

`exists_null_preimage_superset` is copied (with a new conclusion) from the proof of
`MorphicInputs.coveringAbsCont_holds` (`MorphicInputs/CoveringAbsContProof.lean`).
-/

set_option autoImplicit false

namespace GelfondSarnak.MorphicSystems

noncomputable section

open Filter Topology MeasureTheory GelfondSarnak.Morphic
open scoped BigOperators InnerProductSpace ComplexConjugate ENNReal Pointwise

/-! ### The covering `t ↦ at` of the circle -/

theorem measurable_nsmul_circle (a : ℕ) : Measurable fun t : Circle1 => a • t :=
  (continuous_const_smul a).measurable

theorem measurePreserving_nsmul_circle {a : ℕ} (ha : 1 ≤ a) :
    MeasurePreserving (fun t : Circle1 => a • t) volume volume := by
  have h := Measure.measurePreserving_zsmul (volume : Measure Circle1)
    (n := (a : ℤ)) (by exact_mod_cast (show a ≠ 0 by omega))
  have e : (fun g : Circle1 => (a : ℤ) • g) = fun t : Circle1 => a • t := by
    funext g; simp [natCast_zsmul]
  rwa [e] at h

/-- For a Haar-null set `E` there is a measurable Haar-null `F` with `E ⊆ f⁻¹(F)`, `f(t) = at`.
Copied from the proof of `MorphicInputs.coveringAbsCont_holds`. -/
theorem exists_null_preimage_superset {a : ℕ} (ha : 1 ≤ a) {E : Set Circle1}
    (hE : MeasurableSet E) (hE0 : volume E = 0) :
    ∃ F : Set Circle1, MeasurableSet F ∧ volume F = 0 ∧
      E ⊆ (fun t : Circle1 => a • t) ⁻¹' F := by
  set f : Circle1 → Circle1 := fun t => a • t with hf
  have hfpres : MeasurePreserving f (volume : Measure Circle1) volume :=
    measurePreserving_nsmul_circle ha
  set Tor : Set Circle1 := {u | a • u = 0} with hTor
  have hTorf : Tor.Finite := AddCircle.finite_torsion (1 : ℝ) (by omega)
  set E' : Set Circle1 := ⋃ t ∈ Tor, t +ᵥ E with hE'
  have hE'm : MeasurableSet E' :=
    Set.Finite.measurableSet_biUnion hTorf fun t _ => hE.const_vadd t
  have hE'0 : volume E' = 0 := by
    rw [hE', measure_biUnion_null_iff hTorf.countable]
    intro t _
    rw [measure_vadd]
    exact hE0
  have hTor_sub : ∀ t ∈ Tor, ∀ t' ∈ Tor, t - t' ∈ Tor := by
    intro t ht t' ht'
    simp only [hTor, Set.mem_ofPred_eq] at ht ht' ⊢
    rw [nsmul_sub, ht, ht', sub_zero]
  set s : Circle1 → Circle1 :=
    fun y => (((AddCircle.equivIco (1 : ℝ) 0 y : ℝ) / a : ℝ) : Circle1) with hs
  have hsm : Measurable s := by
    have h1 : Measurable fun y : Circle1 => (AddCircle.equivIco (1 : ℝ) 0 y : ℝ) :=
      measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable
    have h2 : Measurable fun x : ℝ => ((x / a : ℝ) : Circle1) :=
      (AddCircle.continuous_mk' (1 : ℝ)).measurable.comp (measurable_id.div_const _)
    exact h2.comp h1
  have hfs : ∀ y, f (s y) = y := by
    intro y
    simp only [hf, hs]
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast
      (show a ≠ 0 by omega)), AddCircle.coe_equivIco]
  have hdiff : ∀ x, s (f x) - x ∈ Tor := by
    intro x
    simp only [hTor, Set.mem_ofPred_eq]
    rw [nsmul_sub]
    have := hfs (f x)
    simp only [hf] at this ⊢
    rw [this, sub_self]
  set F : Set Circle1 := s ⁻¹' E' with hF
  have hFm : MeasurableSet F := hsm hE'm
  have hEF : E ⊆ f ⁻¹' F := by
    intro x hx
    simp only [hF, Set.mem_preimage, hE', Set.mem_iUnion]
    refine ⟨s (f x) - x, hdiff x, ?_⟩
    refine ⟨x, hx, ?_⟩
    simp
  have hFE' : f ⁻¹' F ⊆ E' := by
    intro x hx
    simp only [hF, Set.mem_preimage, hE', Set.mem_iUnion] at hx ⊢
    obtain ⟨t, ht, y, hy, hty⟩ := hx
    refine ⟨t - (s (f x) - x), hTor_sub t ht _ (hdiff x), y, hy, ?_⟩
    simp only [vadd_eq_add] at hty ⊢
    rw [← hty]
    abel
  have hF0 : volume F = 0 := by
    rw [← hfpres.measure_preimage hFm.nullMeasurableSet]
    exact measure_mono_null hFE' hE'0
  exact ⟨F, hFm, hF0, hEF⟩

theorem countable_preimage_nsmul {a : ℕ} (ha : 1 ≤ a) (y : Circle1) :
    ((fun t : Circle1 => a • t) ⁻¹' {y}).Countable := by
  have hTorf : ({u : Circle1 | a • u = 0}).Finite := AddCircle.finite_torsion (1 : ℝ) (by omega)
  rcases Set.eq_empty_or_nonempty ((fun t : Circle1 => a • t) ⁻¹' {y}) with h | ⟨x₀, hx₀⟩
  · rw [h]; exact Set.countable_empty
  · refine ((hTorf.image fun u => x₀ + u).countable).mono fun x hx => ?_
    refine ⟨x - x₀, ?_, add_sub_cancel x₀ x⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx hx₀
    show a • (x - x₀) = 0
    rw [nsmul_sub, hx, hx₀, sub_self]

/-! ### Images under `t ↦ at` keep the four types -/

theorem map_nsmul_ac {a : ℕ} (ha : 1 ≤ a) {σ : Measure Circle1} (h : σ ≪ volume) :
    σ.map (fun t : Circle1 => a • t) ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun E hE hE0 => ?_
  rw [Measure.map_apply (measurable_nsmul_circle a) hE]
  exact h (by
    rw [(measurePreserving_nsmul_circle ha).measure_preimage hE.nullMeasurableSet]; exact hE0)

theorem map_nsmul_singular {a : ℕ} (ha : 1 ≤ a) {σ : Measure Circle1} (h : σ ⟂ₘ volume) :
    σ.map (fun t : Circle1 => a • t) ⟂ₘ volume := by
  obtain ⟨s, hs, hσs, hvs⟩ := h
  obtain ⟨F, hF, hF0, hsub⟩ := exists_null_preimage_superset ha hs.compl hvs
  refine ⟨Fᶜ, hF.compl, ?_, by rw [compl_compl]; exact hF0⟩
  rw [Measure.map_apply (measurable_nsmul_circle a) hF.compl, Set.preimage_compl]
  refine measure_mono_null (fun x hx => ?_) hσs
  by_contra hxs
  exact hx (hsub hxs)

theorem map_nsmul_purePoint {a : ℕ} {σ : Measure Circle1} (h : IsPurePointMeasure σ) :
    IsPurePointMeasure (σ.map fun t : Circle1 => a • t) := by
  obtain ⟨A, hA, hσA⟩ := h
  refine ⟨(fun t : Circle1 => a • t) '' A, hA.image _, ?_⟩
  rw [Measure.map_apply (measurable_nsmul_circle a) (hA.image _).measurableSet.compl]
  refine measure_mono_null (fun x hx => ?_) hσA
  intro hxA
  exact hx ⟨x, hxA, rfl⟩

theorem map_nsmul_continuous {a : ℕ} (ha : 1 ≤ a) {σ : Measure Circle1}
    (h : IsContinuousMeasure σ) : IsContinuousMeasure (σ.map fun t : Circle1 => a • t) := by
  intro y
  rw [Measure.map_apply (measurable_nsmul_circle a) (measurableSet_singleton y)]
  have hc := countable_preimage_nsmul ha y
  have h0 : σ (⋃ x ∈ (fun t : Circle1 => a • t) ⁻¹' {y}, {x}) = 0 :=
    (measure_biUnion_null_iff hc).mpr fun x _ => h x
  rwa [Set.biUnion_of_singleton] at h0

/-! ### Dominated measures keep the four types -/

theorem purePoint_of_le_smul {σ₁ σ₂ : Measure Circle1} {K : ℝ≥0∞} (hle : σ₁ ≤ K • σ₂)
    (h : IsPurePointMeasure σ₂) : IsPurePointMeasure σ₁ := by
  obtain ⟨A, hA, hσA⟩ := h
  refine ⟨A, hA, le_antisymm ?_ zero_le⟩
  have := Measure.le_iff'.mp hle Aᶜ
  rw [Measure.smul_apply, smul_eq_mul, hσA, mul_zero] at this
  exact this

theorem continuous_of_le_smul {σ₁ σ₂ : Measure Circle1} {K : ℝ≥0∞} (hle : σ₁ ≤ K • σ₂)
    (h : IsContinuousMeasure σ₂) : IsContinuousMeasure σ₁ := by
  intro t
  refine le_antisymm ?_ zero_le
  have := Measure.le_iff'.mp hle {t}
  rw [Measure.smul_apply, smul_eq_mul, h t, mul_zero] at this
  exact this

/-! ### The inequality -/

theorem koopman_iterate_pow {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} {T : Z → Z}
    (hT : MeasurePreserving T ν ν) (a : ℕ) {F : Z → ℂ} (hF : MemLp F 2 ν) (n : ℕ) :
    (⇑(koopman (hT.iterate a)))^[n] (hF.toLp F) = (⇑(koopman hT))^[a * n] (hF.toLp F) := by
  refine Lp.ext ?_
  refine (koopman_iterate_ae (hT.iterate a) hF n).trans
    ((koopman_iterate_ae hT hF (a * n)).trans (Eventually.of_forall fun z => ?_)).symm
  simp only [Function.comp_apply]
  rw [← Function.iterate_mul, mul_comm]

/-- Paper: d:spectral-transport, main inequality `σ_{F,ξ,T^a} ≤ K (a·)_* σ_{F,ν,T}`. -/
theorem transportDomination_holds : TransportDominationStatement := by
  intro Z _ T a ha ν ξ _ _ hT hTa K hK hle F hFν hFξ σν σξ hσν hσξ
  have hTaν : MeasurePreserving (T^[a]) ν ν := hT.iterate a
  have hmap := isSpectralMeasure_map_nsmul hσν a (koopman_iterate_pow hT a hFν)
  have := hmap.1
  have := hσξ.1
  have hpoly : ∀ (Kn : ℕ) (c : ℕ → ℂ),
      ∫ t, ‖∑ k ∈ Finset.range Kn, c k * fourier (k : ℤ) t‖ ^ 2 ∂σξ ≤
        K.toReal * ∫ t, ‖∑ k ∈ Finset.range Kn, c k * fourier (k : ℤ) t‖ ^ 2
          ∂(σν.map fun t => a • t) := by
    intro Kn c
    rw [← norm_sq_poly_eq_integral hσξ, ← norm_sq_poly_eq_integral hmap,
      norm_koopman_poly hTa hFξ, norm_koopman_poly hTaν hFν]
    set Q : Z → ℂ := fun z => ∑ k ∈ Finset.range Kn, c k * F ((T^[a])^[k] z) with hQ
    have hb := eLpNorm_le_of_measure_le_smul (f := Q) (p := 2) hle
    have hfin : eLpNorm Q 2 ν ≠ ∞ := by
      rw [← eLpNorm_congr_ae (koopman_poly_ae hTaν hFν Kn c)]
      exact (Lp.memLp _).eLpNorm_ne_top
    have hpow : (K ^ (1 / (2 : ℝ≥0∞)).toReal).toReal = Real.sqrt K.toReal := by
      rw [show (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) by norm_num, ← ENNReal.toReal_rpow,
        Real.sqrt_eq_rpow]
    have h1 : (eLpNorm Q 2 ξ).toReal ≤ Real.sqrt K.toReal * (eLpNorm Q 2 ν).toReal := by
      rw [← hpow, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hK) hfin) hb
    have h0 : 0 ≤ (eLpNorm Q 2 ξ).toReal := ENNReal.toReal_nonneg
    calc (eLpNorm Q 2 ξ).toReal ^ 2
        ≤ (Real.sqrt K.toReal * (eLpNorm Q 2 ν).toReal) ^ 2 := by gcongr
      _ = K.toReal * (eLpNorm Q 2 ν).toReal ^ 2 := by
          rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  have hdom := MorphicInputs.spectralDomination_holds σξ (σν.map fun t => a • t) K.toReal
    ENNReal.toReal_nonneg hpoly
  rwa [ENNReal.ofReal_toReal hK] at hdom

/-- Paper: d:spectral-transport, the four spectral types under the restriction
`(Z, ν, T) ⇝ (Z, ξ, T^a)`. -/
theorem transportTypes_holds : TransportTypesStatement := by
  intro Z _ T a ha ν ξ _ _ hT hTa K hK hle F hFν hFξ
  obtain ⟨σξ, hσξ⟩ := MorphicInputs.herglotzIsometry_holds _ (koopman hTa) (hFξ.toLp F)
  have hdom : ∀ σν, IsSpectralMeasure (koopman hT) (hFν.toLp F) σν →
      σξ ≤ K • σν.map (fun t => a • t) := fun σν hσν =>
    transportDomination_holds Z T a ha ν ξ hT hTa K hK hle F hFν hFξ σν σξ hσν hσξ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨σν, hσν, hac⟩
    exact ⟨σξ, hσξ,
      (Measure.absolutelyContinuous_of_le_smul (hdom σν hσν)).trans (map_nsmul_ac ha hac)⟩
  · rintro ⟨σν, hσν, hs⟩
    exact ⟨σξ, hσξ, (map_nsmul_singular ha hs).mono_ac
      (Measure.absolutelyContinuous_of_le_smul (hdom σν hσν)) Measure.AbsolutelyContinuous.rfl⟩
  · rintro ⟨σν, hσν, hpp⟩
    exact ⟨σξ, hσξ, purePoint_of_le_smul (hdom σν hσν) (map_nsmul_purePoint hpp)⟩
  · rintro ⟨σν, hσν, hs, hc⟩
    exact ⟨σξ, hσξ, (map_nsmul_singular ha hs).mono_ac
      (Measure.absolutelyContinuous_of_le_smul (hdom σν hσν)) Measure.AbsolutelyContinuous.rfl,
      continuous_of_le_smul (hdom σν hσν) (map_nsmul_continuous ha hc)⟩

/-! ### Factor pullback -/

section Intertwine

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H']
  [InnerProductSpace ℂ H']

theorem isSpectralMeasure_iff_of_intertwine {U : H →ₗᵢ[ℂ] H} {U' : H' →ₗᵢ[ℂ] H'}
    (W : H →ₗᵢ[ℂ] H') (hW : ∀ v, W (U v) = U' (W v)) (v : H) (σ : Measure Circle1) :
    IsSpectralMeasure U' (W v) σ ↔ IsSpectralMeasure U v σ := by
  have e : ∀ n : ℕ, ⟪W v, (⇑U')^[n] (W v)⟫_ℂ = ⟪v, (⇑U)^[n] v⟫_ℂ := fun n => by
    rw [← iterate_intertwine W hW n v, LinearIsometry.inner_map_map]
  simp only [IsSpectralMeasure, e]

theorem spectralTypesPreserved_of_iff {U : H →ₗᵢ[ℂ] H} {v : H} {U' : H' →ₗᵢ[ℂ] H'} {v' : H'}
    (h : ∀ σ, IsSpectralMeasure U v σ ↔ IsSpectralMeasure U' v' σ) :
    SpectralTypesPreserved U v U' v' := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro ⟨σ, hσ, hP⟩ <;> exact ⟨σ, (h σ).mp hσ, hP⟩

end Intertwine

/-- Paper: d:spectral-transport, the four spectral types under factor pullback, both
directions. -/
theorem pullbackTypes_holds : PullbackTypesStatement := by
  intro Y Z _ _ S T π η ν _ _ hS hT hπ hcomm F hF hFπ
  let W : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 η := Lp.compMeasurePreservingₗᵢ ℂ π hπ
  have hW : ∀ v : Lp ℂ 2 ν, W (koopman hT v) = koopman hS (W v) := by
    intro v
    refine Lp.ext ?_
    have h1 := Lp.coeFn_compMeasurePreserving (koopman hT v) hπ
    have h2 := (Lp.coeFn_compMeasurePreserving v hT).comp_tendsto
      hπ.quasiMeasurePreserving.tendsto_ae
    have h3 := Lp.coeFn_compMeasurePreserving (W v) hS
    have h4 := (Lp.coeFn_compMeasurePreserving v hπ).comp_tendsto
      hS.quasiMeasurePreserving.tendsto_ae
    have h5 : (⇑v ∘ T) ∘ π =ᵐ[η] (⇑v ∘ π) ∘ S :=
      Eventually.of_forall fun y => by simp only [Function.comp_apply, hcomm]
    exact h1.trans (h2.trans (h5.trans (h4.symm.trans h3.symm)))
  have hWF : W (hF.toLp F) = hFπ.toLp (F ∘ π) := rfl
  have hiff : ∀ σ, IsSpectralMeasure (koopman hT) (hF.toLp F) σ ↔
      IsSpectralMeasure (koopman hS) (hFπ.toLp (F ∘ π)) σ := fun σ => by
    rw [← hWF]
    exact (isSpectralMeasure_iff_of_intertwine W hW _ σ).symm
  exact ⟨spectralTypesPreserved_of_iff hiff, spectralTypesPreserved_of_iff fun σ => (hiff σ).symm⟩

/-! ### The ergodic case -/

/-- Paper: d:spectral-transport, "If `ν` is ergodic and `ξ ≪ ν`, then automatically `ξ ≤ aν`."
(The averaging argument follows `Morphic.le_smul_of_map_iterate_eq`, with ergodicity and
`ξ ≪ ν` in place of unique ergodicity.) -/
theorem ergodicDomination_holds : ErgodicDominationStatement := by
  intro Z _ T a ha ν ξ _ _ herg hTa hξν
  have hT : MeasurePreserving T ν ν := herg.toMeasurePreserving
  have hTm : Measurable T := hT.measurable
  set η : Measure Z := ∑ j ∈ Finset.range a, ξ.map (T^[j]) with hη
  have hηT : η.map T = η := by
    rw [hη, map_finset_sum' _ _ hTm]
    have e : ∀ t, (ξ.map (T^[t])).map T = ξ.map (T^[t + 1]) := fun t => by
      rw [Measure.map_map hTm (hTm.iterate t), Function.iterate_succ']
    simp_rw [e]
    obtain ⟨b', rfl⟩ : ∃ b', a = b' + 1 := ⟨a - 1, by omega⟩
    rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun t => ξ.map (T^[t])), hTa.map_eq]
    simp
  have hηu : η Set.univ = a := by
    rw [hη, Measure.coe_finsetSum, Finset.sum_apply]
    simp_rw [Measure.map_apply (hTm.iterate _) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]
    simp
  have hηac : η ≪ ν := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_
    rw [hη, Measure.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Measure.map_apply (hTm.iterate j) hs]
    exact hξν (by rw [(hT.iterate j).measure_preimage hs.nullMeasurableSet]; exact hs0)
  have hc0 : (a : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have hcT : (a : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top a
  have hprob : IsProbabilityMeasure ((a : ℝ≥0∞)⁻¹ • η) :=
    ⟨by rw [Measure.smul_apply, hηu, smul_eq_mul, ENNReal.inv_mul_cancel hc0 hcT]⟩
  have hinv : MeasurePreserving T ((a : ℝ≥0∞)⁻¹ • η) ((a : ℝ≥0∞)⁻¹ • η) :=
    ⟨hTm, by rw [Measure.map_smul _ hTm.aemeasurable, hηT]⟩
  have heq := herg.eq_of_absolutelyContinuous hinv (hηac.smul_left _)
  have hην : η = (a : ℝ≥0∞) • ν := by
    rw [← heq, smul_smul, ENNReal.mul_inv_cancel hc0 hcT, one_smul]
  rw [← hην]
  refine Measure.le_iff'.mpr fun s => ?_
  rw [hη, Measure.coe_finsetSum, Finset.sum_apply]
  calc ξ s = (ξ.map (T^[0])) s := by simp
    _ ≤ _ := Finset.single_le_sum (f := fun t => (ξ.map (T^[t])) s) (fun _ _ => zero_le)
        (Finset.mem_range.mpr (by omega))

/-! ### Convergence of the truncations -/

/-- Paper: d:spectral-transport, last sentence: `F 1_{r ≥ 1/m} → F` in `L²(ξ)`. -/
theorem truncationL2_holds : TruncationL2Statement := by
  intro Z _ ν ξ _ _ hξν F hF
  set r := ξ.rnDeriv ν with hr
  have hrm : Measurable r := Measure.measurable_rnDeriv ξ ν
  set B : ℕ → Set Z := fun m => {z | r z < (m : ℝ≥0∞)⁻¹} with hB
  have hBm : ∀ m, MeasurableSet (B m) := fun m => measurableSet_lt hrm measurable_const
  have hanti : Antitone B := by
    intro m n hmn z hz
    simp only [hB, Set.mem_ofPred_eq] at hz ⊢
    exact lt_of_lt_of_le hz (ENNReal.inv_le_inv.mpr (by exact_mod_cast hmn))
  set μF : Measure Z := ξ.withDensity fun z => ‖F z‖ₑ ^ (2 : ℝ) with hμF
  have hfin : μF Set.univ ≠ ∞ := by
    rw [hμF, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      hF.eLpNorm_lt_top
    simpa using this.ne
  have hinter : μF (⋂ m, B m) = 0 := by
    have hsub : (⋂ m, B m) ⊆ {z | ¬ 0 < r z} := by
      intro z hz
      simp only [Set.mem_iInter, hB, Set.mem_ofPred_eq] at hz ⊢
      intro hpos
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hpos.ne'
      exact lt_asymm hn (hz n)
    have hξ0 : ξ {z | ¬ 0 < r z} = 0 := ae_iff.mp (Measure.rnDeriv_pos hξν)
    exact withDensity_absolutelyContinuous _ _ (measure_mono_null hsub hξ0)
  have hlim := tendsto_measure_iInter_atTop (μ := μF) (fun m => (hBm m).nullMeasurableSet)
    hanti ⟨0, measure_ne_top_of_subset (Set.subset_univ _) hfin⟩
  rw [hinter] at hlim
  have heq : ∀ m : ℕ, eLpNorm ({z | (m : ℝ≥0∞)⁻¹ ≤ r z}.indicator F - F) 2 ξ =
      (μF (B m)) ^ (1 / (2 : ℝ)) := by
    intro m
    have hcompl : {z | (m : ℝ≥0∞)⁻¹ ≤ r z}ᶜ = B m := by
      ext z
      simp [hB, not_le]
    have e1 : {z | (m : ℝ≥0∞)⁻¹ ≤ r z}.indicator F - F = -((B m).indicator F) := by
      rw [← hcompl, Set.indicator_compl, neg_sub]
    rw [e1, eLpNorm_neg, eLpNorm_indicator_eq_eLpNorm_restrict (hBm m),
      eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hF.aestronglyMeasurable.restrict, hμF,
      withDensity_apply _ (hBm m)]
    norm_num
  simp_rw [heq]
  have hc : Tendsto (fun x : ℝ≥0∞ => x ^ (1 / (2 : ℝ))) (𝓝 0) (𝓝 0) := by
    have := (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto 0
    rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at this
  exact hc.comp hlim

/-! ### All clauses -/

/-- Paper: d:spectral-transport (Lemma "Change of measure and power"), all clauses,
unconditional. -/
theorem spectralTransportFull_holds : SpectralTransportFullStatement :=
  ⟨transportDomination_holds, transportTypes_holds, pullbackTypes_holds, ergodicDomination_holds,
    spectralTransport_of MorphicInputs.herglotzIsometry_holds
      MorphicInputs.spectralDomination_holds MorphicInputs.coveringAbsCont_holds,
    truncationL2_holds⟩

/-! ### Agreement with the paper's convention for invertible `T` -/

theorem inner_koopman_iterate {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} {T : Z → Z}
    (hT : MeasurePreserving T ν ν) {F : Z → ℂ} (hF : MemLp F 2 ν) (n : ℕ) :
    ⟪hF.toLp F, (⇑(koopman hT))^[n] (hF.toLp F)⟫_ℂ = ∫ z, F (T^[n] z) * conj (F z) ∂ν := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp hF, koopman_iterate_ae hT hF n] with z h1 h2
  rw [RCLike.inner_apply, h1, h2]
  rfl

theorem measurableEmbedding_iterate {Z : Type*} [MeasurableSpace Z] (e : Z ≃ᵐ Z) (n : ℕ) :
    MeasurableEmbedding (⇑e)^[n] := by
  induction n with
  | zero => exact MeasurableEmbedding.id
  | succ n ih =>
    rw [Function.iterate_succ]
    exact ih.comp e.measurableEmbedding

/-- Paper, convention before d:spectral-transport: for invertible `T`, `σ_{F,ν,T}` is the
finite measure with `∫ e(nt) dσ = ∫ F∘Tⁿ · conj F dν` for all `n ∈ ℤ` (`T^{-n} = (T^{-1})ⁿ`).
For a measure-preserving measurable equivalence these are exactly the spectral measures of
`Morphic.IsSpectralMeasure` (forward correlations of the Koopman isometry). Hence
`TransportDominationStatement`, `TransportTypesStatement`, `PullbackTypesStatement`, stated without
invertibility, contain the paper's statements for invertible `T` with the same measures. -/
theorem isSpectralMeasure_iff_twoSided {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    (e : Z ≃ᵐ Z) (he : MeasurePreserving e ν ν) {F : Z → ℂ} (hF : MemLp F 2 ν)
    (σ : Measure Circle1) [IsFiniteMeasure σ] :
    IsSpectralMeasure (koopman he) (hF.toLp F) σ ↔
      (∀ n : ℕ, ∫ t, fourier (n : ℤ) t ∂σ = ∫ z, F ((⇑e)^[n] z) * conj (F z) ∂ν) ∧
      (∀ n : ℕ, ∫ t, fourier (-(n : ℤ)) t ∂σ = ∫ z, F ((⇑e.symm)^[n] z) * conj (F z) ∂ν) := by
  have hneg : ∀ n : ℕ, ∫ z, F ((⇑e.symm)^[n] z) * conj (F z) ∂ν =
      conj (∫ z, F ((⇑e)^[n] z) * conj (F z) ∂ν) := by
    intro n
    have hcv := (he.iterate n).integral_comp (measurableEmbedding_iterate e n)
      (fun w => F ((⇑e.symm)^[n] w) * conj (F w))
    rw [← hcv, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have hl : (⇑e.symm)^[n] ((⇑e)^[n] z) = z :=
      Function.LeftInverse.iterate (fun x => e.symm_apply_apply x) n z
    simp only [hl, map_mul, Complex.conj_conj]
    ring
  constructor
  · intro h
    refine ⟨fun n => by rw [h.2 n, inner_koopman_iterate], fun n => ?_⟩
    simp_rw [fourier_neg]
    rw [integral_conj, h.2 n, inner_koopman_iterate, hneg]
  · intro h
    exact ⟨inferInstance, fun n => by rw [h.1 n, inner_koopman_iterate]⟩

end

end GelfondSarnak.MorphicSystems
