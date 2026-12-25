import GelfondSarnak.Morphic.PairGlue

/-!
# Transport of pair statements along an embedded output system

Paper, end of `d:returns`: "The marginals of the original joining are carried by the
recoded primitive system because they are absolutely continuous with respect to `ν`."
If `μ = e_* ν` for a continuous injective shift-commuting map `e : X' → X` of orbit
closures, every dominated joining on `X × X` is the image of a dominated joining on
`X' × X'`, and absolutely continuous observables pull back to absolutely continuous
observables. Hence vanishing of absolutely continuous pairings transfers from `(X', ν)` to
`(X, μ)` (`acPairsVanish_of_embedding`).
-/

set_option autoImplicit false

open MeasureTheory Filter ComplexConjugate
open scoped ENNReal

namespace GelfondSarnak.Morphic

noncomputable section

theorem acPairsVanish_of_embedding {P P' : MorphicPresentation} {μ : Measure P.OrbitClosure}
    [IsProbabilityMeasure μ] (hμ : MeasurePreserving P.orbitShift μ μ)
    {ν : Measure P'.OrbitClosure} [IsProbabilityMeasure ν]
    (hν : MeasurePreserving P'.orbitShift ν ν) {e : P'.OrbitClosure → P.OrbitClosure}
    (he : Continuous e) (hinj : Function.Injective e)
    (heq : ∀ x, e (P'.orbitShift x) = P.orbitShift (e x)) (hνμ : ν.map e = μ) {a b : ℕ}
    (h : ACPairsVanish P' ν hν a b) : ACPairsVanish P μ hμ a b := by
  intro τ _ hτ K hK h1 h2 F G hF hG hFac
  have hce : Topology.IsClosedEmbedding e := he.isClosedEmbedding hinj
  have hme : MeasurableEmbedding e := hce.measurableEmbedding
  set E : P'.OrbitClosure × P'.OrbitClosure → P.OrbitClosure × P.OrbitClosure :=
    Prod.map e e with hEdef
  have hE : MeasurableEmbedding E := hme.prodMap hme
  have hmp : MeasurePreserving e ν μ := ⟨hme.measurable, hνμ⟩
  -- `τ` is carried by the range of `E`
  have hrange_meas : MeasurableSet (Set.range e) := hce.isClosed_range.measurableSet
  have hμc : μ (Set.range e)ᶜ = 0 := by
    rw [← hνμ, Measure.map_apply hme.measurable hrange_meas.compl]
    simp
  have hτrange : ∀ᵐ z ∂τ, z ∈ Set.range E := by
    have hf : ∀ᵐ z ∂τ, z.1 ∈ Set.range e :=
      ae_fst_of_le h1 (measure_eq_zero_iff_ae_notMem.mp hμc |>.mono fun x hx => not_not.mp hx)
    have hs : ∀ᵐ z ∂τ, z.2 ∈ Set.range e :=
      ae_snd_of_le h2 (measure_eq_zero_iff_ae_notMem.mp hμc |>.mono fun x hx => not_not.mp hx)
    filter_upwards [hf, hs] with z hz1 hz2
    obtain ⟨x, hx⟩ := hz1
    obtain ⟨y, hy⟩ := hz2
    exact ⟨(x, y), Prod.ext hx hy⟩
  set τ' := τ.comap E with hτ'def
  have hτ'E : τ'.map E = τ := by
    rw [hτ'def, hE.map_comap, Measure.restrict_eq_self_of_ae_mem hτrange]
  haveI : IsProbabilityMeasure τ' := by
    refine ⟨?_⟩
    have := congrArg (fun ρ : Measure (P.OrbitClosure × P.OrbitClosure) => ρ Set.univ) hτ'E
    simp only [Measure.map_apply hE.measurable MeasurableSet.univ, Set.preimage_univ,
      measure_univ] at this
    exact this
  -- invariance
  set S := Prod.map (P.orbitShift^[a]) (P.orbitShift^[b]) with hSdef
  set S' := Prod.map (P'.orbitShift^[a]) (P'.orbitShift^[b]) with hS'def
  have hS'm : Measurable S' :=
    (P'.measurable_iterate_shift a).prodMap (P'.measurable_iterate_shift b)
  have hSm : Measurable S :=
    (P.measurable_iterate_shift a).prodMap (P.measurable_iterate_shift b)
  have hsemi : ∀ n x, e (P'.orbitShift^[n] x) = P.orbitShift^[n] (e x) := by
    intro n x
    exact (Function.Semiconj.iterate_right heq n) x
  have hES : E ∘ S' = S ∘ E := by
    funext z
    exact Prod.ext (hsemi a z.1) (hsemi b z.2)
  have hτ'inv : MeasurePreserving S' τ' τ' := by
    refine ⟨hS'm, ?_⟩
    have hmapE : (τ'.map S').map E = τ'.map E := by
      rw [Measure.map_map hE.measurable hS'm, hES, ← Measure.map_map hSm hE.measurable, hτ'E,
        hτ.map_eq]
    calc τ'.map S' = ((τ'.map S').map E).comap E := (hE.comap_map _).symm
      _ = (τ'.map E).comap E := by rw [hmapE]
      _ = τ' := hE.comap_map _
  -- marginals
  have hmarg : ∀ (π : P'.OrbitClosure × P'.OrbitClosure → P'.OrbitClosure)
      (π₀ : P.OrbitClosure × P.OrbitClosure → P.OrbitClosure), Measurable π → Measurable π₀ →
      e ∘ π = π₀ ∘ E → τ.map π₀ ≤ K • μ → τ'.map π ≤ K • ν := by
    intro π π₀ hπ hπ₀ hcomm hle
    have h3 : (τ'.map π).map e ≤ (K • ν).map e := by
      rw [Measure.map_map hme.measurable hπ, hcomm, ← Measure.map_map hπ₀ hE.measurable, hτ'E,
        Measure.map_smul K hme.measurable.aemeasurable, hνμ]
      exact hle
    intro s
    rw [← hme.comap_map (τ'.map π), ← hme.comap_map (K • ν), hme.comap_apply, hme.comap_apply]
    exact h3 _
  have hm1 : τ'.map Prod.fst ≤ K • ν :=
    hmarg Prod.fst Prod.fst measurable_fst measurable_fst rfl h1
  have hm2 : τ'.map Prod.snd ≤ K • ν :=
    hmarg Prod.snd Prod.snd measurable_snd measurable_snd rfl h2
  -- observables
  have hFX : MemLp (F ∘ e) 2 ν := hF.comp_measurePreserving hmp
  have hGX : MemLp (G ∘ e) 2 ν := hG.comp_measurePreserving hmp
  set W : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 ν := Lp.compMeasurePreservingₗᵢ ℂ e hmp with hWdef
  have hW : ∀ v, W (koopman hμ v) = koopman hν (W v) := by
    intro v
    refine Lp.ext ?_
    have a1 := Lp.coeFn_compMeasurePreserving (koopman hμ v) hmp
    have a2 := (Lp.coeFn_compMeasurePreserving v hμ).comp_tendsto
      hmp.quasiMeasurePreserving.tendsto_ae
    have a3 := Lp.coeFn_compMeasurePreserving (W v) hν
    have a4 := (Lp.coeFn_compMeasurePreserving v hmp).comp_tendsto
      hν.quasiMeasurePreserving.tendsto_ae
    refine (a1.trans a2).trans (EventuallyEq.trans ?_ (a3.trans a4).symm)
    exact Eventually.of_forall fun x => by simp only [Function.comp_apply, heq]
  have hWF : W (hF.toLp F) = hFX.toLp (F ∘ e) := by
    refine Lp.ext ((Lp.coeFn_compMeasurePreserving _ hmp).trans ?_)
    refine ((MemLp.coeFn_toLp hF).comp_tendsto hmp.quasiMeasurePreserving.tendsto_ae).trans ?_
    exact (MemLp.coeFn_toLp hFX).symm
  have hACX : HasACSpectrum (koopman hν) (hFX.toLp (F ∘ e)) := by
    rw [← hWF]
    exact hFac.of_intertwine W hW
  have hzero := h τ' hτ'inv K hK hm1 hm2 (F ∘ e) (G ∘ e) hFX hGX hACX
  rw [← hτ'E, hE.integral_map]
  exact hzero

end

end GelfondSarnak.Morphic
