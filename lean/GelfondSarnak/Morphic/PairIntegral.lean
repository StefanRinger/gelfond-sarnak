import GelfondSarnak.Morphic.PairGlue
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# From averaged pair bounds to joinings (`d:integral-pair` → `d:same-component`)

Paper, end of `d:returns`: "The resulting pair estimates, extended by marginal domination
in `L²`, kill `F_ac`." From the bound
`limsup_N sup_{x,y} |N⁻¹ ∑_{n<N} F(T^{an}x) conj G(T^{bn}y)| ≤ c ‖F_s‖₂ ‖G‖₂` for continuous
`F, G`, every `T^a × T^b`-invariant probability `τ` satisfies
`|∫ F(x) conj G(y) dτ| ≤ c ‖F_s‖₂ ‖G‖₂` (invariance, `pair_bound_continuous`); with dominated
marginals both sides are continuous on `L²(ν) × L²(ν)` and continuous functions are dense,
so the bound holds for all `F, G ∈ L²(ν)` and kills absolutely continuous `F`
(`acPairsVanish_of_avg_bound`).
-/

set_option autoImplicit false

open MeasureTheory Filter ComplexConjugate
open scoped ENNReal InnerProductSpace

namespace GelfondSarnak.Morphic

noncomputable section

theorem integrable_of_continuous_compact {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] (τ : Measure Y) [IsFiniteMeasure τ]
    {f : Y → ℂ} (hf : Continuous f) : Integrable f τ :=
  (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩).integrable τ

/-- An invariant joining turns a uniform bound on orbit averages into a bound on the
pairing. -/
theorem pair_bound_continuous {P : MorphicPresentation} {a b : ℕ}
    (τ : Measure (P.OrbitClosure × P.OrbitClosure)) [IsProbabilityMeasure τ]
    (hτ : MeasurePreserving (Prod.map (P.orbitShift^[a]) (P.orbitShift^[b])) τ τ)
    (F G : C(P.OrbitClosure, ℂ)) (B : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ x y : P.OrbitClosure,
      ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
          F (P.orbitShift^[a * n] x) * conj (G (P.orbitShift^[b * n] y))‖ ≤ B + ε) :
    ‖∫ z, F z.1 * conj (G z.2) ∂τ‖ ≤ B := by
  set f : P.OrbitClosure × P.OrbitClosure → ℂ := fun z => F z.1 * conj (G z.2) with hfdef
  have hfc : Continuous f :=
    (F.continuous.comp continuous_fst).mul
      (Complex.continuous_conj.comp (G.continuous.comp continuous_snd))
  set S := Prod.map (P.orbitShift^[a]) (P.orbitShift^[b]) with hSdef
  have hScont : Continuous S :=
    (P.continuous_orbitShift.iterate a).prodMap (P.continuous_orbitShift.iterate b)
  have hinv : ∀ n, ∫ z, f (S^[n] z) ∂τ = ∫ z, f z ∂τ := by
    intro n
    have hmp := hτ.iterate n
    rw [← integral_map hmp.measurable.aemeasurable
      (hfc.aestronglyMeasurable), hmp.map_eq]
  have hiter : ∀ n z, S^[n] z = (P.orbitShift^[a * n] z.1, P.orbitShift^[b * n] z.2) := by
    intro n z
    rw [hSdef, Prod.map_iterate, Function.iterate_mul, Function.iterate_mul]
    rfl
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N, hN⟩ := ((h ε hε).and (eventually_ge_atTop 1)).exists
  obtain ⟨hNb, hN1⟩ := hN
  have hNpos : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have havg : ∫ z, f z ∂τ =
      ∫ z, (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, f (S^[n] z) ∂τ := by
    have hint : ∀ n, Integrable (fun z => f (S^[n] z)) τ := fun n =>
      integrable_of_continuous_compact τ (hfc.comp (hScont.iterate n))
    rw [integral_const_mul, integral_finset_sum _ (fun n _ => hint n)]
    simp only [hinv, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  rw [havg]
  have hpt : ∀ z, ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, f (S^[n] z)‖ ≤ B + ε := by
    intro z
    simp only [hiter, hfdef]
    exact hNb z.1 z.2
  calc ‖∫ z, (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, f (S^[n] z) ∂τ‖
      ≤ (B + ε) * τ.real Set.univ :=
        norm_integral_le_of_norm_le_const (Eventually.of_forall hpt)
    _ = B + ε := by simp

/-- Paper, end of d:returns: an averaged pair bound in terms of `‖F_s‖₂` kills absolutely
continuous observables in every dominated invariant joining. -/
theorem acPairsVanish_of_avg_bound {P : MorphicPresentation} {ν : Measure P.OrbitClosure}
    [IsProbabilityMeasure ν] (hν : MeasurePreserving P.orbitShift ν ν) {a b : ℕ} {c : ℝ}
    (h : ∀ (F G : C(P.OrbitClosure, ℂ)) (ε : ℝ), 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ x y : P.OrbitClosure,
        ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
            F (P.orbitShift^[a * n] x) * conj (G (P.orbitShift^[b * n] y))‖ ≤
          c * acDist (koopman hν) (ContinuousMap.toLp 2 ν ℂ F) *
            ‖ContinuousMap.toLp 2 ν ℂ G‖ + ε) :
    ACPairsVanish P ν hν a b := by
  intro τ _ hτ K hK h1 h2 F G hF hG hFac
  -- the two pullbacks `L²(ν) → L²(τ)`
  have hfst : MeasurePreserving Prod.fst τ (τ.map Prod.fst) := measurable_fst.measurePreserving τ
  have hsnd : MeasurePreserving Prod.snd τ (τ.map Prod.snd) := measurable_snd.measurePreserving τ
  set Ψ₁ : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 τ :=
    (Lp.compMeasurePreservingₗᵢ ℂ Prod.fst hfst).toContinuousLinearMap.comp (lpRestrict hK h1)
  set Ψ₂ : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 τ :=
    (Lp.compMeasurePreservingₗᵢ ℂ Prod.snd hsnd).toContinuousLinearMap.comp (lpRestrict hK h2)
  have hΨ₁ : ∀ f : Lp ℂ 2 ν, (Ψ₁ f : _ → ℂ) =ᵐ[τ] fun z => (f : _ → ℂ) z.1 := by
    intro f
    have e1 := Lp.coeFn_compMeasurePreserving (lpRestrict hK h1 f) hfst
    have e2 := (lpRestrict_ae hK h1 f).comp_tendsto hfst.quasiMeasurePreserving.tendsto_ae
    exact e1.trans e2
  have hΨ₂ : ∀ f : Lp ℂ 2 ν, (Ψ₂ f : _ → ℂ) =ᵐ[τ] fun z => (f : _ → ℂ) z.2 := by
    intro f
    have e1 := Lp.coeFn_compMeasurePreserving (lpRestrict hK h2 f) hsnd
    have e2 := (lpRestrict_ae hK h2 f).comp_tendsto hsnd.quasiMeasurePreserving.tendsto_ae
    exact e1.trans e2
  set Φ : Lp ℂ 2 ν × Lp ℂ 2 ν → ℂ := fun p => ⟪Ψ₂ p.2, Ψ₁ p.1⟫_ℂ with hΦdef
  have hΦint : ∀ (F' G' : P.OrbitClosure → ℂ) (f g : Lp ℂ 2 ν), (f : _ → ℂ) =ᵐ[ν] F' →
      (g : _ → ℂ) =ᵐ[ν] G' → Φ (f, g) = ∫ z, F' z.1 * conj (G' z.2) ∂τ := by
    intro F' G' f g hf hg
    simp only [hΦdef]
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hΨ₁ f, hΨ₂ g, ae_fst_of_le h1 hf, ae_snd_of_le h2 hg] with z e1 e2 e3 e4
    rw [e1, e2, e3, e4, RCLike.inner_apply, mul_comm]
  -- the closed set of pairs satisfying the bound
  set Tset : Set (Lp ℂ 2 ν × Lp ℂ 2 ν) :=
    {p | ‖Φ p‖ ≤ c * acDist (koopman hν) p.1 * ‖p.2‖} with hTdef
  have hΦc : Continuous Φ :=
    continuous_inner.comp ((Ψ₂.continuous.comp continuous_snd).prodMk
      (Ψ₁.continuous.comp continuous_fst))
  have hTclosed : IsClosed Tset :=
    isClosed_le hΦc.norm (((continuous_const.mul
      ((Metric.continuous_infDist_pt _).comp continuous_fst)).mul
      (continuous_norm.comp continuous_snd)))
  have hdense : DenseRange fun p : C(P.OrbitClosure, ℂ) × C(P.OrbitClosure, ℂ) =>
      (ContinuousMap.toLp 2 ν ℂ p.1, ContinuousMap.toLp 2 ν ℂ p.2) :=
    (ContinuousMap.toLp_denseRange ℂ ν ℂ (show (2 : ℝ≥0∞) ≠ ∞ from ENNReal.ofNat_ne_top)).prodMap
      (ContinuousMap.toLp_denseRange ℂ ν ℂ (show (2 : ℝ≥0∞) ≠ ∞ from ENNReal.ofNat_ne_top))
  have hsub : Set.range (fun p : C(P.OrbitClosure, ℂ) × C(P.OrbitClosure, ℂ) =>
      (ContinuousMap.toLp 2 ν ℂ p.1, ContinuousMap.toLp 2 ν ℂ p.2)) ⊆ Tset := by
    rintro _ ⟨⟨F₀, G₀⟩, rfl⟩
    simp only [hTdef, Set.mem_ofPred_eq]
    rw [hΦint F₀ G₀ _ _ (ContinuousMap.coeFn_toLp ν F₀) (ContinuousMap.coeFn_toLp ν G₀)]
    exact pair_bound_continuous τ hτ F₀ G₀ _ (h F₀ G₀)
  have hall : Tset = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← hdense.closure_range]
    exact hTclosed.closure_subset_iff.mpr hsub
  have hmem : (hF.toLp F, hG.toLp G) ∈ Tset := hall ▸ Set.mem_univ _
  simp only [hTdef, Set.mem_ofPred_eq, acDist_eq_zero_of_hasACSpectrum hFac, mul_zero,
    zero_mul] at hmem
  rw [← hΦint F G (hF.toLp F) (hG.toLp G) (MemLp.coeFn_toLp hF) (MemLp.coeFn_toLp hG)]
  exact norm_le_zero_iff.mp hmem

end

end GelfondSarnak.Morphic
