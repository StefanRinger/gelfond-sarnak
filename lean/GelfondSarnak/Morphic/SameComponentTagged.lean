import GelfondSarnak.Morphic.SameComponentReduction
import GelfondSarnak.Morphic.ErgodicPieces

/-!
# `d:same-component` on `X_w` and on the tagged system

"Finally adding a finite tag with identity action replaces every ergodic measure by one with
a single fixed tag. The same-component pair theorem still compares that identical tag in
both marginals." The statement on the tagged system follows from the statement on `X_w`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter ComplexConjugate
open scoped ENNReal

/-- Statement, proved (`sameComponentX_of` in `SameComponentPairs.lean`).
Paper: d:same-component (Theorem "Two speeds on the same component") on `X_w`. For every ergodic
invariant probability `μ` and fixed `D ≥ 1` there is `p₀` such that for distinct primes `p, q > p₀`,
every `T^{Dp} × T^{Dq}`-invariant probability `τ` with both marginals dominated by `μ`, every
`F ∈ L²(μ)` with absolutely continuous `T`-spectrum and every `G ∈ L²(μ)` satisfy
`∫ F(x) conj(G(y)) dτ = 0`. The paper states it for the decorated system `X`, of which `X_w` is a
factor; it assumes the marginals absolutely continuous and derives the bound `≤ Dp μ` (the bound
here only weakens the input). -/
def SameComponentX : Prop :=
  ∀ (P : MorphicPresentation) (D : ℕ), 1 ≤ D →
    ∀ (μ : Measure P.OrbitClosure) [IsProbabilityMeasure μ] (hμ : Ergodic P.orbitShift μ),
    ∃ p₀ : ℕ, ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → p₀ < p → p₀ < q →
    ∀ (τ : Measure (P.OrbitClosure × P.OrbitClosure)) [IsProbabilityMeasure τ],
      MeasurePreserving (Prod.map (P.orbitShift^[D * p]) (P.orbitShift^[D * q])) τ τ →
    ∀ K : ℝ≥0∞, K ≠ ∞ → τ.map Prod.fst ≤ K • μ → τ.map Prod.snd ≤ K • μ →
    ∀ (F G : P.OrbitClosure → ℂ) (hF : MemLp F 2 μ), MemLp G 2 μ →
      HasACSpectrum (koopman hμ.toMeasurePreserving) (hF.toLp F) →
      ∫ z, F z.1 * conj (G z.2) ∂τ = 0

/-- Paper: the remark on tags after the proof of d:ac-transfer, applied to d:same-component.
Proves the tagged form `SameComponent` from `SameComponentX`. -/
theorem sameComponent_of (hX : SameComponentX) : SameComponent := by
  intro P D hD ν _ hν hT
  obtain ⟨T, hT, hνT⟩ := hT
  have hY : ν {p : P.SysPoint | p.2 ∈ T} = 1 := by
    have hm : MeasurableSet {p : P.SysPoint | p.2 ∈ T} := measurable_snd hT.measurableSet
    exact (prob_compl_eq_zero_iff hm).mp hνT
  obtain ⟨t, -, herg, heq⟩ := ergodic_tagged P hT ν hν hY
  set μ := ν.map Prod.fst with hμ
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  obtain ⟨p₀, hp₀⟩ := hX P D hD μ herg
  refine ⟨p₀, fun p q hp hq hpq hp0 hq0 τ _ hτ K hK h1 h2 F G hF hG hAC => ?_⟩
  set e : P.OrbitClosure → P.SysPoint := fun x => (x, t) with he
  have hem : Measurable e := measurable_id.prodMk measurable_const
  have hmp : MeasurePreserving e μ ν := ⟨hem, heq⟩
  -- `ν` lives on the tag `t`
  have htag : ∀ᵐ z ∂ν, z = e z.1 := by
    have h1 : ∀ᵐ x ∂μ, e x = e (e x).1 := Eventually.of_forall fun x => rfl
    rw [← heq]
    exact (ae_map_iff hem.aemeasurable (measurableSet_eq_fun measurable_id
      (hem.comp measurable_fst))).mpr h1
  -- the pushed joining on `X_w × X_w`
  set π : P.SysPoint × P.SysPoint → P.OrbitClosure × P.OrbitClosure :=
    Prod.map Prod.fst Prod.fst with hπdef
  have hπ : Measurable π := measurable_fst.prodMap measurable_fst
  set τX := τ.map π with hτX
  have : IsProbabilityMeasure τX :=
    (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).mpr inferInstance
  have hmeasS : Measurable (Prod.map (P.orbitShift^[D * p]) (P.orbitShift^[D * q])) :=
    (P.continuous_orbitShift.iterate _).measurable.prodMap
      (P.continuous_orbitShift.iterate _).measurable
  have hτXinv : MeasurePreserving (Prod.map (P.orbitShift^[D * p]) (P.orbitShift^[D * q]))
      τX τX :=
    (hπ.measurePreserving τ).of_semiconj hτ (fun z => rfl) hmeasS
  have hmarg1 : τX.map Prod.fst ≤ K • μ := by
    rw [hτX, Measure.map_map measurable_fst hπ,
      show (Prod.fst ∘ π) = Prod.fst ∘ Prod.fst from rfl,
      ← Measure.map_map measurable_fst measurable_fst, hμ,
      ← Measure.map_smul K measurable_fst.aemeasurable]
    exact Measure.map_mono h1 measurable_fst
  have hmarg2 : τX.map Prod.snd ≤ K • μ := by
    rw [hτX, Measure.map_map measurable_snd hπ,
      show (Prod.snd ∘ π) = Prod.fst ∘ Prod.snd from rfl,
      ← Measure.map_map measurable_fst measurable_snd, hμ,
      ← Measure.map_smul K measurable_fst.aemeasurable]
    exact Measure.map_mono h2 measurable_fst
  -- the observables on `X_w`
  have hFX : MemLp (F ∘ e) 2 μ := hF.comp_measurePreserving hmp
  have hGX : MemLp (G ∘ e) 2 μ := hG.comp_measurePreserving hmp
  set W : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢ ℂ e hmp with hWdef
  have hW : ∀ v, W (koopman hν.toMeasurePreserving v) =
      koopman herg.toMeasurePreserving (W v) := by
    intro v
    refine Lp.ext ?_
    have a1 := Lp.coeFn_compMeasurePreserving (koopman hν.toMeasurePreserving v) hmp
    have a2 := (Lp.coeFn_compMeasurePreserving v hν.toMeasurePreserving).comp_tendsto
      hmp.quasiMeasurePreserving.tendsto_ae
    have a3 := Lp.coeFn_compMeasurePreserving (W v) herg.toMeasurePreserving
    have a4 := (Lp.coeFn_compMeasurePreserving v hmp).comp_tendsto
      herg.toMeasurePreserving.quasiMeasurePreserving.tendsto_ae
    refine (a1.trans a2).trans (EventuallyEq.trans ?_ (a3.trans a4).symm)
    exact Eventually.of_forall fun x => rfl
  have hWF : W (hF.toLp F) = hFX.toLp (F ∘ e) := by
    refine Lp.ext ((Lp.coeFn_compMeasurePreserving _ hmp).trans ?_)
    refine ((MemLp.coeFn_toLp hF).comp_tendsto hmp.quasiMeasurePreserving.tendsto_ae).trans ?_
    exact (MemLp.coeFn_toLp hFX).symm
  have hACX : HasACSpectrum (koopman herg.toMeasurePreserving) (hFX.toLp (F ∘ e)) := by
    rw [← hWF]
    exact hAC.of_intertwine W hW
  have hzero := hp₀ p q hp hq hpq hp0 hq0 τX hτXinv K hK hmarg1 hmarg2 (F ∘ e) (G ∘ e)
    hFX hGX hACX
  -- transfer of the integral
  have hq1 : Measure.QuasiMeasurePreserving Prod.fst τX μ :=
    ⟨measurable_fst, Measure.absolutelyContinuous_of_le_smul hmarg1⟩
  have hq2 : Measure.QuasiMeasurePreserving Prod.snd τX μ :=
    ⟨measurable_snd, Measure.absolutelyContinuous_of_le_smul hmarg2⟩
  have hasm : AEStronglyMeasurable (fun w : P.OrbitClosure × P.OrbitClosure =>
      (F ∘ e) w.1 * conj ((G ∘ e) w.2)) τX :=
    (hFX.aestronglyMeasurable.comp_quasiMeasurePreserving hq1).mul
      (Complex.continuous_conj.comp_aestronglyMeasurable
        (hGX.aestronglyMeasurable.comp_quasiMeasurePreserving hq2))
  rw [hτX, integral_map hπ.aemeasurable hasm] at hzero
  have hac1 : τ.map Prod.fst ≪ ν := Measure.absolutelyContinuous_of_le_smul h1
  have hac2 : τ.map Prod.snd ≪ ν := Measure.absolutelyContinuous_of_le_smul h2
  have ht1 : ∀ᵐ z ∂τ, z.1 = e z.1.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (hac1.ae_le htag)
  have ht2 : ∀ᵐ z ∂τ, z.2 = e z.2.1 :=
    ae_of_ae_map measurable_snd.aemeasurable (hac2.ae_le htag)
  rw [← hzero]
  refine integral_congr_ae ?_
  filter_upwards [ht1, ht2] with z hz1 hz2
  simp only [Function.comp_apply, hπdef, Prod.map_fst, Prod.map_snd]
  rw [← hz1, ← hz2]

end

end GelfondSarnak.Morphic
