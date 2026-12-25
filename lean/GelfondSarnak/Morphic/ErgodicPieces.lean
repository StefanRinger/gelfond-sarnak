import GelfondSarnak.Morphic.TransferStatements
import GelfondSarnak.Morphic.ACReduction
import GelfondSarnak.MorphicInputs.ErgodicDecomposition

/-!
# The finite ergodic decomposition of the tagged system

`FiniteErgodicDecomposition` (used in the proofs of d:ac-transfer and d:density-power) is
proved from the finiteness of the ergodic list (`d:tile-frequencies`,
`d:bounded-components`) and the standard ergodic decomposition. A finite tag with identity
action replaces every ergodic measure by one with a single fixed tag ("adding a finite tag
with identity action replaces every ergodic measure by one with a single fixed tag").
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter
open scoped ENNReal

/-- Statement, proved (`finitelyManyErgodic_of`, from `FinitelyManyErgodicDecorated` and
`MorphicInputs.ErgodicLift`).
Paper: d:tile-frequencies (second sentence, "There are finitely many
ergodic invariant probabilities on `X`") together with d:bounded-components, for the
one-sided orbit closure `X_w`. The paper proves it on the decorated two-sided system `X`;
`X_w` is a factor of it ("Every one-sided point of `X_w` lifts to the one-sided decorated
closure"), and ergodic measures of a factor are images of ergodic measures. -/
def FinitelyManyErgodic : Prop :=
  ∀ P : MorphicPresentation, ∃ S : Set (Measure P.OrbitClosure), S.Finite ∧
    ∀ μ : Measure P.OrbitClosure, IsProbabilityMeasure μ → Ergodic P.orbitShift μ → μ ∈ S

/-- The orbit closure is Polish (a closed subset of `ℂ^ℕ`). -/
theorem MorphicPresentation.polishSpace_orbitClosure (P : MorphicPresentation) :
    PolishSpace P.OrbitClosure :=
  isClosed_closure.polishSpace

/-- An ergodic invariant probability of the tagged system lives on a single tag `t` and is
the image of its `X_w`-marginal under `x ↦ (x, t)`; that marginal is ergodic. -/
theorem ergodic_tagged (P : MorphicPresentation) {T : Set ℂ} (hT : T.Finite)
    (μ : Measure P.SysPoint) [IsProbabilityMeasure μ] (hμ : Ergodic (P.sysStep 1) μ)
    (hμY : μ {p : P.SysPoint | p.2 ∈ T} = 1) :
    ∃ t ∈ T, Ergodic P.orbitShift (μ.map Prod.fst) ∧
      (μ.map Prod.fst).map (fun x => (x, t)) = μ := by
  have hex : ∃ t ∈ T, μ {p : P.SysPoint | p.2 = t}ᶜ = 0 := by
    by_contra hno
    push Not at hno
    have h0 : ∀ t ∈ T, μ {p : P.SysPoint | p.2 = t} = 0 := fun t ht =>
      (hμ.toPreErgodic.measure_self_or_compl_eq_zero
        (measurable_snd (measurableSet_singleton t)) rfl).resolve_right (hno t ht)
    have hsub : {p : P.SysPoint | p.2 ∈ T} ⊆ ⋃ t ∈ T, {p : P.SysPoint | p.2 = t} :=
      fun p hp => Set.mem_biUnion hp rfl
    have hnull : μ {p : P.SysPoint | p.2 ∈ T} = 0 :=
      measure_mono_null hsub ((measure_biUnion_null_iff hT.countable).mpr h0)
    rw [hnull] at hμY
    exact zero_ne_one hμY
  obtain ⟨t, ht, hμt⟩ := hex
  refine ⟨t, ht, ?_, ?_⟩
  · exact (measurable_fst.measurePreserving μ).ergodic_of_ergodic_semiconj hμ
      P.continuous_orbitShift.measurable (fun p => rfl)
  · have hae : (fun p : P.SysPoint => (p.1, t)) =ᵐ[μ] id := by
      have : ∀ᵐ p ∂μ, p ∈ {p : P.SysPoint | p.2 = t} := ae_iff.mpr hμt
      filter_upwards [this] with p hp
      exact Prod.ext rfl hp.symm
    have hmeas : Measurable (fun x : P.OrbitClosure => (x, t)) :=
      measurable_id.prodMk measurable_const
    rw [Measure.map_map hmeas measurable_fst]
    rw [show (fun x : P.OrbitClosure => (x, t)) ∘ Prod.fst = fun p : P.SysPoint => (p.1, t)
      from rfl, Measure.map_congr hae, Measure.map_id]

/-- Paper: the finite ergodic decomposition used in the proofs of d:ac-transfer and
d:density-power, proved from d:tile-frequencies (finitely many ergodic measures) and the
standard ergodic decomposition. Proves `FiniteErgodicDecomposition`. -/
theorem finiteErgodicDecomposition_of (hStd : MorphicInputs.FiniteErgodicDecompositionStd)
    (hFin : FinitelyManyErgodic) : FiniteErgodicDecomposition := by
  classical
  intro P ν _ hν hT
  obtain ⟨T, hT, hνT⟩ := hT
  haveI : PolishSpace P.OrbitClosure := P.polishSpace_orbitClosure
  obtain ⟨SX, hSX, hSXall⟩ := hFin P
  set Y : Set P.SysPoint := {p | p.2 ∈ T} with hY
  have hYm : MeasurableSet Y := measurable_snd hT.measurableSet
  have hYinv : P.sysStep 1 ⁻¹' Y = Y := rfl
  set S : Set (Measure P.SysPoint) :=
    ⋃ t ∈ T, (fun m : Measure P.OrbitClosure => m.map (fun x => (x, t))) '' SX with hS
  have hSfin : S.Finite := hT.biUnion fun t _ => hSX.image _
  refine hStd P.SysPoint (P.sysStep 1) (P.measurable_sysStep 1) Y hYm hYinv
    ⟨S, hSfin, fun μ hμ hμerg hμY => ?_⟩ ν hν hνT
  have := hμ
  obtain ⟨t, ht, herg, heq⟩ := ergodic_tagged P hT μ hμerg hμY
  have hprob : IsProbabilityMeasure (μ.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr hμ
  exact Set.mem_biUnion ht ⟨μ.map Prod.fst, hSXall _ hprob herg, heq⟩

end

end GelfondSarnak.Morphic
