import GelfondSarnak.Morphic.DensityPowerProof
import GelfondSarnak.Morphic.ErgodicPieces

/-!
# `d:rational-primes` on `X_w` and on the tagged system

"Adding a finite tag with identity action replaces every ergodic measure by one with a
single fixed tag." The statement on the tagged system follows from the statement on `X_w`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter
open scoped ENNReal

/-- Statement, proved (`rationalPrimesX_of`, from `RationalPrimesDecorated` and
`MorphicInputs.ErgodicLift`).
Paper: d:rational-primes (second sentence of Lemma "Interior
occurrences and rational primes"): for each ergodic invariant probability on `X_w` only
finitely many primes divide the orders of its root-of-unity eigenvalues. The paper states
it on the decorated system `X`, of which `X_w` is a factor; eigenfunctions of a factor lift. -/
def RationalPrimesX : Prop :=
  ∀ (P : MorphicPresentation) (μ : Measure P.OrbitClosure) [IsProbabilityMeasure μ],
    Ergodic P.orbitShift μ →
    ∃ E : Finset ℕ, ∀ (f : P.OrbitClosure → ℂ) (ζ : ℂ), MemLp f 2 μ →
      (∃ q : ℕ, 1 ≤ q ∧ ζ ^ q = 1) →
      (∀ᵐ x ∂μ, f (P.orbitShift x) = ζ * f x) → ¬ (f =ᵐ[μ] 0) →
        ∀ p : ℕ, p.Prime → p ∣ orderOf ζ → p ∈ E

/-- Paper: the remark on tags after the proof of d:ac-transfer, applied to
d:rational-primes. Proves the tagged form `RationalPrimes` from `RationalPrimesX`. -/
theorem rationalPrimes_of (hX : RationalPrimesX) : RationalPrimes := by
  intro P ν _ hν hT
  obtain ⟨T, hT, hνT⟩ := hT
  have hY : ν {p : P.SysPoint | p.2 ∈ T} = 1 := by
    have hm : MeasurableSet {p : P.SysPoint | p.2 ∈ T} := measurable_snd hT.measurableSet
    exact (prob_compl_eq_zero_iff hm).mp hνT
  obtain ⟨t, -, herg, heq⟩ := ergodic_tagged P hT ν hν hY
  set μ := ν.map Prod.fst with hμ
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  obtain ⟨E, hE⟩ := hX P μ herg
  refine ⟨E, fun f ζ hf hζ heig hne p hp hpd => ?_⟩
  set e : P.OrbitClosure → P.SysPoint := fun x => (x, t) with he
  have hem : Measurable e := measurable_id.prodMk measurable_const
  have hmp : MeasurePreserving e μ ν := ⟨hem, heq⟩
  have hfst : MeasurePreserving Prod.fst ν μ := measurable_fst.measurePreserving ν
  -- the restricted function
  set g : P.OrbitClosure → ℂ := f ∘ e with hg
  have hgm : MemLp g 2 μ := hf.comp_measurePreserving hmp
  have hgeig : ∀ᵐ x ∂μ, g (P.orbitShift x) = ζ * g x := by
    have := hmp.quasiMeasurePreserving.ae heig
    filter_upwards [this] with x hx
    exact hx
  -- `ν` lives on the tag `t`
  have htag : ∀ᵐ z ∂ν, z = e z.1 := by
    have h1 : ∀ᵐ x ∂μ, e x = e (e x).1 := Eventually.of_forall fun x => rfl
    rw [← heq]
    exact (ae_map_iff hem.aemeasurable (measurableSet_eq_fun measurable_id
      (hem.comp measurable_fst))).mpr h1
  have hgne : ¬ (g =ᵐ[μ] 0) := by
    intro hg0
    apply hne
    have h2 : g ∘ Prod.fst =ᵐ[ν] 0 := by
      have := hfst.quasiMeasurePreserving.ae hg0
      filter_upwards [this] with z hz
      exact hz
    filter_upwards [htag, h2] with z hz1 hz2
    rw [hz1]
    exact hz2
  exact hE g ζ hgm hζ hgeig hgne p hp hpd

end

end GelfondSarnak.Morphic
