import GelfondSarnak.Morphic.PairStatements

/-!
# Glue for `d:same-component`: changing the order and the Pisot case

Paper, proof of `d:same-component` and the last paragraph of `d:returns`:
* `acPairsVanish_swap`: if the absolutely continuous pairings vanish in the slower
  coordinate, they vanish in the faster one ("its remaining singular part is orthogonal to
  the faster absolutely continuous part"), from the Lebesgue decomposition and
  `CrossTypeOrthogonality`;
* `acPairsVanish_of_pp_eq`: the conclusion of `d:pisot-pair` kills absolutely continuous
  observables, because they are orthogonal to all eigenvectors.
-/

set_option autoImplicit false

open MeasureTheory Filter ComplexConjugate
open scoped ENNReal InnerProductSpace

namespace GelfondSarnak.Morphic

noncomputable section

variable {X : Type*} [MeasurableSpace X]

/-- A function of the first coordinate is square integrable under a dominated joining. -/
theorem memLp_fst_of_le {μ : Measure X} {τ : Measure (X × X)} {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hle : τ.map Prod.fst ≤ K • μ) {F : X → ℂ} (hF : MemLp F 2 μ) :
    MemLp (fun z : X × X => F z.1) 2 τ :=
  (hF.of_measure_le_smul hK hle).comp_of_map measurable_fst.aemeasurable

theorem memLp_snd_of_le {μ : Measure X} {τ : Measure (X × X)} {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hle : τ.map Prod.snd ≤ K • μ) {F : X → ℂ} (hF : MemLp F 2 μ) :
    MemLp (fun z : X × X => F z.2) 2 τ :=
  (hF.of_measure_le_smul hK hle).comp_of_map measurable_snd.aemeasurable

theorem ae_fst_of_le {μ : Measure X} {τ : Measure (X × X)} {K : ℝ≥0∞}
    (hle : τ.map Prod.fst ≤ K • μ) {p : X → Prop} (h : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ z ∂τ, p z.1 :=
  ae_of_ae_map measurable_fst.aemeasurable
    ((Measure.absolutelyContinuous_of_le_smul hle).ae_le h)

theorem ae_snd_of_le {μ : Measure X} {τ : Measure (X × X)} {K : ℝ≥0∞}
    (hle : τ.map Prod.snd ≤ K • μ) {p : X → Prop} (h : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ z ∂τ, p z.2 :=
  ae_of_ae_map measurable_snd.aemeasurable
    ((Measure.absolutelyContinuous_of_le_smul hle).ae_le h)

theorem integrable_pair {μ : Measure X} {τ : Measure (X × X)} {K : ℝ≥0∞} (hK : K ≠ ∞)
    (h1 : τ.map Prod.fst ≤ K • μ) (h2 : τ.map Prod.snd ≤ K • μ) {F G : X → ℂ}
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    Integrable (fun z : X × X => F z.1 * conj (G z.2)) τ := by
  have hF' := memLp_fst_of_le hK h1 hF
  have hG' := (memLp_snd_of_le hK h2 hG).star
  exact hG'.integrable_mul hF' |>.congr (Eventually.of_forall fun z => by
    simp only [Pi.mul_apply, Pi.star_apply, Complex.star_def]; ring)

/-- The swapped joining. -/
theorem measurePreserving_swap_joining {S T : X → X} (hS : Measurable S) (hT : Measurable T)
    {τ : Measure (X × X)} (hτ : MeasurePreserving (Prod.map S T) τ τ) :
    MeasurePreserving (Prod.map T S) (τ.map Prod.swap) (τ.map Prod.swap) := by
  refine ⟨hT.prodMap hS, ?_⟩
  rw [Measure.map_map (hT.prodMap hS) measurable_swap,
    show Prod.map T S ∘ Prod.swap = Prod.swap ∘ Prod.map S T from rfl,
    ← Measure.map_map measurable_swap (hS.prodMap hT), hτ.map_eq]

namespace MorphicPresentation

variable (P : MorphicPresentation)

theorem measurable_iterate_shift (n : ℕ) : Measurable (P.orbitShift^[n]) :=
  (P.continuous_orbitShift.iterate n).measurable

end MorphicPresentation

/-- Paper, proof of d:same-component: absolutely continuous pairings vanishing in the slower
coordinate also vanish in the faster coordinate. -/
theorem acPairsVanish_swap (hS2 : MorphicInputs.LebesgueSpectralDecomposition)
    (hX : CrossTypeOrthogonality) {P : MorphicPresentation} {μ : Measure P.OrbitClosure}
    [IsProbabilityMeasure μ] (hμ : MeasurePreserving P.orbitShift μ μ) {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (h : ACPairsVanish P μ hμ b a) : ACPairsVanish P μ hμ a b := by
  intro τ _ hτ K hK h1 h2 F G hF hG hFac
  obtain ⟨A, S, hGAS, hA, hS⟩ := (hS2 _ (koopman hμ)).1 (hG.toLp G)
  have hAm : MemLp (A : P.OrbitClosure → ℂ) 2 μ := Lp.memLp A
  have hSm : MemLp (S : P.OrbitClosure → ℂ) 2 μ := Lp.memLp S
  have hGae : G =ᵐ[μ] fun x => (A : P.OrbitClosure → ℂ) x + (S : P.OrbitClosure → ℂ) x := by
    have e1 := MemLp.coeFn_toLp hG
    have e2 : ((hG.toLp G : Lp ℂ 2 μ) : P.OrbitClosure → ℂ) =ᵐ[μ] ((A + S : Lp ℂ 2 μ) :
        P.OrbitClosure → ℂ) := by rw [hGAS]
    filter_upwards [e1, e2, Lp.coeFn_add A S] with x h1 h2 h3
    rw [← h1, h2, h3]; rfl
  have hsplit : ∫ z, F z.1 * conj (G z.2) ∂τ =
      (∫ z, F z.1 * conj ((A : P.OrbitClosure → ℂ) z.2) ∂τ) +
        ∫ z, F z.1 * conj ((S : P.OrbitClosure → ℂ) z.2) ∂τ := by
    rw [← integral_add (integrable_pair hK h1 h2 hF hAm) (integrable_pair hK h1 h2 hF hSm)]
    refine integral_congr_ae ?_
    filter_upwards [ae_snd_of_le h2 hGae] with z hz
    rw [hz, map_add, mul_add]
  -- the singular part pairs to zero with the absolutely continuous `F`
  have hzeroS : ∫ z, F z.1 * conj ((S : P.OrbitClosure → ℂ) z.2) ∂τ = 0 :=
    hX P μ hμ a b ha hb τ hτ K hK h1 h2 F S hF hSm hFac (by rwa [Lp.toLp_coeFn])
  -- the absolutely continuous part sits in the slower coordinate after swapping
  have hzeroA : ∫ z, F z.1 * conj ((A : P.OrbitClosure → ℂ) z.2) ∂τ = 0 := by
    haveI : IsProbabilityMeasure (τ.map Prod.swap) :=
      (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr inferInstance
    have hτs := measurePreserving_swap_joining (P.measurable_iterate_shift a)
      (P.measurable_iterate_shift b) hτ
    have hm1 : (τ.map Prod.swap).map Prod.fst ≤ K • μ := by
      rw [Measure.map_map measurable_fst measurable_swap]; exact h2
    have hm2 : (τ.map Prod.swap).map Prod.snd ≤ K • μ := by
      rw [Measure.map_map measurable_snd measurable_swap]; exact h1
    have h0 := h (τ.map Prod.swap) hτs K hK hm1 hm2 A F hAm hF (by rwa [Lp.toLp_coeFn])
    have hasm : AEStronglyMeasurable (fun w : P.OrbitClosure × P.OrbitClosure =>
        (A : P.OrbitClosure → ℂ) w.1 * conj (F w.2)) (τ.map Prod.swap) :=
      (integrable_pair hK hm1 hm2 hAm hF).aestronglyMeasurable
    rw [integral_map measurable_swap.aemeasurable hasm] at h0
    have : ∫ z, F z.1 * conj ((A : P.OrbitClosure → ℂ) z.2) ∂τ =
        conj (∫ z, (A : P.OrbitClosure → ℂ) z.2 * conj (F z.1) ∂τ) := by
      rw [← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [map_mul, Complex.conj_conj]; ring
    rw [this]
    simpa using h0
  rw [hsplit, hzeroA, hzeroS, add_zero]

/-- Paper, end of d:returns: the conclusion of d:pisot-pair kills absolutely continuous
observables (they are orthogonal to every eigenvector). -/
theorem acPairsVanish_of_pp_eq {P : MorphicPresentation} {ν : Measure P.OrbitClosure}
    [IsProbabilityMeasure ν] (hν : MeasurePreserving P.orbitShift ν ν) {a b : ℕ}
    (h : ∀ (τ : Measure (P.OrbitClosure × P.OrbitClosure)) [IsProbabilityMeasure τ],
      MeasurePreserving (Prod.map (P.orbitShift^[a]) (P.orbitShift^[b])) τ τ →
      ∀ K : ℝ≥0∞, K ≠ ∞ → τ.map Prod.fst ≤ K • ν → τ.map Prod.snd ≤ K • ν →
      ∀ (F G : P.OrbitClosure → ℂ) (hF : MemLp F 2 ν) (hG : MemLp G 2 ν),
        ∫ z, F z.1 * conj (G z.2) ∂τ =
          ∫ z, (ppProjection (koopman hν) (hF.toLp F) : P.OrbitClosure → ℂ) z.1 *
            conj ((ppProjection (koopman hν) (hG.toLp G) : P.OrbitClosure → ℂ) z.2) ∂τ) :
    ACPairsVanish P ν hν a b := by
  intro τ _ hτ K hK h1 h2 F G hF hG hFac
  rw [h τ hτ K hK h1 h2 F G hF hG, ppProjection_eq_zero_of_hasACSpectrum hFac]
  have h0 : ((0 : Lp ℂ 2 ν) : P.OrbitClosure → ℂ) =ᵐ[ν] 0 := Lp.coeFn_zero ℂ 2 ν
  have : ∀ᵐ z ∂τ, ((0 : Lp ℂ 2 ν) : P.OrbitClosure → ℂ) z.1 *
      conj ((ppProjection (koopman hν) (hG.toLp G) : P.OrbitClosure → ℂ) z.2) = 0 := by
    filter_upwards [ae_fst_of_le h1 h0] with z hz
    rw [hz, Pi.zero_apply, zero_mul]
  rw [integral_congr_ae this, integral_zero]

end

end GelfondSarnak.Morphic
