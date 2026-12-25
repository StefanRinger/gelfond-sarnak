import GelfondSarnak.Morphic.GeometricMean
import GelfondSarnak.Morphic.ErgodicPieces
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Lifting dominated joinings through a factor map

Paper, d:same-component is stated for the decorated system `X`, of which `X_w` is a factor
(`π : X → X_w`, `μ = π_*ν`). A `T^a × T^b`-invariant probability `τ` on `X_w × X_w` with
marginals `≤ Kμ` lifts to a `T^a × T^b`-invariant probability `τ̃` on `X × X` with marginals
`≤ Kν` and `(π × π)_* τ̃ = τ`:

* the disintegration `κ` of `ν` over `π` (`exists_fiber_kernel`, conditional kernel of
  `(π, id)_*ν`), concentrated on the fibres;
* `τ₀ = ∫ κ(x) ⊗ κ(y) dτ(x, y)` projects to `τ` and has marginals `≤ Kν`
  (`lift_joining₀`);
* Cesàro averages of `τ₀` along `T^a × T^b` and a weak limit point (Prokhorov compactness)
  give the invariant lift (`exists_lift_joining`).
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction NNReal

namespace GelfondSarnak.Morphic

noncomputable section

theorem eq_dirac_of_compl_null {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (m : Measure X) [IsProbabilityMeasure m] {x : X} (h : m {x}ᶜ = 0) :
    m = Measure.dirac x := by
  ext A hA
  rw [Measure.dirac_apply' x hA]
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx, Pi.one_apply]
    have hc : m Aᶜ = 0 := measure_mono_null (fun y (hy : y ∈ Aᶜ) => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hy ⊢
      rintro rfl
      exact hy hx) h
    exact (prob_compl_eq_zero_iff hA).mp hc
  · rw [Set.indicator_of_notMem hx]
    exact measure_mono_null (fun y (hy : y ∈ A) => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      rintro rfl
      exact hx hy) h

variable {P D : MorphicPresentation}

/-- The disintegration of `ν` over a continuous map `π`: a Markov kernel concentrated on the
fibres with `κ ∘ π_*ν = ν`. -/
theorem exists_fiber_kernel (π : D.OrbitClosure → P.OrbitClosure) (hπc : Continuous π)
    (ν : Measure D.OrbitClosure) [IsProbabilityMeasure ν] :
    ∃ κ : Kernel P.OrbitClosure D.OrbitClosure, IsMarkovKernel κ ∧ κ ∘ₘ (ν.map π) = ν ∧
      ∀ᵐ x ∂(ν.map π), κ x {y | π y ≠ x} = 0 := by
  have : PolishSpace D.OrbitClosure := D.polishSpace_orbitClosure
  have : Nonempty D.OrbitClosure := ⟨⟨D.word, D.word_mem_orbitClosure⟩⟩
  have hπm : Measurable π := hπc.measurable
  have hgm : Measurable (fun y : D.OrbitClosure => (π y, y)) := hπm.prodMk measurable_id
  set ρ : Measure (P.OrbitClosure × D.OrbitClosure) := ν.map (fun y => (π y, y)) with hρ
  have : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hgm.aemeasurable).mpr inferInstance
  have hfst : ρ.fst = ν.map π := by
    rw [hρ, Measure.fst, Measure.map_map measurable_fst hgm]
    rfl
  refine ⟨ρ.condKernel, inferInstance, ?_, ?_⟩
  · have h := congrArg Measure.snd (ρ.disintegrate ρ.condKernel)
    rw [Measure.snd_compProd, hfst] at h
    rw [h, hρ, Measure.snd, Measure.map_map measurable_snd hgm]
    exact Measure.map_id
  · set S : Set (P.OrbitClosure × D.OrbitClosure) := {z | π z.2 ≠ z.1} with hSdef
    have hS : MeasurableSet S :=
      (isClosed_eq (hπc.comp continuous_snd) continuous_fst).isOpen_compl.measurableSet
    have h0 : ρ S = 0 := by
      rw [hρ, Measure.map_apply hgm hS]
      have : (fun y : D.OrbitClosure => (π y, y)) ⁻¹' S = ∅ := by
        ext y
        simp [hSdef]
      rw [this, measure_empty]
    rw [← ρ.disintegrate ρ.condKernel, Measure.compProd_apply hS, hfst,
      lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hS)] at h0
    filter_upwards [h0] with x hx
    exact hx

/-- The product kernel `(x, y) ↦ κ(x) ⊗ κ(y)`. -/
def pairKernel (κ : Kernel P.OrbitClosure D.OrbitClosure) :
    Kernel (P.OrbitClosure × P.OrbitClosure) (D.OrbitClosure × D.OrbitClosure) :=
  (κ.comap Prod.fst measurable_fst) ×ₖ (κ.comap Prod.snd measurable_snd)

instance (κ : Kernel P.OrbitClosure D.OrbitClosure) [IsMarkovKernel κ] :
    IsMarkovKernel (pairKernel κ) := by
  unfold pairKernel
  infer_instance

theorem comp_comap_fst (κ : Kernel P.OrbitClosure D.OrbitClosure) [IsMarkovKernel κ]
    (τ : Measure (P.OrbitClosure × P.OrbitClosure)) :
    (κ.comap Prod.fst measurable_fst : Kernel (P.OrbitClosure × P.OrbitClosure) D.OrbitClosure) ∘ₘ τ =
      κ ∘ₘ (τ.map Prod.fst) := by
  ext A hA
  rw [Measure.bind_apply hA (Kernel.aemeasurable _), Measure.bind_apply hA (Kernel.aemeasurable _),
    lintegral_map (κ.measurable_coe hA) measurable_fst]
  rfl

theorem comp_comap_snd (κ : Kernel P.OrbitClosure D.OrbitClosure) [IsMarkovKernel κ]
    (τ : Measure (P.OrbitClosure × P.OrbitClosure)) :
    (κ.comap Prod.snd measurable_snd : Kernel (P.OrbitClosure × P.OrbitClosure) D.OrbitClosure) ∘ₘ τ =
      κ ∘ₘ (τ.map Prod.snd) := by
  ext A hA
  rw [Measure.bind_apply hA (Kernel.aemeasurable _), Measure.bind_apply hA (Kernel.aemeasurable _),
    lintegral_map (κ.measurable_coe hA) measurable_snd]
  rfl

theorem comp_mono (κ : Kernel P.OrbitClosure D.OrbitClosure) {m m' : Measure P.OrbitClosure}
    (h : m ≤ m') : κ ∘ₘ m ≤ κ ∘ₘ m' := by
  rw [Measure.le_iff]
  intro A hA
  rw [Measure.bind_apply hA (Kernel.aemeasurable _), Measure.bind_apply hA (Kernel.aemeasurable _)]
  exact lintegral_mono' h le_rfl

/-- The first lift `τ₀ = ∫ κ(x) ⊗ κ(y) dτ`: it projects to `τ` and has marginals `≤ Kν`. -/
theorem lift_joining₀ (π : D.OrbitClosure → P.OrbitClosure) (hπc : Continuous π)
    (ν : Measure D.OrbitClosure) (κ : Kernel P.OrbitClosure D.OrbitClosure) [IsMarkovKernel κ]
    (hκν : κ ∘ₘ (ν.map π) = ν) (hκf : ∀ᵐ x ∂(ν.map π), κ x {y | π y ≠ x} = 0)
    (τ : Measure (P.OrbitClosure × P.OrbitClosure)) [IsProbabilityMeasure τ] {K : ℝ≥0∞}
    (h1 : τ.map Prod.fst ≤ K • ν.map π) (h2 : τ.map Prod.snd ≤ K • ν.map π) :
    (pairKernel κ ∘ₘ τ).map (Prod.map π π) = τ ∧
      (pairKernel κ ∘ₘ τ).map Prod.fst ≤ K • ν ∧ (pairKernel κ ∘ₘ τ).map Prod.snd ≤ K • ν := by
  have hπm : Measurable π := hπc.measurable
  have hdirac : ∀ x, κ x {y | π y ≠ x} = 0 → (κ x).map π = Measure.dirac x := by
    intro x hx
    have : IsProbabilityMeasure ((κ x).map π) :=
      (Measure.isProbabilityMeasure_map_iff hπm.aemeasurable).mpr inferInstance
    refine eq_dirac_of_compl_null _ ?_
    rw [Measure.map_apply hπm (measurableSet_singleton x).compl]
    exact hx
  refine ⟨?_, ?_, ?_⟩
  · rw [Measure.map_comp _ _ (hπm.prodMap hπm)]
    refine (Measure.comp_congr ?_).trans Measure.id_comp
    filter_upwards [ae_fst_of_le h1 hκf, ae_snd_of_le h2 hκf] with z hz1 hz2
    rw [Kernel.map_apply _ (hπm.prodMap hπm), pairKernel, Kernel.prod_apply,
      Kernel.comap_apply, Kernel.comap_apply, Kernel.id_apply,
      ← Measure.map_prod_map _ _ hπm hπm, hdirac _ hz1, hdirac _ hz2, Measure.dirac_prod_dirac]
  · rw [Measure.map_comp _ _ measurable_fst]
    have e : (pairKernel κ).map Prod.fst = κ.comap Prod.fst measurable_fst := by
      rw [pairKernel, ← Kernel.fst_eq, Kernel.fst_prod]
    rw [e, comp_comap_fst, ← hκν, ← Measure.comp_smul]
    exact comp_mono κ h1
  · rw [Measure.map_comp _ _ measurable_snd]
    have e : (pairKernel κ).map Prod.snd = κ.comap Prod.snd measurable_snd := by
      rw [pairKernel, ← Kernel.snd_eq, Kernel.snd_prod]
    rw [e, comp_comap_snd, ← hκν, ← Measure.comp_smul]
    exact comp_mono κ h2

/-! ### Cesàro averages and invariant limit points -/

section Cesaro

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Cesàro averages `(N+1)⁻¹ ∑_{n ≤ N} (S^n)_* τ₀`. -/
def cesaroMeasure (S : Ω → Ω) (τ₀ : Measure Ω) (N : ℕ) : Measure Ω :=
  ((N : ℝ≥0∞) + 1)⁻¹ • ∑ n ∈ Finset.range (N + 1), τ₀.map (S^[n])

theorem cesaro_inv_toReal (N : ℕ) : (((N : ℝ≥0∞) + 1)⁻¹).toReal = ((N : ℝ) + 1)⁻¹ := by
  rw [ENNReal.toReal_inv, ENNReal.toReal_add (ENNReal.natCast_ne_top N) ENNReal.one_ne_top,
    ENNReal.toReal_natCast, ENNReal.toReal_one]

theorem cesaro_inv_mul_card (N : ℕ) :
    ((N : ℝ≥0∞) + 1)⁻¹ * ((Finset.range (N + 1)).card : ℝ≥0∞) = 1 := by
  rw [Finset.card_range, Nat.cast_add, Nat.cast_one]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

theorem isProbabilityMeasure_cesaroMeasure {S : Ω → Ω} (hS : Measurable S) (τ₀ : Measure Ω)
    [IsProbabilityMeasure τ₀] (N : ℕ) : IsProbabilityMeasure (cesaroMeasure S τ₀ N) := by
  constructor
  rw [cesaroMeasure, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply]
  simp_rw [Measure.map_apply (hS.iterate _) MeasurableSet.univ, Set.preimage_univ, measure_univ]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact cesaro_inv_mul_card N

theorem lintegral_cesaroMeasure {S : Ω → Ω} (hS : Measurable S) (τ₀ : Measure Ω)
    {f : Ω → ℝ≥0∞} (hf : Measurable f) (N : ℕ) :
    ∫⁻ x, f x ∂(cesaroMeasure S τ₀ N) =
      ((N : ℝ≥0∞) + 1)⁻¹ * ∑ n ∈ Finset.range (N + 1), ∫⁻ x, f (S^[n] x) ∂τ₀ := by
  rw [cesaroMeasure, lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun n _ => lintegral_map hf (hS.iterate n)

variable [TopologicalSpace Ω] [BorelSpace Ω]

theorem integral_cesaroMeasure {S : Ω → Ω} (hS : Measurable S) (τ₀ : Measure Ω)
    [IsFiniteMeasure τ₀] (f : Ω →ᵇ ℝ) (N : ℕ) :
    ∫ x, f x ∂(cesaroMeasure S τ₀ N) =
      ((N : ℝ) + 1)⁻¹ * ∑ n ∈ Finset.range (N + 1), ∫ x, f (S^[n] x) ∂τ₀ := by
  rw [cesaroMeasure, integral_smul_measure, cesaro_inv_toReal, smul_eq_mul,
    integral_finsetSum_measure (fun n _ => f.integrable _)]
  congr 1
  exact Finset.sum_congr rfl fun n _ =>
    integral_map (hS.iterate n).aemeasurable f.continuous.aestronglyMeasurable

/-- The invariance defect of the Cesàro averages tends to zero. -/
theorem tendsto_cesaro_defect {S : Ω → Ω} (hS : Continuous S) (τ₀ : Measure Ω)
    [IsProbabilityMeasure τ₀] (f : Ω →ᵇ ℝ) :
    Tendsto (fun N => ∫ x, f (S x) ∂(cesaroMeasure S τ₀ N) - ∫ x, f x ∂(cesaroMeasure S τ₀ N))
      atTop (𝓝 0) := by
  have hSm : Measurable S := hS.measurable
  set fS : Ω →ᵇ ℝ := f.compContinuous ⟨S, hS⟩ with hfS
  have key : ∀ N, ∫ x, f (S x) ∂(cesaroMeasure S τ₀ N) - ∫ x, f x ∂(cesaroMeasure S τ₀ N) =
      ((N : ℝ) + 1)⁻¹ * (∫ x, f (S^[N + 1] x) ∂τ₀ - ∫ x, f x ∂τ₀) := by
    intro N
    have e1 := integral_cesaroMeasure hSm τ₀ fS N
    have e2 := integral_cesaroMeasure hSm τ₀ f N
    simp only [hfS, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk] at e1
    rw [e1, e2, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    have h := Finset.sum_range_sub (fun n => ∫ x, f (S^[n] x) ∂τ₀) (N + 1)
    simp only [Function.iterate_zero, id] at h
    rw [← h]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Function.iterate_succ']
    rfl
  have hb : ∀ g : Ω → Ω, ‖∫ x, f (g x) ∂τ₀‖ ≤ ‖f‖ := by
    intro g
    have := norm_integral_le_of_norm_le_const (μ := τ₀) (f := fun x => f (g x))
      (Eventually.of_forall fun x => f.norm_coe_le_norm (g x))
    simpa using this
  refine squeeze_zero_norm (a := fun N : ℕ => 2 * ‖f‖ * (1 / ((N : ℝ) + 1))) (fun N => ?_) ?_
  · rw [key, norm_mul, norm_inv, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)]
    have h1 := hb (S^[N + 1])
    have h2 := hb id
    simp only [id] at h2
    calc ((N : ℝ) + 1)⁻¹ * ‖∫ x, f (S^[N + 1] x) ∂τ₀ - ∫ x, f x ∂τ₀‖
        ≤ ((N : ℝ) + 1)⁻¹ * (‖f‖ + ‖f‖) := by
          gcongr
          exact (norm_sub_le _ _).trans (add_le_add h1 h2)
      _ = 2 * ‖f‖ * (1 / ((N : ℝ) + 1)) := by ring
  · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * ‖f‖)

/-- Krylov–Bogolyubov: probabilities with vanishing invariance defect have an invariant limit
point, along an ultrafilter finer than `atTop`. -/
theorem exists_ultrafilter_invariant_limit [CompactSpace Ω] [T2Space Ω]
    [TopologicalSpace.PseudoMetrizableSpace Ω] (S : Ω → Ω) (hS : Continuous S)
    (m : ℕ → ProbabilityMeasure Ω)
    (hdef : ∀ f : Ω →ᵇ ℝ, Tendsto (fun N => ∫ x, f (S x) ∂(m N : Measure Ω) -
      ∫ x, f x ∂(m N : Measure Ω)) atTop (𝓝 0)) :
    ∃ (U : Ultrafilter ℕ) (m₀ : ProbabilityMeasure Ω), (U : Filter ℕ) ≤ atTop ∧
      Tendsto m U (𝓝 m₀) ∧ (m₀ : Measure Ω).map S = m₀ := by
  set U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨m₀, -, hm₀⟩ := isCompact_univ.ultrafilter_le_nhds (U.map m) (by simp)
  have ht : Tendsto m U (𝓝 m₀) := by
    rw [Tendsto, ← Ultrafilter.coe_map]
    exact hm₀
  refine ⟨U, m₀, hU, ht, ?_⟩
  have hSm : Measurable S := hS.measurable
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_map hSm.aemeasurable f.continuous.aestronglyMeasurable]
  set fS : Ω →ᵇ ℝ := f.compContinuous ⟨S, hS⟩ with hfS
  have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht fS
  have h2 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht f
  have h3 := (hdef f).mono_left hU
  have h4 := tendsto_nhds_unique (h1.sub h2) h3
  simp only [hfS, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk] at h4
  exact sub_eq_zero.mp h4

end Cesaro

/-- Lifting a dominated invariant joining through the factor map: from `τ` on `X_w × X_w`
invariant under `T^a × T^b` with marginals `≤ K π_*ν` to `τ'` on `X × X`, invariant, with
marginals `≤ Kν` and `(π × π)_* τ' = τ`. -/
theorem exists_lift_joining (π : D.OrbitClosure → P.OrbitClosure) (hπc : Continuous π)
    (hπT : ∀ x, π (D.orbitShift x) = P.orbitShift (π x))
    (ν : Measure D.OrbitClosure) [IsProbabilityMeasure ν]
    (hν : MeasurePreserving D.orbitShift ν ν) (a b : ℕ)
    (τ : Measure (P.OrbitClosure × P.OrbitClosure)) [IsProbabilityMeasure τ]
    (hτ : MeasurePreserving (Prod.map (P.orbitShift^[a]) (P.orbitShift^[b])) τ τ)
    {K : ℝ≥0∞} (hK : K ≠ ∞) (h1 : τ.map Prod.fst ≤ K • ν.map π)
    (h2 : τ.map Prod.snd ≤ K • ν.map π) :
    ∃ τ' : Measure (D.OrbitClosure × D.OrbitClosure), IsProbabilityMeasure τ' ∧
      MeasurePreserving (Prod.map (D.orbitShift^[a]) (D.orbitShift^[b])) τ' τ' ∧
      τ'.map Prod.fst ≤ K • ν ∧ τ'.map Prod.snd ≤ K • ν ∧ τ'.map (Prod.map π π) = τ := by
  obtain ⟨κ, hκ, hκν, hκf⟩ := exists_fiber_kernel π hπc ν
  obtain ⟨hproj, hm1, hm2⟩ := lift_joining₀ π hπc ν κ hκν hκf τ h1 h2
  set τ₀ := pairKernel κ ∘ₘ τ with hτ₀
  have hπm : Measurable π := hπc.measurable
  have hππ : Measurable (Prod.map π π) := hπm.prodMap hπm
  have hTD : Continuous D.orbitShift := D.continuous_orbitShift
  have hTm : Measurable D.orbitShift := hTD.measurable
  set S := Prod.map (D.orbitShift^[a]) (D.orbitShift^[b]) with hSdef
  have hSc : Continuous S := (hTD.iterate a).prodMap (hTD.iterate b)
  have hSm : Measurable S := hSc.measurable
  set SP := Prod.map (P.orbitShift^[a]) (P.orbitShift^[b]) with hSPdef
  have hsemi : Function.Semiconj π D.orbitShift P.orbitShift := hπT
  have hcommn : ∀ n z, Prod.map π π (S^[n] z) = SP^[n] (Prod.map π π z) := by
    intro n z
    ext
    · simp only [hSdef, hSPdef, Prod.map_iterate, Prod.map_fst,
        ((hsemi.iterate_right a).iterate_right n).eq]
    · simp only [hSdef, hSPdef, Prod.map_iterate, Prod.map_snd,
        ((hsemi.iterate_right b).iterate_right n).eq]
  have hfstn : ∀ n z, (S^[n] z).1 = (D.orbitShift^[a])^[n] z.1 := by
    intro n z
    simp only [hSdef, Prod.map_iterate, Prod.map_fst]
  have hsndn : ∀ n z, (S^[n] z).2 = (D.orbitShift^[b])^[n] z.2 := by
    intro n z
    simp only [hSdef, Prod.map_iterate, Prod.map_snd]
  let m : ℕ → ProbabilityMeasure (D.OrbitClosure × D.OrbitClosure) := fun N =>
    ⟨cesaroMeasure S τ₀ N, isProbabilityMeasure_cesaroMeasure hSm τ₀ N⟩
  obtain ⟨U, m₀, hU, hlim, hinv⟩ :=
    exists_ultrafilter_invariant_limit S hSc m (fun f => tendsto_cesaro_defect hSc τ₀ f)
  -- marginal bound for a generic coordinate
  have hmarg : ∀ (c : ℕ) (pr : D.OrbitClosure × D.OrbitClosure → D.OrbitClosure)
      (hprc : Continuous pr), (τ₀.map pr ≤ K • ν) →
      (∀ n z, pr (S^[n] z) = (D.orbitShift^[c])^[n] (pr z)) →
      (m₀ : Measure _).map pr ≤ K • ν := by
    intro c pr hprc hle hprn
    have hprm : Measurable pr := hprc.measurable
    refine le_smul_of_forall_lintegral_le hK fun g => ?_
    have hgm : Measurable (fun x : D.OrbitClosure => (g x : ℝ≥0∞)) :=
      measurable_coe_nnreal_ennreal.comp g.continuous.measurable
    rw [lintegral_map hgm hprm]
    set g1 : D.OrbitClosure × D.OrbitClosure →ᵇ ℝ≥0 := g.compContinuous ⟨pr, hprc⟩ with hg1
    have ht := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hlim g1
    simp only [hg1, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk] at ht
    refine le_of_tendsto ht (Eventually.of_forall fun N => ?_)
    show ∫⁻ z, (g (pr z) : ℝ≥0∞) ∂(cesaroMeasure S τ₀ N) ≤ _
    rw [lintegral_cesaroMeasure hSm τ₀ (f := fun z => (g (pr z) : ℝ≥0∞)) (hgm.comp hprm) N]
    have hterm : ∀ n, ∫⁻ z, (g (pr (S^[n] z)) : ℝ≥0∞) ∂τ₀ ≤ K * ∫⁻ x, (g x : ℝ≥0∞) ∂ν := by
      intro n
      have hTn : Measurable ((D.orbitShift^[c])^[n]) := (hTm.iterate c).iterate n
      calc ∫⁻ z, (g (pr (S^[n] z)) : ℝ≥0∞) ∂τ₀
          = ∫⁻ x, (g ((D.orbitShift^[c])^[n] x) : ℝ≥0∞) ∂(τ₀.map pr) := by
            rw [lintegral_map (f := fun x => (g ((D.orbitShift^[c])^[n] x) : ℝ≥0∞))
              (hgm.comp hTn) hprm]
            simp only [hprn]
        _ ≤ ∫⁻ x, (g ((D.orbitShift^[c])^[n] x) : ℝ≥0∞) ∂(K • ν) := lintegral_mono' hle le_rfl
        _ = K * ∫⁻ x, (g x : ℝ≥0∞) ∂ν := by
            rw [lintegral_smul_measure, smul_eq_mul, ← lintegral_map hgm hTn,
              ((hν.iterate c).iterate n).map_eq]
    calc ((N : ℝ≥0∞) + 1)⁻¹ * ∑ n ∈ Finset.range (N + 1), ∫⁻ z, (g (pr (S^[n] z)) : ℝ≥0∞) ∂τ₀
        ≤ ((N : ℝ≥0∞) + 1)⁻¹ * ∑ n ∈ Finset.range (N + 1), K * ∫⁻ x, (g x : ℝ≥0∞) ∂ν := by
          gcongr with n hn
          exact hterm n
      _ = K * ∫⁻ x, (g x : ℝ≥0∞) ∂ν := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, cesaro_inv_mul_card, one_mul]
  refine ⟨m₀, inferInstance, ⟨hSm, hinv⟩, hmarg a Prod.fst continuous_fst hm1 hfstn,
    hmarg b Prod.snd continuous_snd hm2 hsndn, ?_⟩
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  rw [integral_map hππ.aemeasurable g.continuous.aestronglyMeasurable]
  set g1 : D.OrbitClosure × D.OrbitClosure →ᵇ ℝ :=
    g.compContinuous ⟨Prod.map π π, hπc.prodMap hπc⟩ with hg1
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim g1
  simp only [hg1, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk] at ht
  refine tendsto_nhds_unique (ht.mono_left le_rfl) (tendsto_const_nhds.congr fun N => ?_)
  show ∫ w, g w ∂τ = ∫ z, g (Prod.map π π z) ∂(cesaroMeasure S τ₀ N)
  have hcn := integral_cesaroMeasure hSm τ₀ g1 N
  simp only [hg1, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk] at hcn
  rw [hcn]
  have hterm : ∀ n, ∫ z, g (Prod.map π π (S^[n] z)) ∂τ₀ = ∫ w, g w ∂τ := by
    intro n
    have hSPn : MeasurePreserving (SP^[n]) τ τ := hτ.iterate n
    calc ∫ z, g (Prod.map π π (S^[n] z)) ∂τ₀ = ∫ z, g (SP^[n] (Prod.map π π z)) ∂τ₀ := by
          simp only [hcommn]
      _ = ∫ w, g (SP^[n] w) ∂(τ₀.map (Prod.map π π)) := by
          exact (integral_map hππ.aemeasurable (f := fun w => g (SP^[n] w))
            (g.continuous.measurable.comp hSPn.measurable).aestronglyMeasurable).symm
      _ = ∫ w, g w ∂τ := by
          rw [hproj, ← integral_map hSPn.measurable.aemeasurable
            g.continuous.aestronglyMeasurable, hSPn.map_eq]
  rw [Finset.sum_congr rfl fun n _ => hterm n, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  field_simp

end

end GelfondSarnak.Morphic
