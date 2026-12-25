import GelfondSarnak.MorphicSystems.UniqueErgodicModels.Defs
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.UrysohnsLemma

/-!
# Weak limits of empirical measures

For a continuous self-map `T` of a compact metrizable space and a point `x`:

* every sequence `N_i → ∞` has a subsequence along which the empirical measures
  `N⁻¹ ∑_{n < N} δ_{T^n x}` converge weakly (`exists_subseq_empirical_limit`), and the limit is a
  measure for which `x` is quasi-generic;
* quasi-generic measures are `T`-invariant (`QuasiGeneric.measurePreserving`);
* if every quasi-generic measure of `x` gives mass at most `δ < ε` to a closed set `F`, then the
  orbit of `x` visits `F` with upper density at most `ε` (`eventually_card_visits_le`).

These are the facts on quasi-generic points used in the proofs of P1 ⇒ P2 and P2 ⇒ P3 for
`cor:momo-models`.
-/

set_option autoImplicit false

namespace GelfondSarnak.UniqueErgodicModels

open Filter Topology MeasureTheory TopologicalSpace
open scoped BigOperators ENNReal BoundedContinuousFunction

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- The empirical measure `N⁻¹ ∑_{n < N} δ_{T^n x}`. -/
noncomputable def empiricalMeasure (T : X → X) (x : X) (N : ℕ) : Measure X :=
  (N : ℝ≥0∞)⁻¹ • ∑ n ∈ Finset.range N, Measure.dirac (T^[n] x)

omit [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [BorelSpace X] in
theorem isProbabilityMeasure_empiricalMeasure (T : X → X) (x : X) {N : ℕ} (hN : N ≠ 0) :
    IsProbabilityMeasure (empiricalMeasure T x N) := by
  refine ⟨?_⟩
  simp only [empiricalMeasure, Measure.smul_apply, Measure.finsetSum_apply, measure_univ,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hN) (ENNReal.natCast_ne_top N)

omit [CompactSpace X] in
theorem integral_empiricalMeasure (T : X → X) (x : X) (N : ℕ) {h : X → ℝ}
    (hh : Continuous h) :
    ∫ y, h y ∂(empiricalMeasure T x N) = (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, h (T^[n] x) := by
  rw [empiricalMeasure, integral_smul_measure,
    integral_finsetSum_measure fun n _ => integrable_dirac (by simp)]
  simp [integral_dirac' _ _ hh.stronglyMeasurable]

/-- Weak compactness: along a subsequence of any sequence `N_i → ∞` the empirical measures of an
orbit converge weakly to a probability measure. -/
theorem exists_subseq_empirical_limit (T : X → X) (x : X) {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) :
    ∃ (φ : ℕ → ℕ) (μ : Measure X), StrictMono φ ∧ IsProbabilityMeasure μ ∧ ∀ h : C(X, ℝ),
      Tendsto (fun i => (N (φ i) : ℝ)⁻¹ * ∑ n ∈ Finset.range (N (φ i)), h (T^[n] x)) atTop
        (𝓝 (∫ y, h y ∂μ)) := by
  have hex : ∀ i, ∃ p : ProbabilityMeasure X, N i ≠ 0 →
      (p : Measure X) = empiricalMeasure T x (N i) := by
    intro i
    by_cases hi : N i = 0
    · exact ⟨⟨Measure.dirac x, inferInstance⟩, fun h => absurd hi h⟩
    · exact ⟨⟨empiricalMeasure T x (N i), isProbabilityMeasure_empiricalMeasure T x hi⟩,
        fun _ => rfl⟩
  choose p hp using hex
  obtain ⟨μ, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq p
  refine ⟨φ, (μ : Measure X), hφ, inferInstance, fun h => ?_⟩
  have hint := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim
    (BoundedContinuousFunction.mkOfCompact h)
  refine (hint.congr' ?_)
  have hpos : ∀ᶠ i in atTop, 1 ≤ N (φ i) :=
    (hN.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop 1)
  filter_upwards [hpos] with i hi
  simp only [Function.comp_apply, hp (φ i) (by omega),
    BoundedContinuousFunction.mkOfCompact_apply]
  exact integral_empiricalMeasure T x _ h.continuous

omit [CompactSpace X] in
/-- Quasi-generic measures of a point are invariant. -/
theorem QuasiGeneric.measurePreserving {T : X → X} (hT : Continuous T) {x : X} {μ : Measure X}
    (h : QuasiGeneric T x μ) : MeasurePreserving T μ μ := by
  obtain ⟨hμ, N, hN, hlim⟩ := h
  refine ⟨hT.measurable, ?_⟩
  have : IsProbabilityMeasure (μ.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr hμ
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_map hT.aemeasurable f.continuous.aestronglyMeasurable]
  let g : C(X, ℝ) := f.toContinuousMap
  have h1 := hlim (g.comp ⟨T, hT⟩)
  have h2 := hlim g
  have hdiff : Tendsto (fun i => (N i : ℝ)⁻¹ * ∑ n ∈ Finset.range (N i), g (T (T^[n] x)) -
      (N i : ℝ)⁻¹ * ∑ n ∈ Finset.range (N i), g (T^[n] x)) atTop (𝓝 0) := by
    have hbound : ∀ i, |(N i : ℝ)⁻¹ * ∑ n ∈ Finset.range (N i), g (T (T^[n] x)) -
        (N i : ℝ)⁻¹ * ∑ n ∈ Finset.range (N i), g (T^[n] x)| ≤ (N i : ℝ)⁻¹ * (2 * ‖f‖) := by
      intro i
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      have e : ∑ n ∈ Finset.range (N i), (g (T (T^[n] x)) - g (T^[n] x)) =
          g (T^[N i] x) - g x := by
        have := Finset.sum_range_sub (fun n => g (T^[n] x)) (N i)
        simp only [Function.iterate_succ_apply', Function.iterate_zero, id] at this
        exact this
      rw [e, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N i : ℝ)⁻¹)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have a1 : |g (T^[N i] x)| ≤ ‖f‖ := f.norm_coe_le_norm _
      have a2 : |g x| ≤ ‖f‖ := f.norm_coe_le_norm _
      calc |g (T^[N i] x) - g x| ≤ |g (T^[N i] x)| + |g x| := abs_sub _ _
        _ ≤ 2 * ‖f‖ := by linarith
    refine squeeze_zero_norm hbound ?_
    have : Tendsto (fun i => (N i : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
    simpa using this.mul_const (2 * ‖f‖)
  have h3 := h1.sub h2
  have := tendsto_nhds_unique h3 hdiff
  have e : ∫ y, (g.comp ⟨T, hT⟩) y ∂μ = ∫ y, g y ∂μ := by linarith
  exact e

omit [CompactSpace X] in
/-- A closed set of small mass has a continuous majorant of its indicator with small integral. -/
theorem exists_continuous_majorant {μ : Measure X} [IsProbabilityMeasure μ] {F : Set X}
    (hF : IsClosed F) {ε : ℝ} (hμ : μ F < ENNReal.ofReal ε) :
    ∃ h : C(X, ℝ), (∀ y, 0 ≤ h y) ∧ (∀ y ∈ F, h y = 1) ∧ ∫ y, h y ∂μ < ε := by
  let := metrizableSpaceMetric X
  obtain ⟨V, hFV, hV, hVμ⟩ := F.exists_isOpen_lt_of_lt _ hμ
  obtain ⟨h, h0, h1, hI⟩ := exists_continuous_zero_one_of_isClosed hV.isClosed_compl hF
    (Set.disjoint_left.mpr fun y hy hyF => hy (hFV hyF))
  refine ⟨h, fun y => (hI y).1, fun y hy => h1 hy, ?_⟩
  have hle : ∫ y, h y ∂μ ≤ ∫ y, V.indicator (fun _ => (1 : ℝ)) y ∂μ := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun y => (hI y).1)
      ((integrable_const _).indicator hV.measurableSet) (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ V
    · simpa [hy] using (hI y).2
    · simpa [hy] using (h0 hy).le
  refine hle.trans_lt ?_
  rw [integral_indicator_const _ hV.measurableSet, smul_eq_mul, mul_one, Measure.real]
  exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top μ V)).mp hVμ

/-- If all quasi-generic measures of `x` give mass less than `ε` to the closed set `F`, then for
all large `N` at most `ε N` of the times `n < N` satisfy `T^n x ∈ F`. -/
theorem eventually_card_visits_le (T : X → X) (x : X) {F : Set X}
    [DecidablePred fun n => T^[n] x ∈ F] (hF : IsClosed F) {ε : ℝ}
    (hμ : ∀ μ : Measure X, QuasiGeneric T x μ → μ F < ENNReal.ofReal ε) :
    ∀ᶠ N : ℕ in atTop,
      (((Finset.range N).filter fun n => T^[n] x ∈ F).card : ℝ) ≤ ε * N := by
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  obtain ⟨φ₀, hφ₀, hbad⟩ := extraction_of_frequently_atTop hcon
  obtain ⟨φ, μ, hφ, hprob, hlim⟩ := exists_subseq_empirical_limit T x hφ₀.tendsto_atTop
  have hq : QuasiGeneric T x μ :=
    ⟨hprob, fun i => φ₀ (φ i), hφ₀.tendsto_atTop.comp hφ.tendsto_atTop, hlim⟩
  obtain ⟨h, h0, h1, hint⟩ := exists_continuous_majorant hF (hμ μ hq)
  refine absurd (ge_of_tendsto (hlim h) (eventually_atTop.mpr ⟨1, fun i hi => ?_⟩))
    (not_le.mpr hint)
  set N := φ₀ (φ i) with hNdef
  have hNpos : (0 : ℝ) < N := by
    have : i ≤ φ₀ (φ i) := (hφ.id_le i).trans (hφ₀.id_le _)
    exact_mod_cast (by omega : 0 < N)
  have hb : ε * N < (((Finset.range N).filter fun n => T^[n] x ∈ F).card : ℝ) :=
    not_le.mp (hbad (φ i))
  have hsum : (((Finset.range N).filter fun n => T^[n] x ∈ F).card : ℝ) ≤
      ∑ n ∈ Finset.range N, h (T^[n] x) := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    push_cast
    refine Finset.sum_le_sum fun n _ => ?_
    split_ifs with hn
    · exact (h1 _ hn).ge
    · exact h0 _
  rw [inv_mul_eq_div, le_div_iff₀ hNpos]
  exact (hb.trans_le hsum).le

end GelfondSarnak.UniqueErgodicModels
