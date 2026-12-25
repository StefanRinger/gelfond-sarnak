import GelfondSarnak.MorphicSystems.UniqueErgodicModels.EmpiricalLimits
import GelfondSarnak.MorphicSystems.UniqueErgodicModels.Isomorphism
import GelfondSarnak.MorphicSystems.UniqueErgodicModels.BlockSequences
import Mathlib.Topology.Metrizable.Urysohn

/-!
# The implication P2 ⇒ P3

arXiv:1704.03506, Main Theorem, second implication, used for `cor:momo-models`: if `(Z, κ, R)`
has property P2 relative to `u`, then every uniquely ergodic model `(Y, S)` of it has the strong
MOMO property (`propertyP3_of_propertyP2`).

Given blocks `[b_k, b_{k+1})`, points `y_k ∈ Y` and `f ∈ C(Y)`, choose `e_k ∈ {1, -1, i, -i}` such
that `e_k` times the `k`-th block sum has real part at least half its modulus. The sequence
`x_n = (S^{n - b_k} y_k, e_k)`, `b_k ≤ n < b_{k+1}`, is a point of the full shift over
`Y × {1, -1, i, -i}`. Every quasi-generic measure of `x` is carried by the sequences
`(S^n y, e)_n`, because the block starts have density zero; by invariance and unique ergodicity it
is a convex combination of the four images of the invariant measure `ν` of `Y` under
`y ↦ (S^n y, e)_n`, each of which gives a copy of `(Y, ν, S)`. Property P2 for `x` and the function
`v ↦ e(v_0) f(y(v_0))` gives the convergence of the block sums.
-/

set_option autoImplicit false

namespace GelfondSarnak.UniqueErgodicModels

open Filter Topology MeasureTheory TopologicalSpace
open scoped BigOperators ENNReal

/-- The fourth roots of unity `1, -1, i, -i`, indexed by `Fin 4`. -/
noncomputable def fourthRoot : Fin 4 → ℂ := ![1, -1, Complex.I, -Complex.I]

/-- Some fourth root of unity turns a complex number into one whose real part is at least half
its modulus. -/
theorem exists_fourthRoot_re (z : ℂ) : ∃ a : Fin 4, ‖z‖ ≤ 2 * (fourthRoot a * z).re := by
  have hz := Complex.norm_le_abs_re_add_abs_im z
  rcases le_total |z.im| |z.re| with h | h
  · rcases abs_cases z.re with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact ⟨0, by simp [fourthRoot]; linarith⟩
    · exact ⟨1, by simp [fourthRoot]; linarith⟩
  · rcases abs_cases z.im with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact ⟨3, by simp [fourthRoot]; linarith⟩
    · exact ⟨2, by simp [fourthRoot]; linarith⟩

section Shift

variable {W : Type*}

/-- The left shift on one-sided sequences. -/
def sequenceShift (v : ℕ → W) : ℕ → W := fun n => v (n + 1)

theorem iterate_sequenceShift (v : ℕ → W) (m : ℕ) :
    sequenceShift^[m] v = fun n => v (n + m) := by
  induction m generalizing v with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih]
    funext n
    show v (n + m + 1) = v (n + (m + 1))
    rw [add_assoc]

theorem continuous_sequenceShift [TopologicalSpace W] :
    Continuous (sequenceShift : (ℕ → W) → ℕ → W) :=
  continuous_pi fun n => continuous_apply (n + 1)

/-- The orbit sequence `(Q^n w)_n` of a point under a self-map. -/
def orbitSequence (Q : W → W) (w : W) : ℕ → W := fun n => Q^[n] w

theorem continuous_orbitSequence [TopologicalSpace W] {Q : W → W} (hQ : Continuous Q) :
    Continuous (orbitSequence Q) :=
  continuous_pi fun n => hQ.iterate n

variable [TopologicalSpace W] [CompactSpace W] [MetrizableSpace W] [MeasurableSpace W]
  [BorelSpace W]

/-- Let `x` be a sequence in `W` with `x_{n+1} = Q x_n` outside the times `n` with
`n + 1 ∈ {b_0, b_1, …}`, where the gaps of `b` tend to infinity. Then every measure for which `x` is
quasi-generic under the shift is carried by the orbit sequences of `Q`. -/
theorem ae_eq_orbitSequence {Q : W → W} (hQ : Continuous Q) {b : ℕ → ℕ} (hb0 : b 0 = 0)
    (hb : StrictMono b) (hgap : Tendsto (fun k => b (k + 1) - b k) atTop atTop) {x : ℕ → W}
    (hx : ∀ n, n + 1 ∉ Set.range b → x (n + 1) = Q (x n)) {μ : Measure (ℕ → W)}
    (hμ : QuasiGeneric sequenceShift x μ) : ∀ᵐ v ∂μ, v = orbitSequence Q (v 0) := by
  classical
  have hinv := hμ.measurePreserving continuous_sequenceShift
  obtain ⟨hprob, N, hN, hlim⟩ := hμ
  let := metrizableSpaceMetric W
  -- the defect `min(1, dist(v_1, Q v_0))`
  let h : C(ℕ → W, ℝ) := ⟨fun v => min 1 (dist (v 1) (Q (v 0))), by fun_prop⟩
  have h0 : ∀ v, 0 ≤ h v := fun v => le_min zero_le_one dist_nonneg
  have h1 : ∀ v, h v ≤ 1 := fun v => min_le_left _ _
  have hint : ∫ v, h v ∂μ = 0 := by
    refine tendsto_nhds_unique (hlim h) ?_
    have hsmall := (tendsto_blockIndex_div hb0 hgap).comp hN
    refine squeeze_zero (fun i => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun n _ => h0 _)) (fun i => ?_) hsmall
    show ((N i : ℕ) : ℝ)⁻¹ * _ ≤ (blockIndex b (N i) : ℝ) / N i
    rw [inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    refine le_trans ?_ (Nat.cast_le.mpr (card_succ_mem_range_le hb hb0 (N i)))
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    push_cast
    refine Finset.sum_le_sum fun n _ => ?_
    split_ifs with hn
    · exact h1 _
    · have : dist ((sequenceShift^[n] x) 1) (Q ((sequenceShift^[n] x) 0)) = 0 := by
        rw [iterate_sequenceShift]
        show dist (x (1 + n)) (Q (x (0 + n))) = 0
        rw [add_comm 1 n, zero_add, hx n hn, dist_self]
      show min 1 (dist ((sequenceShift^[n] x) 1) (Q ((sequenceShift^[n] x) 0))) ≤ 0
      rw [this]
      exact min_le_right _ _
  have hae : ∀ᵐ v ∂μ, v 1 = Q (v 0) := by
    have hz := (integral_eq_zero_iff_of_nonneg (μ := μ) (fun v => h0 v)
      (Integrable.of_bound h.continuous.aestronglyMeasurable 1
        (Eventually.of_forall fun v => by rw [Real.norm_of_nonneg (h0 v)]; exact h1 v))).mp hint
    filter_upwards [hz] with v hv
    have hv' : min 1 (dist (v 1) (Q (v 0))) = 0 := hv
    rcases min_choice 1 (dist (v 1) (Q (v 0))) with h2 | h2
    · rw [h2] at hv'
      exact absurd hv' one_ne_zero
    · rw [h2] at hv'
      exact dist_eq_zero.mp hv'
  have hall : ∀ᵐ v ∂μ, ∀ n : ℕ, v (n + 1) = Q (v n) := by
    refine ae_all_iff.mpr fun n => ?_
    filter_upwards [(hinv.iterate n).quasiMeasurePreserving.ae hae] with v hv
    rw [iterate_sequenceShift] at hv
    simpa [add_comm] using hv
  filter_upwards [hall] with v hv
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    show v (n + 1) = Q^[n + 1] (v 0)
    rw [hv n, Function.iterate_succ_apply']
    exact congrArg Q ih

end Shift

/-! ### Invariant measures of `S × id` on `Y × Fin 4` -/

section Product

variable {Y : Type*} [MeasurableSpace Y] {S : Y → Y} {ν : Measure Y}

/-- A finite invariant measure of a uniquely ergodic system is a multiple of the invariant
probability measure. -/
theorem UniquelyErgodic.eq_smul (hν : UniquelyErgodic S ν) {m : Measure Y} [IsFiniteMeasure m]
    (hm : MeasurePreserving S m m) : m = m Set.univ • ν := by
  by_cases h0 : m Set.univ = 0
  · rw [h0, zero_smul]
    exact Measure.measure_univ_eq_zero.mp h0
  · have hfin : m Set.univ ≠ ∞ := measure_ne_top _ _
    have hprob : IsProbabilityMeasure ((m Set.univ)⁻¹ • m) :=
      ⟨by rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 hfin]⟩
    have hinv : MeasurePreserving S ((m Set.univ)⁻¹ • m) ((m Set.univ)⁻¹ • m) :=
      ⟨hm.measurable, by rw [Measure.map_smul _ hm.measurable.aemeasurable, hm.map_eq]⟩
    have := hν.2.2 _ hprob hinv
    calc m = m Set.univ • ((m Set.univ)⁻¹ • m) := by
          rw [smul_smul, ENNReal.mul_inv_cancel h0 hfin, one_smul]
      _ = m Set.univ • ν := by rw [this]

/-- An `S × id`-invariant probability measure on `Y × Fin 4` is a convex combination of the
measures `ν × δ_a`. -/
theorem UniquelyErgodic.eq_sum_prod (hν : UniquelyErgodic S ν) {m : Measure (Y × Fin 4)}
    [IsProbabilityMeasure m]
    (hm : MeasurePreserving (fun p : Y × Fin 4 => (S p.1, p.2)) m m) :
    ∃ c : Fin 4 → ℝ≥0∞, ∑ a, c a = 1 ∧ m = ∑ a, c a • ν.map fun y => (y, a) := by
  have hSm : Measurable S := hν.2.1.measurable
  have hinj : ∀ a : Fin 4, Measurable fun y : Y => (y, a) := fun a => measurable_prodMk_right
  let P : Fin 4 → Set (Y × Fin 4) := fun a => Prod.snd ⁻¹' {a}
  have hP : ∀ a, MeasurableSet (P a) := fun a => measurable_snd (measurableSet_singleton a)
  let ma : Fin 4 → Measure Y := fun a => (m.restrict (P a)).map Prod.fst
  have hma : ∀ a {E : Set Y}, MeasurableSet E → ma a E = m (Prod.fst ⁻¹' E ∩ P a) := by
    intro a E hE
    rw [Measure.map_apply measurable_fst hE, Measure.restrict_apply (measurable_fst hE)]
  have hinv : ∀ a, MeasurePreserving S (ma a) (ma a) := by
    intro a
    refine ⟨hSm, Measure.ext fun E hE => ?_⟩
    rw [Measure.map_apply hSm hE, hma a (hSm hE), hma a hE]
    exact hm.measure_preimage ((measurable_fst hE).inter (hP a)).nullMeasurableSet
  have hdecomp : ∀ F : Set (Y × Fin 4), MeasurableSet F → m F = ∑ a, m (F ∩ P a) := by
    intro F hF
    have hU : F = ⋃ a, F ∩ P a := by
      ext p
      simp [P]
    conv_lhs => rw [hU]
    rw [measure_iUnion (fun a a' haa' => ?_) fun a => hF.inter (hP a), tsum_fintype]
    refine Set.disjoint_left.mpr fun p hp hp' => haa' ?_
    exact (show p.2 = a from hp.2).symm.trans hp'.2
  refine ⟨fun a => ma a Set.univ, ?_, Measure.ext fun F hF => ?_⟩
  · rw [← measure_univ (μ := m), hdecomp Set.univ MeasurableSet.univ]
    refine Finset.sum_congr rfl fun a _ => ?_
    show ma a Set.univ = _
    rw [hma a MeasurableSet.univ, Set.preimage_univ]
  · rw [hdecomp F hF, Measure.finsetSum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hfin : IsFiniteMeasure (ma a) := inferInstance
    rw [Measure.smul_apply, Measure.map_apply (hinj a) hF, ← Measure.smul_apply,
      ← hν.eq_smul (hinv a), hma a (hinj a hF)]
    congr 1
    ext ⟨y, a'⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, P]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2 ▸ h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2 ▸ h1, h2⟩

end Product

/-! ### The proof of P2 ⇒ P3 -/

/-- P2 ⇒ P3 (arXiv:1704.03506, Main Theorem). -/
theorem propertyP3_of_propertyP2.{v, w} {Z : Type w} [MeasurableSpace Z] {κ : Measure Z}
    {R : Z → Z} {u : ℕ → ℂ} (h : PropertyP2.{v} κ R u) : PropertyP3.{v} κ R u := by
  intro Y _ _ _ _ _ S ν hS hν hiso b hb0 hb hgap y f
  have hνprob : IsProbabilityMeasure ν := hν.1
  -- the block sums and the fourth roots of unity
  let c : ℕ → ℂ := fun k => ∑ n ∈ Finset.Ico (b k) (b (k + 1)), f (S^[n - b k] (y k)) * u n
  choose e he using fun k => exists_fourthRoot_re (c k)
  let Q : Y × Fin 4 → Y × Fin 4 := fun p => (S p.1, p.2)
  have hQ : Continuous Q := (hS.comp continuous_fst).prodMk continuous_snd
  -- the point of the sequence space
  let x : ℕ → Y × Fin 4 := fun n =>
    (S^[n - b (blockIndex b n)] (y (blockIndex b n)), e (blockIndex b n))
  have hxblock : ∀ k n, b k ≤ n → n < b (k + 1) → x n = (S^[n - b k] (y k), e k) := by
    intro k n h1 h2
    simp only [x, blockIndex_eq hb h1 h2]
  have hxstep : ∀ n, n + 1 ∉ Set.range b → x (n + 1) = Q (x n) := by
    intro n hn
    have h1 : b (blockIndex b n) ≤ n := apply_blockIndex_le (hb0.le.trans (Nat.zero_le n))
    have h2 : n + 1 < b (blockIndex b n + 1) :=
      lt_of_le_of_ne (lt_apply_blockIndex_succ hb n) fun h => hn ⟨_, h.symm⟩
    rw [hxblock _ n h1 (Nat.lt_of_succ_lt h2), hxblock _ (n + 1) (h1.trans (Nat.le_succ n)) h2]
    show _ = (S _, _)
    rw [← Function.iterate_succ_apply' S, Nat.succ_sub h1]
  -- the four copies of `(Y, ν, S)` in the sequence space
  let Φ : Fin 4 → Y → ℕ → Y × Fin 4 := fun a z => orbitSequence Q (z, a)
  have hΦ : ∀ a, Continuous (Φ a) := fun a =>
    (continuous_orbitSequence hQ).comp (continuous_id.prodMk continuous_const)
  have hΦS : ∀ a z, sequenceShift (Φ a z) = Φ a (S z) := by
    intro a z
    funext n
    exact Function.iterate_succ_apply Q n (z, a)
  let ρ : Fin 4 → Measure (ℕ → Y × Fin 4) := fun a => ν.map (Φ a)
  have hproj : Measurable fun v : ℕ → Y × Fin 4 => (v 0).1 :=
    measurable_fst.comp (measurable_pi_apply 0)
  have hρ : ∀ a, IsProbabilityMeasure (ρ a) ∧ MeasurePreserving sequenceShift (ρ a) (ρ a) ∧
      MeasurablyIsomorphic (ρ a) sequenceShift κ R := by
    intro a
    have hmap : ρ a = ν.map (Φ a) := rfl
    refine ⟨(Measure.isProbabilityMeasure_map_iff (hΦ a).aemeasurable).mpr hνprob,
      ⟨continuous_sequenceShift.measurable, ?_⟩, MeasurablyIsomorphic.trans ?_ hiso⟩
    · rw [hmap, Measure.map_map continuous_sequenceShift.measurable (hΦ a).measurable]
      have : sequenceShift ∘ Φ a = Φ a ∘ S := funext fun z => hΦS a z
      rw [this, ← Measure.map_map (hΦ a).measurable hS.measurable, hν.2.1.map_eq]
    · have hclosed : ∀ {p q : (ℕ → Y × Fin 4) → ℕ → Y × Fin 4}, Continuous p → Continuous q →
          (∀ z, p (Φ a z) = q (Φ a z)) → ∀ᵐ v ∂(ρ a), p v = q v := by
        intro p q hp hq hpq
        rw [hmap, ae_map_iff (hΦ a).aemeasurable (isClosed_eq hp hq).measurableSet]
        exact Eventually.of_forall hpq
      have hproj' : Continuous fun v : ℕ → Y × Fin 4 => (v 0).1 :=
        continuous_fst.comp (continuous_apply 0)
      refine ⟨fun v => (v 0).1, Φ a, ⟨hproj, ?_⟩, ⟨(hΦ a).measurable, rfl⟩,
        hclosed ((hΦ a).comp hproj') continuous_id fun z => rfl,
        Eventually.of_forall fun z => rfl, ?_⟩
      · rw [hmap, Measure.map_map hproj (hΦ a).measurable]
        exact Measure.map_id
      · have hmeas : MeasurableSet {v : ℕ → Y × Fin 4 | (sequenceShift v 0).1 = S (v 0).1} :=
          (isClosed_eq (hproj'.comp continuous_sequenceShift) (hS.comp hproj')).measurableSet
        rw [hmap]
        refine (ae_map_iff (hΦ a).aemeasurable hmeas).mpr ?_
        exact Eventually.of_forall fun z => rfl
  -- every quasi-generic measure of `x` is a convex combination of the four copies
  have hhull : ∀ μ : Measure (ℕ → Y × Fin 4), QuasiGeneric sequenceShift x μ →
      μ ∈ finiteConvexHull ρ := by
    intro μ hμ
    have hinv := hμ.measurePreserving continuous_sequenceShift
    have hae := ae_eq_orbitSequence hQ hb0 hb hgap hxstep hμ
    have hμprob : IsProbabilityMeasure μ := hμ.1
    have hev : Measurable fun v : ℕ → Y × Fin 4 => v 0 := measurable_pi_apply 0
    have hmprob : IsProbabilityMeasure (μ.map fun v => v 0) :=
      (Measure.isProbabilityMeasure_map_iff hev.aemeasurable).mpr hμprob
    have hminv : MeasurePreserving Q (μ.map fun v => v 0) (μ.map fun v => v 0) := by
      refine ⟨hQ.measurable, ?_⟩
      rw [Measure.map_map hQ.measurable hev]
      calc μ.map (Q ∘ fun v => v 0) = μ.map ((fun v => v 0) ∘ sequenceShift) := by
            refine Measure.map_congr (hae.mono fun v hv => ?_)
            show Q (v 0) = v 1
            exact (congrFun hv 1).symm
        _ = (μ.map sequenceShift).map fun v => v 0 :=
            (Measure.map_map hev continuous_sequenceShift.measurable).symm
        _ = μ.map fun v => v 0 := by rw [hinv.map_eq]
    obtain ⟨w, hw1, hw⟩ := hν.eq_sum_prod hminv
    refine ⟨w, hw1, ?_⟩
    have horb : Measurable (orbitSequence Q) := (continuous_orbitSequence hQ).measurable
    calc μ = μ.map (orbitSequence Q ∘ fun v => v 0) := by
          conv_lhs => rw [← Measure.map_id (μ := μ)]
          exact Measure.map_congr hae
      _ = (μ.map fun v => v 0).map (orbitSequence Q) := (Measure.map_map horb hev).symm
      _ = ∑ a, w a • ρ a := by
          rw [hw, ← Measure.mapₗ_apply_of_measurable horb, map_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [map_smul, Measure.mapₗ_apply_of_measurable horb,
            Measure.map_map horb measurable_prodMk_right]
          rfl
  -- property P2 for `x` and the function `v ↦ e(v_0) f(y(v_0))`
  let F : C(ℕ → Y × Fin 4, ℂ) := ⟨fun v => fourthRoot (v 0).2 * f (v 0).1,
    ((continuous_of_discreteTopology (f := fourthRoot)).comp
      (continuous_snd.comp (continuous_apply 0))).mul
      (f.continuous.comp (continuous_fst.comp (continuous_apply 0)))⟩
  have hP2 := (h (ℕ → Y × Fin 4) sequenceShift continuous_sequenceShift x 4 ρ hρ hhull F).comp
    hb.tendsto_atTop
  have hsum : ∀ K, ∑ n ∈ Finset.range (b K), F (sequenceShift^[n] x) * u n =
      ∑ k ∈ Finset.range K, fourthRoot (e k) * c k := by
    intro K
    rw [sum_range_blocks hb.monotone hb0]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Ico] at hn
    have : (sequenceShift^[n] x) 0 = (S^[n - b k] (y k), e k) := by
      rw [iterate_sequenceShift]
      show x (0 + n) = _
      rw [zero_add]
      exact hxblock k n hn.1 hn.2
    show fourthRoot ((sequenceShift^[n] x) 0).2 * f ((sequenceShift^[n] x) 0).1 * u n = _
    rw [this]
    ring
  have hlim : Tendsto (fun K : ℕ => 2 * ‖((b K : ℕ) : ℂ)⁻¹ *
      ∑ n ∈ Finset.range (b K), F (sequenceShift^[n] x) * u n‖) atTop (𝓝 0) := by
    simpa using (hP2.norm).const_mul 2
  refine squeeze_zero (fun K => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun k _ => norm_nonneg _)) (fun K => ?_) hlim
  rw [hsum K, norm_mul, norm_inv, Complex.norm_natCast, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∑ k ∈ Finset.range K, ‖c k‖ ≤ ∑ k ∈ Finset.range K, 2 * (fourthRoot (e k) * c k).re :=
        Finset.sum_le_sum fun k _ => he k
    _ = 2 * (∑ k ∈ Finset.range K, fourthRoot (e k) * c k).re := by
        rw [Complex.re_sum, Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by norm_num)

end GelfondSarnak.UniqueErgodicModels
