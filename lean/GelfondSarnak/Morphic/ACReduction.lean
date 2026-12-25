import GelfondSarnak.Morphic.TransferStatements
import GelfondSarnak.Morphic.Invariance
import GelfondSarnak.Morphic.Support
import GelfondSarnak.Morphic.ProofInputs
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# `d:ac-transfer` from `d:spectral-transport` and the invariant model

The reduction of `d:ac-transfer` to the invariant model: extraction of `ρ` and `c`,
invariance of `ν`, the domination `ξ_X ≤ c⁻¹ ρ ≤ (D/c) ν`
(`d:empirical-domination`), and the limit `m → ∞` of the truncations
`F 1_{r ≥ 1/m}`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace BoundedContinuousFunction ENNReal
  NNReal

/-! ### Domination of measures by integrals of bounded continuous functions -/

/-- If `∫⁻ g dμ ≤ K ∫⁻ g dμ'` for every bounded continuous `g ≥ 0`, then `μ ≤ K μ'`. -/
theorem le_smul_of_forall_lintegral_le {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ μ' : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure μ'] {K : ℝ≥0∞} (hK : K ≠ ∞)
    (h : ∀ g : X →ᵇ ℝ≥0, ∫⁻ x, g x ∂μ ≤ K * ∫⁻ x, g x ∂μ') : μ ≤ K • μ' := by
  have hclosed : ∀ F : Set X, IsClosed F → μ F ≤ K * μ' F := by
    intro F hF
    have h1 := HasOuterApproxClosed.tendsto_lintegral_apprSeq hF μ
    have h2 := HasOuterApproxClosed.tendsto_lintegral_apprSeq hF μ'
    exact le_of_tendsto_of_tendsto' h1 (ENNReal.Tendsto.const_mul h2 (Or.inr hK))
      fun n => h _
  rw [Measure.le_iff]
  intro A hA
  rw [hA.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top μ A), Measure.smul_apply,
    smul_eq_mul]
  refine iSup₂_le fun F hFA => iSup_le fun hF => (hclosed F hF).trans ?_
  exact mul_le_mul_right (measure_mono hFA) K

/-! ### The averaged measure -/

variable {P : MorphicPresentation}

theorem MorphicPresentation.sysStep_add (P : MorphicPresentation) (a b : ℕ) (p : P.SysPoint) :
    P.sysStep (a + b) p = P.sysStep a (P.sysStep b p) := by
  simp only [MorphicPresentation.sysStep, Function.iterate_add_apply]

theorem MorphicPresentation.sysStep_zero (P : MorphicPresentation) : P.sysStep 0 = id := by
  funext p
  simp [MorphicPresentation.sysStep]

theorem map_smul_finsetSum {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {f : X → Y}
    (hf : Measurable f) (c : ℝ≥0∞) (s : Finset ℕ) (μ : ℕ → Measure X) :
    (c • ∑ r ∈ s, μ r).map f = c • ∑ r ∈ s, (μ r).map f := by
  ext A hA
  simp [Measure.map_apply hf hA, Measure.coe_finsetSum, Finset.sum_apply]

theorem averagedMeasure_univ {D : ℕ} (hD : 1 ≤ D) (ρ : Measure P.SysPoint)
    [IsProbabilityMeasure ρ] : averagedMeasure D ρ Set.univ = 1 := by
  simp only [averagedMeasure, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    smul_eq_mul]
  have : ∀ r ∈ Finset.range D, ρ.map (P.sysStep r) Set.univ = 1 := fun r _ => by
    rw [Measure.map_apply (P.measurable_sysStep r) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (by omega : D ≠ 0)) (ENNReal.natCast_ne_top D)

theorem isProbabilityMeasure_averagedMeasure {D : ℕ} (hD : 1 ≤ D) (ρ : Measure P.SysPoint)
    [IsProbabilityMeasure ρ] : IsProbabilityMeasure (averagedMeasure D ρ) :=
  ⟨averagedMeasure_univ hD ρ⟩

/-- `ν = D⁻¹ ∑_{r<D} T^r_* ρ` is `T`-invariant when `ρ` is `T^D`-invariant. -/
theorem averagedMeasure_invariant {D : ℕ} (hD : 1 ≤ D) {ρ : Measure P.SysPoint}
    (hρ : MeasurePreserving (P.sysStep D) ρ ρ) :
    MeasurePreserving (P.sysStep 1) (averagedMeasure D ρ) (averagedMeasure D ρ) := by
  refine ⟨P.measurable_sysStep 1, ?_⟩
  unfold averagedMeasure
  rw [map_smul_finsetSum (P.measurable_sysStep 1)]
  congr 1
  have h1 : ∀ r, (ρ.map (P.sysStep r)).map (P.sysStep 1) = ρ.map (P.sysStep (r + 1)) := by
    intro r
    rw [Measure.map_map (P.measurable_sysStep 1) (P.measurable_sysStep r)]
    congr 1
    funext p
    rw [Function.comp_apply, add_comm, MorphicPresentation.sysStep_add]
  simp_rw [h1]
  obtain ⟨k, rfl⟩ : ∃ k, D = k + 1 := ⟨D - 1, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun r => ρ.map (P.sysStep r)),
    hρ.map_eq, MorphicPresentation.sysStep_zero, Measure.map_id]

theorem absolutelyContinuous_averagedMeasure {D : ℕ} (hD : 1 ≤ D) (ρ : Measure P.SysPoint) :
    ρ ≪ averagedMeasure D ρ := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  simp only [averagedMeasure, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    smul_eq_mul, mul_eq_zero, ENNReal.inv_eq_zero, ENNReal.natCast_ne_top, false_or] at h0
  rw [Finset.sum_eq_zero_iff] at h0
  have := h0 0 (Finset.mem_range.mpr (by omega))
  rwa [MorphicPresentation.sysStep_zero, Measure.map_id] at this

/-! ### The domination `ξ_X ≤ c⁻¹ ρ` -/

/-- A nonnegative bounded continuous function as a real one. -/
def bcfNNRealToReal {X : Type*} [TopologicalSpace X] (g : X →ᵇ ℝ≥0) : X →ᵇ ℝ :=
  g.comp ((↑) : ℝ≥0 → ℝ) NNReal.isometry_coe.lipschitzWith

theorem lintegral_bcf_eq {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (g : X →ᵇ ℝ≥0) :
    ∫⁻ x, g x ∂μ = ENNReal.ofReal (∫ x, (g x : ℝ) ∂μ) :=
  lintegral_coe_eq_integral _ (g.integrable_of_nnreal (μ := μ))

/-- Paper, `d:empirical-domination` (first inequality): `ξ_X ≤ c⁻¹ ρ`. -/
theorem marginal_le_of_full {d : EmpiricalData P} {ξ : Measure P.JointPoint}
    {ρ : Measure P.SysPoint} (hst : d.Standing) (hξ : IsJointLimit d ξ) (hρ : IsFullLimit d ρ)
    {c : ℝ} (hc : 0 < c)
    (hcl : Tendsto (fun j => ((d.window j).card : ℝ) / d.N j) atTop (𝓝 c)) :
    ξ.map Prod.fst ≤ ENNReal.ofReal c⁻¹ • ρ := by
  have := hξ.1
  have := hρ.1
  refine le_smul_of_forall_lintegral_le ENNReal.ofReal_ne_top fun g => ?_
  set gR : P.SysPoint →ᵇ ℝ := bcfNNRealToReal g with hgR
  rw [lintegral_bcf_eq, lintegral_bcf_eq, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hmap : ∫ x, (g x : ℝ) ∂(ξ.map Prod.fst) = ∫ z, (g z.1 : ℝ) ∂ξ :=
    integral_map measurable_fst.aemeasurable gR.continuous.aestronglyMeasurable
  rw [hmap]
  -- the window averages
  let f : P.JointPoint →ᵇ ℝ := gR.compContinuous ⟨Prod.fst, continuous_fst⟩
  let a : ℕ → ℝ := fun j =>
    ((d.window j).card : ℝ)⁻¹ * ∑ n ∈ d.window j, (g (d.point j n) : ℝ)
  have ha : Tendsto a atTop (𝓝 (∫ z, (g z.1 : ℝ) ∂ξ)) := by
    have h1 := (Complex.continuous_re.tendsto _).comp (hξ.tendsto_average_ofReal f)
    refine h1.congr fun j => ?_
    simp only [Function.comp_apply, EmpiricalData.average, a]
    rw [show ((d.window j).card : ℂ)⁻¹ * ∑ n ∈ d.window j,
        ((f (d.point j n, weightPoint (d.weight j) n) : ℝ) : ℂ) =
        (((((d.window j).card : ℝ)⁻¹ * ∑ n ∈ d.window j, (g (d.point j n) : ℝ)) : ℝ) : ℂ) by
      push_cast; rfl, Complex.ofReal_re]
  -- the full averages
  let b : ℕ → ℝ := fun j => ((d.N j : ℝ))⁻¹ * ∑ n ∈ Finset.Icc 1 (d.N j), (g (d.point j n) : ℝ)
  have hb : Tendsto b atTop (𝓝 (∫ x, (g x : ℝ) ∂ρ)) := by
    have h2 := (Complex.continuous_re.tendsto _).comp (hρ.2 (bcfOfReal gR))
    have hint : ∫ x, bcfOfReal gR x ∂ρ = ((∫ x, gR x ∂ρ : ℝ) : ℂ) := integral_ofReal
    rw [hint, Complex.ofReal_re] at h2
    refine h2.congr fun j => ?_
    simp only [Function.comp_apply, b, bcfOfReal_apply]
    rw [show ((d.N j : ℂ))⁻¹ * ∑ n ∈ Finset.Icc 1 (d.N j), ((gR (d.point j n) : ℝ) : ℂ) =
        ((((d.N j : ℝ))⁻¹ * ∑ n ∈ Finset.Icc 1 (d.N j), (g (d.point j n) : ℝ) : ℝ) : ℂ) by
      push_cast; rfl, Complex.ofReal_re]
  -- comparison
  obtain ⟨c₀, hc₀, hwin⟩ := hst.window_large
  have hev : ∀ᶠ j in atTop, a j ≤ b j / (((d.window j).card : ℝ) / d.N j) := by
    filter_upwards [hwin, hst.tendsto_N.eventually_ge_atTop 1] with j hj hN
    have hNpos : (0 : ℝ) < d.N j := by exact_mod_cast hN
    have hcard : (0 : ℝ) < (d.window j).card := lt_of_lt_of_le (by positivity) hj
    have hsub : d.window j ⊆ Finset.Icc 1 (d.N j) :=
      Finset.Icc_subset_Icc (hst.one_le_lo j) (hst.hi_le_N j)
    have hle : ∑ n ∈ d.window j, (g (d.point j n) : ℝ) ≤
        ∑ n ∈ Finset.Icc 1 (d.N j), (g (d.point j n) : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => NNReal.coe_nonneg _
    simp only [a, b]
    have heq : (((d.N j : ℝ))⁻¹ * ∑ n ∈ Finset.Icc 1 (d.N j), (g (d.point j n) : ℝ)) /
        (((d.window j).card : ℝ) / d.N j) =
        ((d.window j).card : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 (d.N j), (g (d.point j n) : ℝ) := by
      field_simp
    rw [heq]
    exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hcard.le)
  have hlim := le_of_tendsto_of_tendsto ha (hb.div hcl hc.ne') hev
  rw [div_eq_inv_mul] at hlim
  exact hlim

theorem MorphicPresentation.sysStep_one_iterate (P : MorphicPresentation) (D : ℕ)
    (z : P.SysPoint) : (P.sysStep 1)^[D] z = P.sysStep D z := by
  induction D generalizing z with
  | zero => simp [MorphicPresentation.sysStep_zero]
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih, ← MorphicPresentation.sysStep_add, Nat.add_comm]

/-! ### The reduction -/

/-- Paper, d:ac-transfer (Theorem "The absolutely continuous part"), reduced to the invariant model
and `d:spectral-transport` as in the paper: pass to a subsequence with `|I_N|/N → c` and a full
limit `ρ`, dominate `ξ_X ≤ c⁻¹ ρ ≤ (D/c) ν`, truncate `F 1_{r ≥ 1/m}` with `r = dξ_X/dν`, and let
`m → ∞`. -/
theorem acTransfer_of (hST : SpectralTransport) (hIM : ACTransferInvariant) : ACTransfer := by
  intro P D hD d hst hres htags ξ hξ hR hB F hF
  haveI := hξ.1
  obtain ⟨c₀, hc₀, hwin⟩ := hst.window_large
  obtain ⟨C, hC⟩ := hst.weight_bounded
  obtain ⟨j0, hj0⟩ :=
    Filter.eventually_atTop.mp (hwin.and (hst.tendsto_N.eventually_ge_atTop 1))
  let φ0 : ℕ → ℕ := fun j => j + j0
  have hφ0 : StrictMono φ0 := fun a b h => by simp only [φ0]; omega
  have hφ0ge : ∀ j, j0 ≤ φ0 j := fun j => Nat.le_add_left _ _
  -- the full data on the tail and its joint limit
  let df : EmpiricalData P := (d.reindex φ0).full
  have hdfne : ∀ j, (df.window j).Nonempty := fun j =>
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, (hj0 (φ0 j) (hφ0ge j)).2⟩⟩
  obtain ⟨φ1, hφ1, ξ', hξ'⟩ := exists_jointLimit_of_bounded df (C := C)
    (fun j n => hC _ n) htags.isCompact (fun j n => ⟨(φ0 j, n), rfl⟩) hdfne
  haveI : IsProbabilityMeasure ξ' := hξ'.1
  have hstf : (df.reindex φ1).Standing := by
    refine ⟨hst.tendsto_N.comp (hφ0.comp hφ1).tendsto_atTop, fun j => le_rfl, fun j => le_rfl,
      ⟨1, one_pos, Eventually.of_forall fun j => ?_⟩, ⟨C, fun j n => hC _ n⟩,
      fun j => hst.weight_mult _⟩
    show (1 : ℝ) * d.N (φ0 (φ1 j)) ≤ (Finset.Icc 1 (d.N (φ0 (φ1 j)))).card
    simp
  have hresf : (df.reindex φ1).FewResets D := hres.comp (hφ0.comp hφ1).tendsto_atTop
  have hJ' := jointLimitInvariance P D (df.reindex φ1) hstf hresf ξ' hξ'
  have hρinv := measurePreserving_sysStep_of_joint hJ'
  set ρ : Measure P.SysPoint := ξ'.map Prod.fst with hρdef
  -- the relative window lengths converge along a further subsequence
  let x : ℕ → ℝ := fun j => ((d.window (φ0 (φ1 j))).card : ℝ) / d.N (φ0 (φ1 j))
  have hx : ∀ j, x j ∈ Set.Icc c₀ 1 := by
    intro j
    have h := hj0 (φ0 (φ1 j)) (hφ0ge _)
    have hN : (0 : ℝ) < d.N (φ0 (φ1 j)) := by exact_mod_cast h.2
    have hle : (d.window (φ0 (φ1 j))).card ≤ d.N (φ0 (φ1 j)) :=
      calc (d.window (φ0 (φ1 j))).card ≤ (Finset.Icc 1 (d.N (φ0 (φ1 j)))).card :=
            Finset.card_le_card (Finset.Icc_subset_Icc (hst.one_le_lo (φ0 (φ1 j)))
              (hst.hi_le_N (φ0 (φ1 j))))
        _ = d.N (φ0 (φ1 j)) := by simp
    constructor
    · rw [le_div_iff₀ hN]; exact h.1
    · rw [div_le_one hN]; exact_mod_cast hle
  obtain ⟨c, hcmem, φ2, hφ2, hcl⟩ := tendsto_subseq_of_bounded (Metric.isBounded_Icc c₀ 1) hx
  rw [isClosed_Icc.closure_eq] at hcmem
  have hc : 0 < c := lt_of_lt_of_le hc₀ hcmem.1
  -- the data along the final subsequence
  let ψ : ℕ → ℕ := φ0 ∘ (φ1 ∘ φ2)
  have hψ : StrictMono ψ := hφ0.comp (hφ1.comp hφ2)
  let ds : EmpiricalData P := d.reindex ψ
  have hst_s : ds.Standing :=
    ⟨hst.tendsto_N.comp hψ.tendsto_atTop, fun j => hst.one_le_lo _, fun j => hst.hi_le_N _,
      ⟨c₀, hc₀, Eventually.of_forall fun j => (hj0 _ (hφ0ge _)).1⟩, ⟨C, fun j n => hC _ n⟩,
      fun j => hst.weight_mult _⟩
  have hres_s : ds.FewResets D := hres.comp hψ.tendsto_atTop
  have htags_s : ds.FiniteTags :=
    htags.subset (by rintro _ ⟨⟨j, n⟩, rfl⟩; exact ⟨(ψ j, n), rfl⟩)
  have hξs : IsJointLimit ds ξ := ⟨hξ.1, fun f => (hξ.2 f).comp hψ.tendsto_atTop⟩
  have hρs : IsFullLimit ds ρ := by
    refine ⟨inferInstance, fun f => ?_⟩
    let g : P.JointPoint →ᵇ ℂ := f.compContinuous ⟨Prod.fst, continuous_fst⟩
    have h1 := (hξ'.2 g).comp hφ2.tendsto_atTop
    have hint : ∫ z, g z ∂ξ' = ∫ y, f y ∂ρ :=
      (integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable).symm
    rw [hint] at h1
    refine h1.congr fun j => ?_
    simp only [Function.comp_apply, EmpiricalData.average]
    rw [show (df.reindex φ1).window (φ2 j) = Finset.Icc 1 (d.N (ψ j)) from rfl, Nat.card_Icc,
      Nat.add_sub_cancel]
    rfl
  have hcl_s : Tendsto (fun j => ((ds.window j).card : ℝ) / ds.N j) atTop (𝓝 c) := hcl
  -- the averaged measure and the domination
  set ν : Measure P.SysPoint := averagedMeasure D ρ with hνdef
  have : IsProbabilityMeasure ν := isProbabilityMeasure_averagedMeasure hD ρ
  have hν := averagedMeasure_invariant hD hρinv
  have hac : ξ.map Prod.fst ≪ ν :=
    (Measure.absolutelyContinuous_of_le_smul (marginal_le_of_full hst_s hξs hρs hc hcl_s)).trans
      (absolutelyContinuous_averagedMeasure hD ρ)
  -- spectral transport of the truncations
  have hFmem : MemLp (⇑F) 2 (ξ.map Prod.fst) := Lp.memLp F
  have hFac : HasACSpectrum (koopman hR) (hFmem.toLp ⇑F) := by rwa [Lp.toLp_coeFn]
  have hTr := hST P.SysPoint (P.sysStep 1) (P.sysStep D) D hD
    (fun z => (P.sysStep_one_iterate D z).symm) ν (ξ.map Prod.fst) hν hR hac (⇑F) hFmem hFac
  let A : ℕ → Set P.SysPoint := fun m =>
    {z | (((m + 1 : ℕ) : ℝ≥0∞))⁻¹ ≤ (ξ.map Prod.fst).rnDeriv ν z}
  have hzero : ∀ m : ℕ, ∫ z, conj (z.2 0) * (A m).indicator (⇑F) z.1 ∂ξ = 0 := by
    intro m
    obtain ⟨hFm, hFmac⟩ := hTr (m + 1) (by omega)
    exact hIM P D hD ds hst_s hres_s htags_s ξ hξs ρ hρs c hc hcl_s hν _ hFm hFmac
  -- the limit `m → ∞`
  have hAm : ∀ m, MeasurableSet (A m) := fun m =>
    measurableSet_le measurable_const (Measure.measurable_rnDeriv _ _)
  have hBξ : MemLp (fun z : P.JointPoint => z.2 0) 2 ξ :=
    hB.comp_measurePreserving (measurePreserving_snd_map ξ)
  have hFξ : MemLp (fun z : P.JointPoint => F z.1) 2 ξ :=
    hFmem.comp_measurePreserving (measurePreserving_fst_map ξ)
  have hbound_int : Integrable (fun z : P.JointPoint => ‖z.2 0‖ * ‖F z.1‖) ξ :=
    hBξ.norm.integrable_mul hFξ.norm
  haveI : IsFiniteMeasure (ξ.map Prod.fst) := inferInstance
  haveI : IsFiniteMeasure ν := inferInstance
  haveI : (ξ.map Prod.fst).HaveLebesgueDecomposition ν :=
    Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
  have hpos : ∀ᵐ z ∂ξ, 0 < (ξ.map Prod.fst).rnDeriv ν z.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (Measure.rnDeriv_pos hac)
  have hlim : Tendsto (fun m : ℕ => ∫ z, conj (z.2 0) * (A m).indicator (⇑F) z.1 ∂ξ) atTop
      (𝓝 (∫ z, conj (z.2 0) * F z.1 ∂ξ)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖z.2 0‖ * ‖F z.1‖)
      (fun m => ?_) hbound_int (fun m => ?_) ?_
    · exact (Complex.continuous_conj.comp ((continuous_apply 0).comp
        continuous_snd)).aestronglyMeasurable.mul
        (((Lp.aestronglyMeasurable F).indicator (hAm m)).comp_aemeasurable
          measurable_fst.aemeasurable)
    · refine Eventually.of_forall fun z => ?_
      rw [norm_mul, Complex.norm_conj]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      by_cases hz : z.1 ∈ A m
      · rw [Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem hz, norm_zero]; exact norm_nonneg _
    · filter_upwards [hpos] with z hz
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hz.ne'
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop n] with m hm
      have hmem : z.1 ∈ A m := by
        show (((m + 1 : ℕ) : ℝ≥0∞))⁻¹ ≤ _
        refine le_trans ?_ hn.le
        exact ENNReal.inv_le_inv.mpr (by exact_mod_cast (by omega : n ≤ m + 1))
      rw [Set.indicator_of_mem hmem]
  have hval : ∫ z, conj (z.2 0) * F z.1 ∂ξ = 0 :=
    tendsto_nhds_unique hlim (by simp_rw [hzero]; exact tendsto_const_nhds)
  rw [show F = hFmem.toLp ⇑F from (Lp.toLp_coeFn F hFmem).symm, inner_pullSnd_pullFst hB hFmem]
  exact hval

end

end GelfondSarnak.Morphic
