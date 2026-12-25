import GelfondSarnak.Morphic.RationalTransfer
import GelfondSarnak.Morphic.Extraction
import GelfondSarnak.Morphic.Invariance
import GelfondSarnak.Morphic.ACReduction
import GelfondSarnak.MorphicInputs.SpectralStandard

/-!
# The interval clause of `d:weight-spectrum`

"For intervals of limiting relative length `c > 0`, positivity bounds their probability by
`c⁻¹` times a full initial-interval limit. Lemma d:spectral-transport with transformation
`S`, `a = 1`, and `K = 1/c` gives the same spectral domination, proving the last clause of
Theorem d:weight-spectrum."

This file proves, from d:weight-spectrum on initial intervals `[1, N_j]`, the consequence of
the interval clause used in the proof of d:main: on intervals of positive lower relative
length, `B - 𝓡B` has absolutely continuous spectrum.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology ComplexConjugate
open scoped BigOperators ENNReal NNReal BoundedContinuousFunction

/-! ### The statements -/

/-- Statement, proved (`weightSpectrumInitial_of` in `WeightGeneral.lean`) from the
one-bounded case `WeightSpectrumOneBounded`. Paper: d:weight-spectrum (main clause, initial
intervals). Let
`N_j → ∞` and let `u_j` be multiplicative with `sup_{j,n} |u_j(n)| ≤ C`. In every ordinary
empirical limit of the shifts `S^n u_j`, averaged over `1 ≤ n ≤ N_j`, the coordinate spectral
measure is the sum of an absolutely continuous measure and a measure supported on `ℚ/ℤ`. -/
def WeightSpectrumInitial : Prop :=
  ∀ (N : ℕ → ℕ) (u : ℕ → ℕ → ℂ), Tendsto N atTop atTop →
    (∃ C : ℝ, ∀ j n, ‖u j n‖ ≤ C) → (∀ j, CoprimeMultiplicative (u j)) →
    ∀ η : Measure Seq2, IsWeightLimit (fun _ => 1) N u η →
    ∀ (hS : MeasurePreserving shift2 η η) (hB : MemLp coord0 2 η),
      ∃ σac σr : Measure Circle1,
        IsSpectralMeasure (koopman hS) (hB.toLp coord0) (σac + σr) ∧
        σac ≪ (volume : Measure Circle1) ∧ σr rationalPointsᶜ = 0

/-- The consequence of d:weight-spectrum (interval clause) used in the proof of d:main:
on intervals `I_j ⊆ [1, N_j]` of positive lower relative length, the weight coordinate
minus its rational projection has absolutely continuous spectrum. -/
def WeightSpectrumRational : Prop :=
  ∀ (N lo hi : ℕ → ℕ) (u : ℕ → ℕ → ℂ), Tendsto N atTop atTop →
    (∀ j, 1 ≤ lo j) → (∀ j, hi j ≤ N j) →
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, c * N j ≤ (Finset.Icc (lo j) (hi j)).card) →
    (∃ C : ℝ, ∀ j n, ‖u j n‖ ≤ C) → (∀ j, CoprimeMultiplicative (u j)) →
    ∀ η : Measure Seq2, IsWeightLimit lo hi u η →
    ∀ (hS : MeasurePreserving shift2 η η) (hB : MemLp coord0 2 η),
      HasACSpectrum (koopman hS)
        (hB.toLp coord0 - rationalProjection (koopman hS) (hB.toLp coord0))

/-! ### Weight empirical measures and their limits -/

/-- The empirical measure `|I|⁻¹ ∑_{n ∈ I} δ_{S^n b}` on `I = [lo, hi]`. -/
def weightEmpirical (lo hi : ℕ) (b : ℕ → ℂ) : Measure Seq2 :=
  ((Finset.Icc lo hi).card : ℝ≥0∞)⁻¹ • ∑ n ∈ Finset.Icc lo hi, Measure.dirac (weightPoint b n)

theorem weightEmpirical_univ {lo hi : ℕ} (b : ℕ → ℂ) (hne : (Finset.Icc lo hi).Nonempty) :
    weightEmpirical lo hi b Set.univ = 1 := by
  simp only [weightEmpirical, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, nsmul_eq_mul, mul_one,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hne.card_pos.ne') (ENNReal.natCast_ne_top _)

theorem integral_weightEmpirical (lo hi : ℕ) (b : ℕ → ℂ) (f : Seq2 →ᵇ ℂ) :
    ∫ y, f y ∂(weightEmpirical lo hi b) =
      ((Finset.Icc lo hi).card : ℂ)⁻¹ * ∑ n ∈ Finset.Icc lo hi, f (weightPoint b n) := by
  rw [weightEmpirical, integral_smul_measure, integral_finsetSum_measure
    (fun n _ => (f.integrable _))]
  simp only [integral_dirac' _ _ f.continuous.stronglyMeasurable]
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul]
  push_cast
  rfl

theorem weightEmpirical_compl (lo hi : ℕ) (b : ℕ → ℂ) {K : Set Seq2} (hK : MeasurableSet K)
    (hmem : ∀ n, weightPoint b n ∈ K) : weightEmpirical lo hi b Kᶜ = 0 := by
  simp only [weightEmpirical, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_zero fun n _ => ?_, mul_zero]
  rw [Measure.dirac_apply' _ hK.compl]
  exact Set.indicator_of_notMem (fun h : weightPoint b n ∈ Kᶜ => h (hmem n)) _

/-- Existence of initial-interval weight limits along a subsequence (Prokhorov). -/
theorem exists_weightLimit (N : ℕ → ℕ) (u : ℕ → ℕ → ℂ) {C : ℝ} (hC : ∀ j n, ‖u j n‖ ≤ C)
    (hN : ∀ j, 1 ≤ N j) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ η : Measure Seq2,
      IsWeightLimit (fun _ => 1) (fun j => N (φ j)) (fun j => u (φ j)) η := by
  have hne : ∀ j, (Finset.Icc 1 (N j)).Nonempty := fun j => Finset.nonempty_Icc.mpr (hN j)
  have : ∀ j, IsProbabilityMeasure (weightEmpirical 1 (N j) (u j)) :=
    fun j => ⟨weightEmpirical_univ _ (hne j)⟩
  let μs : ℕ → ProbabilityMeasure Seq2 := fun j => ⟨weightEmpirical 1 (N j) (u j), inferInstance⟩
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hmem : ∀ j n, weightPoint (u j) n ∈ weightBall (max C 0) := fun j n =>
    weightPoint_mem_weightBall hC0 (fun n => (hC j n).trans (le_max_left _ _)) n
  have htight : IsTightMeasureSet
      {((μ : ProbabilityMeasure Seq2) : Measure Seq2) | μ ∈ Set.range μs} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    refine ⟨weightBall (max C 0), isCompact_weightBall _, ?_⟩
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    simp only [μs, ProbabilityMeasure.coe_mk]
    rw [weightEmpirical_compl _ _ _ (isClosed_weightBall _).measurableSet (hmem j)]
    exact bot_le
  have hcomp := isCompact_closure_of_isTightMeasureSet htight
  obtain ⟨ν, -, φ, hφ, hlim⟩ :=
    hcomp.tendsto_subseq (fun j => subset_closure (Set.mem_range_self j))
  refine ⟨φ, hφ, ν, inferInstance, fun f => ?_⟩
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hlim f
  refine h.congr fun j => ?_
  show ∫ y, f y ∂(weightEmpirical 1 (N (φ j)) (u (φ j))) = _
  rw [integral_weightEmpirical]

/-- Real form of the convergence of weight averages. -/
theorem IsWeightLimit.tendsto_real {lo hi : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {η : Measure Seq2}
    (h : IsWeightLimit lo hi u η) (g : Seq2 →ᵇ ℝ) :
    Tendsto (fun j => ((Finset.Icc (lo j) (hi j)).card : ℝ)⁻¹ *
      ∑ n ∈ Finset.Icc (lo j) (hi j), g (weightPoint (u j) n)) atTop (𝓝 (∫ y, g y ∂η)) := by
  have := h.1
  have h2 := (Complex.continuous_re.tendsto _).comp (h.2 (bcfOfReal g))
  have hint : ∫ y, bcfOfReal g y ∂η = ((∫ y, g y ∂η : ℝ) : ℂ) := integral_ofReal
  rw [hint, Complex.ofReal_re] at h2
  refine h2.congr fun j => ?_
  simp only [Function.comp_apply, bcfOfReal_apply]
  rw [show ((Finset.Icc (lo j) (hi j)).card : ℂ)⁻¹ *
      ∑ n ∈ Finset.Icc (lo j) (hi j), ((g (weightPoint (u j) n) : ℝ) : ℂ) =
      ((((Finset.Icc (lo j) (hi j)).card : ℝ)⁻¹ *
        ∑ n ∈ Finset.Icc (lo j) (hi j), g (weightPoint (u j) n) : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_re]

/-- A weight limit is carried by every closed set containing all sample points. -/
theorem IsWeightLimit.measure_closed_eq_one {lo hi : ℕ → ℕ} {u : ℕ → ℕ → ℂ}
    {η : Measure Seq2} (h : IsWeightLimit lo hi u η)
    (hne : ∀ᶠ j in atTop, (Finset.Icc (lo j) (hi j)).Nonempty) {F : Set Seq2}
    (hF : IsClosed F) (hmem : ∀ j n, weightPoint (u j) n ∈ F) : η F = 1 := by
  haveI := h.1
  have hlim := HasOuterApproxClosed.tendsto_lintegral_apprSeq hF η
  have hone : ∀ m : ℕ, ∫⁻ y, (hF.apprSeq m y : ℝ≥0∞) ∂η = 1 := by
    intro m
    set f := hF.apprSeq m
    set g : Seq2 →ᵇ ℝ :=
      ⟨⟨fun y => (f y : ℝ), Continuous.comp' NNReal.continuous_coe f.continuous⟩,
        f.map_bounded'⟩ with hg
    have hgi : Integrable (fun y => (f y : ℝ)) η := g.integrable η
    rw [lintegral_coe_eq_integral _ hgi]
    have hav := h.tendsto_real g
    have hconst : ∀ᶠ j in atTop, ((Finset.Icc (lo j) (hi j)).card : ℝ)⁻¹ *
        ∑ n ∈ Finset.Icc (lo j) (hi j), g (weightPoint (u j) n) = 1 := by
      filter_upwards [hne] with j hj
      have hg1 : ∀ n, g (weightPoint (u j) n) = 1 := fun n => by
        show ((f (weightPoint (u j) n) : ℝ≥0) : ℝ) = 1
        rw [HasOuterApproxClosed.apprSeq_apply_eq_one hF m (hmem j n)]
        simp
      simp only [hg1, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ (by exact_mod_cast hj.card_pos.ne')
    have hlim1 := tendsto_nhds_unique hav (tendsto_const_nhds.congr' (hconst.mono fun j hj =>
      hj.symm))
    have : (∫ y, (f y : ℝ) ∂η) = 1 := hlim1
    rw [this, ENNReal.ofReal_one]
  have hlim' : Tendsto (fun m : ℕ => ∫⁻ y, (hF.apprSeq m y : ℝ≥0∞) ∂η) atTop (𝓝 1) := by
    simp only [hone]; exact tendsto_const_nhds
  exact tendsto_nhds_unique hlim hlim'

/-- The coordinate is square integrable in a limit of uniformly bounded weights. -/
theorem IsWeightLimit.memLp_coord0 {lo hi : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {η : Measure Seq2}
    (h : IsWeightLimit lo hi u η) (hne : ∀ᶠ j in atTop, (Finset.Icc (lo j) (hi j)).Nonempty)
    {C : ℝ} (hC : ∀ j n, ‖u j n‖ ≤ C) : MemLp coord0 2 η := by
  haveI := h.1
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have h1 := h.measure_closed_eq_one hne (isClosed_weightBall (max C 0)) fun j n =>
    weightPoint_mem_weightBall hC0 (fun n => (hC j n).trans (le_max_left _ _)) n
  have hae : ∀ᵐ y ∂η, y ∈ weightBall (max C 0) := by
    rw [ae_iff]
    have := prob_compl_eq_one_sub (μ := η) (isClosed_weightBall (max C 0)).measurableSet
    rw [h1, tsub_self] at this
    exact this
  refine MemLp.of_bound continuous_coord0.aestronglyMeasurable (max C 0) ?_
  filter_upwards [hae] with y hy
  exact hy 0

/-- Measures on `Seq2` are determined by the integrals of bounded continuous functions. -/
theorem seq2_measure_eq_of_integral_bcf_eq {μ μ' : Measure Seq2} [IsFiniteMeasure μ]
    [IsFiniteMeasure μ'] (h : ∀ f : Seq2 →ᵇ ℂ, ∫ y, f y ∂μ = ∫ y, f y ∂μ') : μ = μ' := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  have h1 := h (bcfOfReal g)
  have e1 : ∫ y, bcfOfReal g y ∂μ = ((∫ y, g y ∂μ : ℝ) : ℂ) := integral_ofReal
  have e2 : ∫ y, bcfOfReal g y ∂μ' = ((∫ y, g y ∂μ' : ℝ) : ℂ) := integral_ofReal
  rw [e1, e2] at h1
  exact_mod_cast h1

/-- Initial-interval weight limits of bounded weights are shift invariant. -/
theorem IsWeightLimit.measurePreserving_shift2 {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ}
    {η : Measure Seq2} (h : IsWeightLimit (fun _ => 1) N u η) (hN : Tendsto N atTop atTop) :
    MeasurePreserving shift2 η η := by
  haveI := h.1
  refine ⟨measurable_shift2, ?_⟩
  refine seq2_measure_eq_of_integral_bcf_eq fun f => ?_
  rw [integral_map measurable_shift2.aemeasurable f.continuous.aestronglyMeasurable]
  set f' : Seq2 →ᵇ ℂ := f.compContinuous ⟨shift2, continuous_shift2⟩ with hf'
  have h1 := h.2 f'
  have h2 := h.2 f
  -- the two averages differ by a boundary term
  have hdiff : Tendsto (fun j => ((Finset.Icc 1 (N j)).card : ℂ)⁻¹ *
      ∑ n ∈ Finset.Icc 1 (N j), f' (weightPoint (u j) n) -
      ((Finset.Icc 1 (N j)).card : ℂ)⁻¹ *
      ∑ n ∈ Finset.Icc 1 (N j), f (weightPoint (u j) n)) atTop (𝓝 0) := by
    have hb : ∀ j, ‖((Finset.Icc 1 (N j)).card : ℂ)⁻¹ *
        ∑ n ∈ Finset.Icc 1 (N j), f' (weightPoint (u j) n) -
        ((Finset.Icc 1 (N j)).card : ℂ)⁻¹ *
        ∑ n ∈ Finset.Icc 1 (N j), f (weightPoint (u j) n)‖ ≤ 2 * ‖f‖ * ((N j : ℝ))⁻¹ := by
      intro j
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      have htel : ∑ n ∈ Finset.Icc 1 (N j), (f' (weightPoint (u j) n) - f (weightPoint (u j) n))
          = f (weightPoint (u j) (N j + 1)) - f (weightPoint (u j) 1) := by
        have : ∀ n, f' (weightPoint (u j) n) = f (weightPoint (u j) (n + 1)) := fun n => by
          simp only [hf', BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]
          rw [shift2_weightPoint]
        simp only [this]
        exact sum_Icc_telescope (fun n => f (weightPoint (u j) n)) 1 (N j) (by omega)
      rw [htel, norm_mul, norm_inv, Nat.card_Icc, Nat.add_sub_cancel, Complex.norm_natCast]
      have hsub : ‖f (weightPoint (u j) (N j + 1)) - f (weightPoint (u j) 1)‖ ≤ 2 * ‖f‖ := by
        calc _ ≤ ‖f (weightPoint (u j) (N j + 1))‖ + ‖f (weightPoint (u j) 1)‖ := norm_sub_le _ _
          _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
          _ = 2 * ‖f‖ := by ring
      calc ((N j : ℝ))⁻¹ * ‖f (weightPoint (u j) (N j + 1)) - f (weightPoint (u j) 1)‖
          ≤ ((N j : ℝ))⁻¹ * (2 * ‖f‖) := by gcongr
        _ = 2 * ‖f‖ * ((N j : ℝ))⁻¹ := by ring
    have hlim : Tendsto (fun j => 2 * ‖f‖ * ((N j : ℝ))⁻¹) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)).const_mul
        (2 * ‖f‖)
      simpa using this
    exact squeeze_zero_norm hb hlim
  have h3 := (h1.sub h2)
  have heq := tendsto_nhds_unique h3 hdiff
  have : ∫ y, f' y ∂η = ∫ y, f y ∂η := sub_eq_zero.mp heq
  simpa [hf'] using this

/-- Positivity: an interval limit is dominated by `c⁻¹` times the initial-interval limit
along the same sequence. -/
theorem weightLimit_le_smul {N lo hi : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {η η' : Measure Seq2}
    (hη : IsWeightLimit lo hi u η) (hη' : IsWeightLimit (fun _ => 1) N u η')
    (hlo : ∀ j, 1 ≤ lo j) (hhi : ∀ j, hi j ≤ N j) {c : ℝ} (hc : 0 < c)
    (hcw : ∀ᶠ j in atTop, c * N j ≤ (Finset.Icc (lo j) (hi j)).card) :
    η ≤ ENNReal.ofReal c⁻¹ • η' := by
  have := hη.1
  have := hη'.1
  refine le_smul_of_forall_lintegral_le ENNReal.ofReal_ne_top fun g => ?_
  set gR : Seq2 →ᵇ ℝ := bcfNNRealToReal g with hgR
  rw [lintegral_bcf_eq, lintegral_bcf_eq, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  have ha := hη.tendsto_real gR
  have hb := (hη'.tendsto_real gR).const_mul c⁻¹
  refine le_of_tendsto_of_tendsto ha hb ?_
  filter_upwards [hcw] with j hj
  have hsub : Finset.Icc (lo j) (hi j) ⊆ Finset.Icc 1 (N j) :=
    Finset.Icc_subset_Icc (hlo j) (hhi j)
  have hnn : ∀ n, 0 ≤ gR (weightPoint (u j) n) := fun n => NNReal.coe_nonneg _
  have hle : ∑ n ∈ Finset.Icc (lo j) (hi j), gR (weightPoint (u j) n) ≤
      ∑ n ∈ Finset.Icc 1 (N j), gR (weightPoint (u j) n) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => hnn n
  have hS0 : 0 ≤ ∑ n ∈ Finset.Icc 1 (N j), gR (weightPoint (u j) n) :=
    Finset.sum_nonneg fun n _ => hnn n
  rw [show (Finset.Icc 1 (N j)).card = N j by simp]
  rcases Nat.eq_zero_or_pos (Finset.Icc (lo j) (hi j)).card with h0 | hcard
  · rw [h0, Nat.cast_zero, inv_zero, zero_mul]
    have : 0 ≤ ((N j : ℝ))⁻¹ * ∑ n ∈ Finset.Icc 1 (N j), gR (weightPoint (u j) n) :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) hS0
    positivity
  · have hcardR : (0 : ℝ) < (Finset.Icc (lo j) (hi j)).card := by exact_mod_cast hcard
    have hNpos : (0 : ℝ) < N j := by
      have : (Finset.Icc (lo j) (hi j)).card ≤ N j := by
        calc (Finset.Icc (lo j) (hi j)).card ≤ (Finset.Icc 1 (N j)).card :=
              Finset.card_le_card hsub
          _ = N j := by simp
      exact lt_of_lt_of_le hcardR (by exact_mod_cast this)
    have hk : ((Finset.Icc (lo j) (hi j)).card : ℝ)⁻¹ ≤ c⁻¹ * ((N j : ℝ))⁻¹ := by
      rw [← mul_inv]
      exact inv_anti₀ (by positivity) hj
    calc ((Finset.Icc (lo j) (hi j)).card : ℝ)⁻¹ *
          ∑ n ∈ Finset.Icc (lo j) (hi j), gR (weightPoint (u j) n)
        ≤ ((Finset.Icc (lo j) (hi j)).card : ℝ)⁻¹ *
          ∑ n ∈ Finset.Icc 1 (N j), gR (weightPoint (u j) n) := by gcongr
      _ ≤ c⁻¹ * ((N j : ℝ))⁻¹ * ∑ n ∈ Finset.Icc 1 (N j), gR (weightPoint (u j) n) := by
          gcongr
      _ = c⁻¹ * (((N j : ℝ))⁻¹ * ∑ n ∈ Finset.Icc 1 (N j), gR (weightPoint (u j) n)) := by
          ring

/-- Paper: the interval clause of d:weight-spectrum, in the form used in the proof
of d:main. From d:weight-spectrum on initial intervals: pass to a subsequence with an
initial-interval limit `η'`, bound `η ≤ c⁻¹ η'` by positivity, transfer the absolutely
continuous part `B' - 𝓡B'` and the rational part `𝓡B'` to `L²(η)`, and identify `𝓡B`.
Proves `WeightSpectrumRational` from `WeightSpectrumInitial` and standard spectral facts. -/
theorem weightSpectrumRational_of (hWI : WeightSpectrumInitial)
    (hS3 : MorphicInputs.RationalSpectralSubspace) (hHg : MorphicInputs.HerglotzIsometry)
    (hD : MorphicInputs.SpectralDomination) : WeightSpectrumRational := by
  intro N lo hi u hN hlo hhi hwin hCex hmult η hη hS hB
  obtain ⟨C, hC⟩ := hCex
  obtain ⟨c, hc, hcw⟩ := hwin
  have := hη.1
  -- start where `N ≥ 1`
  obtain ⟨j0, hj0⟩ := (hN.eventually_ge_atTop 1).exists_forall_of_atTop
  obtain ⟨φ, hφ, η', hη'⟩ := exists_weightLimit (fun j => N (j + j0)) (fun j => u (j + j0))
    (fun j n => hC _ n) (fun j => hj0 _ (by omega))
  set χ : ℕ → ℕ := fun j => φ j + j0 with hχ
  have hχm : StrictMono χ := fun a b hab => by simp only [hχ]; have := hφ hab; omega
  have hχt : Tendsto χ atTop atTop := hχm.tendsto_atTop
  have := hη'.1
  have hNχ : Tendsto (fun j => N (χ j)) atTop atTop := hN.comp hχt
  -- `η` along the subsequence
  have hηχ : IsWeightLimit (fun j => lo (χ j)) (fun j => hi (χ j)) (fun j => u (χ j)) η :=
    ⟨hη.1, fun f => (hη.2 f).comp hχt⟩
  -- the initial-interval limit
  have hS' : MeasurePreserving shift2 η' η' := hη'.measurePreserving_shift2 hNχ
  have hne' : ∀ᶠ j in atTop, (Finset.Icc 1 (N (χ j))).Nonempty :=
    Eventually.of_forall fun j => Finset.nonempty_Icc.mpr (hj0 _ (by simp only [hχ]; omega))
  have hB' : MemLp coord0 2 η' := hη'.memLp_coord0 hne' (fun j n => hC _ n)
  obtain ⟨σac, σr, hσ, hac, hrat⟩ := hWI (fun j => N (χ j)) (fun j => u (χ j)) hNχ
    ⟨C, fun j n => hC _ n⟩ (fun j => hmult _) η' hη' hS' hB'
  have hAC' := hS3 _ (koopman hS') (hB'.toLp coord0) σac σr hσ hac hrat
  -- domination
  have hle : η ≤ ENNReal.ofReal c⁻¹ • η' :=
    weightLimit_le_smul hηχ hη' (fun j => hlo _) (fun j => hhi _) hc (hcw.filter_mono hχt)
  have hK : ENNReal.ofReal c⁻¹ ≠ ∞ := ENNReal.ofReal_ne_top
  set Φ := lpRestrict hK hle with hΦ
  set B' : Lp ℂ 2 η' := hB'.toLp coord0 with hB'def
  set a' : Lp ℂ 2 η' := B' - rationalProjection (koopman hS') B' with ha'
  set r' : Lp ℂ 2 η' := rationalProjection (koopman hS') B' with hr'
  have hΦB : Φ B' = hB.toLp coord0 := lpRestrict_toLp hK hle hB' hB
  -- the absolutely continuous part
  have haAC : HasACSpectrum (koopman hS) (Φ a') := by
    have hmem : MemLp (a' : Seq2 → ℂ) 2 η := (Lp.memLp a').of_measure_le_smul hK hle
    have h1 : HasACSpectrum (koopman hS') ((Lp.memLp a').toLp (a' : Seq2 → ℂ)) := by
      rw [Lp.toLp_coeFn]; exact hAC'
    have := hasACSpectrum_of_le_smul hD hHg hS hS' hK hle hmem (Lp.memLp a') h1
    rwa [hΦ, lpRestrict_apply]
  -- the rational part
  have hr : Φ r' ∈ rationalEigenspan (koopman hS) :=
    lpRestrict_mem_rationalEigenspan hK hle hS hS'
      ((rationalEigenspan (koopman hS')).starProjection_apply_mem B')
  have hsplit : hB.toLp coord0 = Φ a' + Φ r' := by
    rw [← map_add, ha', hr', sub_add_cancel, hΦB]
  rw [hsplit, map_add, rationalProjection_eq_zero_of_hasACSpectrum haAC,
    rationalProjection_eq_self hr, zero_add, add_sub_cancel_right]
  exact haAC

end

end GelfondSarnak.Morphic
