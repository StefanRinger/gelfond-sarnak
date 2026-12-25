import GelfondSarnak.LocalLaws.BergmanFinalCost
import GelfondSarnak.LocalLaws.BergmanMoments
import GelfondSarnak.LocalLaws.ToolsCentralLarge

/-!
# Completion of `cllt:bg`, the central comparison

Paper, `pisot-laws.tex`, proof "Completion of Theorem `cllt:bg`": "Apply Lemma
`a:central-comparison` with `(X, Y, χ, a) = (Z, Z_m^*, 1, 1)`, `Δ₀ = 0`,
`Δ_j ≪ (CL)^j exp(−c(log L)³)` from Lemma `cllt:bgcompare`, and the even model bound
(cllt:bgmom). The same comparison includes the unweighted even moment. Its first error regime
applies with `M = 6`, since `2⌈C₁ log L⌉ ≤ (log L)²` for every fixed `C₁` and large `L`, and
`m ≍ L`. Consequently `E_X e(θZ) = E e(θZ_m^*) + O(|θ|L^{−6})` for `|θ| ≤ T₀`."

The comparison lemma `cllt:bgcompare` (`BergmanCompareStatement`) is a hypothesis here.

* `bgPt`: finite weighted point masses (generalizing `ostPtMeasure`, `LocalLaws/OstReadout.lean`);
* `bgModQ m`: the law of `Z_m^*` as a probability measure on `ℝ`;
* `bgSmp primes X`: the uniform probability measure on the sample;
* `bg_central_apply`: the displayed consequence.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration Real MeasureTheory Filter

/-! ## The additive character (copies of `ost_eR_norm`, `ost_norm_eR_sub_one`; `bg_eR_add` is in
`BergmanMainC`) -/

theorem bg_eR_norm (x : ℝ) : ‖eR x‖ = 1 := by
  unfold eR; rw [Complex.norm_exp]; simp

theorem bg_norm_eR_sub_one (x : ℝ) : ‖eR x - 1‖ ≤ 2 * Real.pi * |x| := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * x)
  have he : eR x = Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) := by
    unfold eR; congr 1; push_cast; ring
  rw [he]
  refine h.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]

theorem bg_norm_eR_sub (x y : ℝ) : ‖eR x - eR y‖ ≤ 2 * Real.pi * |x - y| := by
  have h : eR x - eR y = eR y * (eR (x - y) - 1) := by
    rw [mul_sub, ← bg_eR_add, mul_one]; congr 2; ring
  rw [h, norm_mul, bg_eR_norm, one_mul]
  exact bg_norm_eR_sub_one _

/-! ## Finite weighted point masses -/

/-- `∑_{k ∈ s} w_k δ_{Y_k}` (a generalization of `ostPtMeasure`, `LocalLaws/OstReadout.lean`). -/
def bgPt {ι Ω : Type} [MeasurableSpace Ω] (s : Finset ι) (wt : ι → ℝ) (Y : ι → Ω) : Measure Ω :=
  ∑ k ∈ s, ENNReal.ofReal (wt k) • Measure.dirac (Y k)

theorem bg_pt_integrable {ι Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {E : Type} [NormedAddCommGroup E] (s : Finset ι) (wt : ι → ℝ) (Y : ι → Ω) (f : Ω → E) :
    Integrable f (bgPt s wt Y) := by
  unfold bgPt
  exact integrable_finsetSum_measure.mpr fun n _ =>
    (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top

theorem bg_pt_integral {ι Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) {wt : ι → ℝ} (hwt : ∀ k ∈ s, 0 ≤ wt k) (Y : ι → Ω) (g : Ω → E) :
    ∫ x, g x ∂(bgPt s wt Y) = ∑ k ∈ s, wt k • g (Y k) := by
  unfold bgPt
  rw [integral_finsetSum_measure (fun n _ => Integrable.smul_measure
    (integrable_dirac enorm_lt_top) ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hwt n hn)]

theorem bg_pt_univ {ι Ω : Type} [MeasurableSpace Ω] (s : Finset ι) {wt : ι → ℝ}
    (hwt : ∀ k ∈ s, 0 ≤ wt k) (Y : ι → Ω) :
    bgPt s wt Y Set.univ = ENNReal.ofReal (∑ k ∈ s, wt k) := by
  unfold bgPt
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [ENNReal.ofReal_sum_of_nonneg hwt]

/-! ## The model law -/

theorem bgChainMass_nonneg : ∀ (m : ℕ) (v : Fin 19) (c : ℕ), 0 ≤ bgChainMass m v c
  | 0, v, c => by
    unfold bgChainMass
    split_ifs
    · exact (bgModelChain_holds.2.2.2.1 v).le
    · exact le_rfl
  | m + 1, v, c => by
    unfold bgChainMass
    apply List.sum_nonneg
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨e, -, rfl⟩ := hx
    split_ifs
    · exact mul_nonneg (bgChainMass_nonneg m _ _) (bg_edgeProb_pos e).le
    · exact le_rfl

theorem bg_model_total (m : ℕ) : bgModelExpect m (fun _ => 1) = 1 := by
  rw [bg_expect_eq]
  exact bgGraph.pathExpect_const bgModelChain_holds.2.2.2.2.1 m 1

/-- The law of `Z_m^*` on `ℝ`. -/
def bgModQ (m : ℕ) : Measure ℝ :=
  bgPt (Finset.univ ×ˢ Finset.range (4 * m + 1)) (fun p : Fin 19 × ℕ => bgChainMass m p.1 p.2)
    (fun p => (p.2 : ℝ) - 2 * bgMu * m)

theorem bg_modQ_integral_R (m : ℕ) (f : ℝ → ℝ) : ∫ y, f y ∂(bgModQ m) = bgModelExpect m f := by
  unfold bgModQ
  rw [bg_pt_integral _ (fun p _ => bgChainMass_nonneg m p.1 p.2), Finset.sum_product]
  rfl

theorem bg_modQ_integral_C (m : ℕ) (F : ℝ → ℂ) :
    ∫ y, F y ∂(bgModQ m) = bgModelExpectC m F := by
  unfold bgModQ
  rw [bg_pt_integral _ (fun p _ => bgChainMass_nonneg m p.1 p.2), Finset.sum_product]
  unfold bgModelExpectC
  simp only [Complex.real_smul]

instance bg_modQ_prob (m : ℕ) : IsProbabilityMeasure (bgModQ m) := by
  constructor
  unfold bgModQ
  rw [bg_pt_univ _ (fun p _ => bgChainMass_nonneg m p.1 p.2), Finset.sum_product]
  have h := bg_model_total m
  unfold bgModelExpect at h
  simp only [mul_one] at h
  rw [h, ENNReal.ofReal_one]

/-! ## The sample -/

/-- The uniform probability measure on the sample. -/
def bgSmp (primes : Bool) (X : ℝ) : Measure ℕ :=
  bgPt (bgSample primes X) (fun _ => 1 / bgSampleSize primes X) id

theorem bg_sample_mem {primes : Bool} {X : ℝ} {n : ℕ} (hn : n ∈ bgSample primes X) :
    1 ≤ n ∧ n ≤ ⌊X⌋₊ := by
  unfold bgSample at hn
  split_ifs at hn
  · exact Finset.mem_Icc.1 (Finset.mem_filter.1 hn).1
  · exact Finset.mem_Icc.1 hn

theorem bg_sample_pos (primes : Bool) {X : ℝ} (hX : 2 ≤ X) : 0 < (bgSample primes X).card := by
  apply Finset.card_pos.2
  refine ⟨2, ?_⟩
  have h2 : 2 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX)
  unfold bgSample
  split_ifs
  · exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by norm_num, h2⟩, Nat.prime_two⟩
  · exact Finset.mem_Icc.2 ⟨by norm_num, h2⟩

theorem bg_smp_integral_C (primes : Bool) (X : ℝ) (f : ℕ → ℂ) :
    ∫ n, f n ∂(bgSmp primes X) = (∑ n ∈ bgSample primes X, f n) / (bgSampleSize primes X : ℂ) := by
  unfold bgSmp
  rw [bg_pt_integral _ (fun _ _ => by unfold bgSampleSize; positivity), Finset.sum_div]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Complex.real_smul]; push_cast; simp [div_eq_inv_mul]

theorem bg_smp_integral_R (primes : Bool) (X : ℝ) (f : ℕ → ℝ) :
    ∫ n, f n ∂(bgSmp primes X) = (∑ n ∈ bgSample primes X, f n) / bgSampleSize primes X := by
  unfold bgSmp
  rw [bg_pt_integral _ (fun _ _ => by unfold bgSampleSize; positivity), Finset.sum_div]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [smul_eq_mul]; simp [div_eq_inv_mul]

theorem bg_smp_prob (primes : Bool) {X : ℝ} (hX : 2 ≤ X) : IsProbabilityMeasure (bgSmp primes X) := by
  constructor
  unfold bgSmp
  rw [bg_pt_univ _ (fun _ _ => by unfold bgSampleSize; positivity)]
  have hpos : (0 : ℝ) < bgSampleSize primes X := by
    unfold bgSampleSize; exact_mod_cast bg_sample_pos primes hX
  rw [Finset.sum_const, nsmul_eq_mul]
  unfold bgSampleSize at hpos ⊢
  rw [mul_one_div, div_self hpos.ne', ENNReal.ofReal_one]

/-! ## Size conditions for large `L` -/

theorem bg_w_le (a k : ℝ) (ha : 0 < a) : ∀ᶠ L in atTop, k * ((bgW L : ℝ) + 1) ≤ L ^ a := by
  have hk : 0 < |k| + 1 := by positivity
  have h1 := (isLittleO_log_rpow_rpow_atTop 7 ha).bound (c := 1 / (2 * (|k| + 1))) (by positivity)
  have h2 := (tendsto_rpow_atTop ha).eventually_ge_atTop (4 * (|k| + 1))
  filter_upwards [h1, h2, eventually_ge_atTop 1] with L h1 h2 h3
  have hlog : 0 ≤ Real.log L := Real.log_nonneg h3
  have hLa : 0 ≤ L ^ a := by positivity
  have e7 : Real.log L ^ (7 : ℝ) = Real.log L ^ (7 : ℕ) := by
    rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [e7, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg hLa] at h1
  have hw : (bgW L : ℝ) ≤ Real.log L ^ 7 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hku : |k| * Real.log L ^ 7 ≤ L ^ a / 2 := by
    have := mul_le_mul_of_nonneg_left h1 (abs_nonneg k)
    calc |k| * Real.log L ^ 7 ≤ |k| * (1 / (2 * (|k| + 1)) * L ^ a) := this
      _ = L ^ a / 2 * (|k| / (|k| + 1)) := by field_simp
      _ ≤ L ^ a / 2 * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_one hk]; linarith
      _ = L ^ a / 2 := mul_one _
  calc k * ((bgW L : ℝ) + 1) ≤ |k| * ((bgW L : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right (le_abs_self k) (by positivity)
    _ ≤ |k| * (Real.log L ^ 7 + 2) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg k)
    _ ≤ L ^ a := by nlinarith [abs_nonneg k]

theorem bg_logpow_le (n : ℕ) (k : ℝ) : ∀ᶠ L in atTop, k * Real.log L ^ n ≤ L := by
  have hk : 0 < |k| + 1 := by positivity
  have h1 := (isLittleO_pow_log_id_atTop (n := n)).bound (c := 1 / (|k| + 1)) (by positivity)
  filter_upwards [h1, eventually_ge_atTop 0] with L h1 h2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_nonneg h2] at h1
  calc k * Real.log L ^ n ≤ |k| * |Real.log L ^ n| := by
        rw [← abs_mul]; exact le_abs_self _
    _ ≤ |k| * (1 / (|k| + 1) * L) := mul_le_mul_of_nonneg_left h1 (abs_nonneg k)
    _ = L * (|k| / (|k| + 1)) := by field_simp
    _ ≤ L * 1 := by
        apply mul_le_mul_of_nonneg_left _ h2
        rw [div_le_one hk]; linarith
    _ = L := mul_one _

theorem bg_order_eventually {C₁ : ℝ} (hC₁ : 0 < C₁) :
    ∀ᶠ L in atTop, 1 ≤ centralOrder C₁ L ∧ (2 * centralOrder C₁ L : ℝ) ≤ Real.log L ^ 2 := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (2 * C₁ + 2)] with L hL
  have hlog : 1 ≤ Real.log L := by linarith
  unfold centralOrder
  refine ⟨Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne', ?_⟩
  have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ C₁ * Real.log L)
  nlinarith

theorem bg_L_large (P : Polynomial ℚ) (hP1 : 1 ≤ P.natDegree) (L₁ : ℝ) :
    ∃ X₁ : ℝ, 2 ≤ X₁ ∧ ∀ X : ℝ, X₁ ≤ X → L₁ ≤ bgL P X := by
  refine ⟨max 2 (goldenRatio ^ L₁), le_max_left _ _, fun X hX => ?_⟩
  have hX2 : 2 ≤ X := le_trans (le_max_left _ _) hX
  have hX0 : 0 < X := by linarith
  have h1 : L₁ ≤ Real.logb goldenRatio X :=
    (Real.le_logb_iff_rpow_le one_lt_goldenRatio hX0).2 (le_trans (le_max_right _ _) hX)
  have h0 : 0 ≤ Real.logb goldenRatio X := Real.logb_nonneg one_lt_goldenRatio (by linarith)
  have hs : (1 : ℝ) ≤ P.natDegree := by exact_mod_cast hP1
  unfold bgL
  nlinarith

/-- `1 ≤ m ≤ L` once `4(w + 1) ≤ L`. -/
theorem bg_central_card_bounds {L : ℝ} (hw : 4 * ((bgW L : ℝ) + 1) ≤ L) :
    1 ≤ (bgCentralPairs L).card ∧ ((bgCentralPairs L).card : ℝ) ≤ L := by
  have hw0 : (0 : ℝ) ≤ bgW L := Nat.cast_nonneg _
  obtain ⟨h1, h2⟩ := bg_central_count (by linarith : (0 : ℝ) ≤ L)
  rw [abs_le] at h1
  constructor
  · by_contra h
    have h0 : (bgCentralPairs L).card = 0 := by omega
    rw [h0] at h1
    push_cast at h1
    linarith
  · linarith

/-! ## The central comparison -/

/-- Paper, completion of `cllt:bg`: `E_X e(θZ) = E e(θZ_m^*) + O(|θ|L^{−6})` for
`|θ| ≤ K√(log L/L)`, from Lemma `a:central-comparison` (`centralComparisonConsequence_holds`), Lemma
`cllt:bgcompare` (hypothesis) and (cllt:bgmom). -/
theorem bg_central_apply (hC : BergmanCompareStatement) {P : Polynomial ℚ}
    (hPint : IntegerValued P) (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    {K : ℝ} (hK : 0 < K) :
    ∃ A X₀ : ℝ, 2 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ (primes : Bool) (t : ℝ),
      |t| ≤ K * Real.sqrt (Real.log (bgL P X) / bgL P X) →
      ‖(∑ n ∈ bgSample primes X, eR (t * bgCentralZ P X n)) / (bgSampleSize primes X : ℂ) -
          bgModelExpectC (bgCentralPairs (bgL P X)).card (fun z => eR (t * z))‖ ≤
        A * |t| * bgL P X ^ (-(6 : ℝ)) := by
  obtain ⟨c, Cc, Xc, hc, hCc, hcmp⟩ := hC P hPint hP1 hlead
  obtain ⟨CM, ξ, δ, KM, hCM, hξ, hξ1, hδ, hKM, hmom, -⟩ := bgModelMoments_holds
  set C' := max Cc CM with hC'def
  have hC'pos : 0 < C' := lt_of_lt_of_le hCc (le_max_left _ _)
  obtain ⟨C₁₀, hC₁₀⟩ := centralComparisonConsequence_holds K 6 C' c hK (by norm_num) hC'pos hc
  set C₁ := max C₁₀ 1 with hC₁def
  have hC₁ : 0 < C₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨A, L₀, hcc⟩ := hC₁₀ C₁ (le_max_left _ _)
  have hev : ∀ᶠ L in atTop, L₀ ≤ L ∧ 1 ≤ L ∧
      (1 ≤ centralOrder C₁ L ∧ (2 * centralOrder C₁ L : ℝ) ≤ Real.log L ^ 2) ∧
      4 * ((bgW L : ℝ) + 1) ≤ L ^ (1 : ℝ) :=
    (eventually_ge_atTop L₀).and ((eventually_ge_atTop 1).and
      ((bg_order_eventually hC₁).and (bg_w_le 1 4 one_pos)))
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 hev
  obtain ⟨X₁, hX₁2, hX₁⟩ := bg_L_large P hP1 L₁
  refine ⟨A, max X₁ Xc, le_trans hX₁2 (le_max_left _ _), fun X hX primes t ht => ?_⟩
  have hX2 : 2 ≤ X := le_trans hX₁2 (le_trans (le_max_left _ _) hX)
  have hXc : Xc ≤ X := le_trans (le_max_right _ _) hX
  obtain ⟨hL0, hL1, ⟨hr1, hr2⟩, hwL⟩ := hL₁ (bgL P X) (hX₁ X (le_trans (le_max_left _ _) hX))
  rw [Real.rpow_one] at hwL
  have hcmpX := hcmp X hXc primes
  generalize hLdef : bgL P X = L at hL0 hL1 hr1 hr2 hwL hcmpX ht ⊢
  obtain ⟨hm1, hmL⟩ := bg_central_card_bounds hwL
  have hmL' := hm1
  generalize hmdef : (bgCentralPairs L).card = m at hm1 hmL hcmpX ⊢
  set r := centralOrder C₁ L with hr
  have hNpos := bg_sample_pos primes hX2
  have hP := bg_smp_prob primes hX2
  have hYm : (∫ y, |id y| ^ (2 * r) ∂(bgModQ m)) ≤ 4 * (C' * L) ^ r * (r.factorial : ℝ) := by
    rw [bg_modQ_integral_R]
    refine (hmom m r hm1 hr1).trans ?_
    have hCM' : CM ≤ C' := le_max_right _ _
    have h0 : 0 ≤ CM * m := by positivity
    have : CM * m ≤ C' * L := mul_le_mul hCM' hmL (Nat.cast_nonneg _) hC'pos.le
    gcongr
  have hreg : ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ Real.log L ^ 2 →
      |bgSampleMoment P primes X j - bgModelMoment m j| ≤ centralRegimeOne C' c L j := by
    intro j hj1 hj2
    refine (hcmpX j hj1 hj2).trans ?_
    unfold centralRegimeOne
    have hCc' : Cc ≤ C' := le_max_left _ _
    have : Cc * L ≤ C' * L := mul_le_mul_of_nonneg_right hCc' (by linarith)
    have h0 : 0 ≤ Cc * L := by positivity
    gcongr
    exact le_of_eq (by ring_nf)
  have hmomS : ∀ j : ℕ, ∫ n, bgCentralZ P X n ^ j ∂(bgSmp primes X) = bgSampleMoment P primes X j := by
    intro j; rw [bg_smp_integral_R]; rfl
  have hmomQ : ∀ j : ℕ, ∫ y, id y ^ j ∂(bgModQ m) = bgModelMoment m j := by
    intro j; rw [bg_modQ_integral_R]; rfl
  have hErr : CentralMomentErrors (bgSmp primes X) (bgModQ m) (fun n => bgCentralZ P X n) id
      (fun _ => (1 : ℂ)) 1 r (centralRegimeOne C' c L) := by
    refine ⟨fun j hj1 hj2 => ?_, ?_⟩
    · have hjL : (j : ℝ) ≤ Real.log L ^ 2 := by
        have : (j : ℝ) ≤ 2 * r := by exact_mod_cast hj2.le
        linarith
      have e1 : ∫ n, (1 : ℂ) * ((bgCentralZ P X n ^ j : ℝ) : ℂ) ∂(bgSmp primes X) =
          ((bgSampleMoment P primes X j : ℝ) : ℂ) := by
        simp only [one_mul]
        rw [integral_complex_ofReal, hmomS]
      rw [e1, hmomQ, one_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact hreg j hj1 hjL
    · rw [hmomS, hmomQ]
      exact hreg (2 * r) (by omega) (by exact_mod_cast hr2)
  have hres := hcc L hL0 ℕ ℝ (bgSmp primes X) (bgModQ m) (fun n => bgCentralZ P X n) id
    (fun _ => (1 : ℂ)) 1 (measurable_of_countable _).aemeasurable measurable_id.aemeasurable
    aestronglyMeasurable_const (fun _ => by simp) (by simp)
    (bg_pt_integrable _ _ _ _) (bg_pt_integrable _ _ _ _) hYm (Or.inl hErr) t ht
  have hone : ∫ _n, (1 : ℂ) ∂(bgSmp primes X) = 1 := by simp
  rw [hone, sub_self, norm_zero, zero_add, one_mul] at hres
  simp only [one_mul, id] at hres
  rw [bg_smp_integral_C, bg_modQ_integral_C] at hres
  simp only [← eR_eq_e] at hres
  exact hres

end GelfondSarnak.LocalLaws
