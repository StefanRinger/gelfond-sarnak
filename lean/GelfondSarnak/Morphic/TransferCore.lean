import GelfondSarnak.Morphic.PairLimits
import GelfondSarnak.Morphic.PrimeTransfer
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# The transfer on the invariant model (Appendix E, proof of `d:ac-transfer`)

Apply `a:prime-transfer` to `w_n = 1_{I_N}(n) F_j(x_{N,n})` and `b = conj b_N`, pass to the
limit `N → ∞` with the full limit `ρ`, `d:multiples-marginal` and the pair limits `τ_{p,q}`,
then remove the continuous approximation `F_j → F` in `L²(ν)`, and only then enlarge the
finite prime set, using `∑ 1/p = ∞`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace BoundedContinuousFunction ENNReal
  NNReal

/-! ### `L²` lemmas -/

section LpHelpers

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- `∫ conj(G(y)) F(x) dτ` as an inner product of pullbacks along the projections. -/
theorem inner_comp_fst_snd (τ : Measure (X × Y)) {F : X → ℂ} {G : Y → ℂ}
    (hF : MemLp F 2 (τ.map Prod.fst)) (hG : MemLp G 2 (τ.map Prod.snd)) :
    ⟪Lp.compMeasurePreserving Prod.snd (⟨measurable_snd, rfl⟩ :
        MeasurePreserving Prod.snd τ (τ.map Prod.snd)) (hG.toLp G),
      Lp.compMeasurePreserving Prod.fst (⟨measurable_fst, rfl⟩ :
        MeasurePreserving Prod.fst τ (τ.map Prod.fst)) (hF.toLp F)⟫_ℂ =
      ∫ z, conj (G z.2) * F z.1 ∂τ := by
  have mps : MeasurePreserving Prod.snd τ (τ.map Prod.snd) := ⟨measurable_snd, rfl⟩
  have mpf : MeasurePreserving Prod.fst τ (τ.map Prod.fst) := ⟨measurable_fst, rfl⟩
  rw [MeasureTheory.L2.inner_def]
  have h1 := Lp.coeFn_compMeasurePreserving (hG.toLp G) mps
  have h2 := Lp.coeFn_compMeasurePreserving (hF.toLp F) mpf
  have h3 : (hG.toLp G) ∘ Prod.snd =ᵐ[τ] G ∘ Prod.snd :=
    (MemLp.coeFn_toLp hG).comp_tendsto mps.quasiMeasurePreserving.tendsto_ae
  have h4 : (hF.toLp F) ∘ Prod.fst =ᵐ[τ] F ∘ Prod.fst :=
    (MemLp.coeFn_toLp hF).comp_tendsto mpf.quasiMeasurePreserving.tendsto_ae
  refine integral_congr_ae ?_
  filter_upwards [h1, h2, h3, h4] with z hz1 hz2 hz3 hz4
  rw [hz1, hz2, RCLike.inner_apply]
  simp only [Function.comp_apply] at hz3 hz4 ⊢
  rw [hz3, hz4, mul_comm]

/-- `‖F‖²_{L²} = ∫ ‖F‖²`. -/
theorem norm_toLp_sq {μ : Measure X} {F : X → ℂ} (hF : MemLp F 2 μ) :
    ‖hF.toLp F‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 ∂μ := by
  have h1 : ⟪hF.toLp F, hF.toLp F⟫_ℂ = ((∫ x, ‖F x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [MeasureTheory.L2.inner_def, show ((∫ x, ‖F x‖ ^ 2 ∂μ : ℝ) : ℂ) =
      ∫ x, ((‖F x‖ ^ 2 : ℝ) : ℂ) ∂μ from integral_ofReal.symm]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hF] with x hx
    rw [hx, RCLike.inner_apply, Complex.mul_conj']
    push_cast
    rfl
  have h2 := norm_sq_eq_re_inner (𝕜 := ℂ) (hF.toLp F)
  rw [h2, h1]
  simp

/-- `L²(ν)`-convergence transfers to `L²(μ)` when `μ ≤ K ν`. -/
theorem tendsto_toLp_of_le_smul {μ ν : Measure X} {K : ℝ≥0∞} (hK : K ≠ ∞) (hle : μ ≤ K • ν)
    {F : ℕ → X → ℂ} {G : X → ℂ} (hF : ∀ j, MemLp (F j) 2 ν) (hG : MemLp G 2 ν)
    (hlim : Tendsto (fun j => eLpNorm (F j - G) 2 ν) atTop (𝓝 0)) :
    Tendsto (fun j => ((hF j).of_measure_le_smul hK hle).toLp (F j)) atTop
      (𝓝 ((hG.of_measure_le_smul hK hle).toLp G)) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
  have hb : ∀ j, eLpNorm (F j - G) 2 μ ≤ K ^ (1 / (2 : ℝ≥0∞)).toReal * eLpNorm (F j - G) 2 ν :=
    fun j => eLpNorm_le_of_measure_le_smul hle
  have h0 : Tendsto (fun j => K ^ (1 / (2 : ℝ≥0∞)).toReal * eLpNorm (F j - G) 2 ν) atTop
      (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := K ^ (1 / (2 : ℝ≥0∞)).toReal) hlim
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hK))
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun j => bot_le) hb

/-- `∫ conj(G(y)) F(x) dτ` is continuous in `F ∈ L²(ν)` when `τ_X ≤ K ν`. -/
theorem tendsto_integral_conj_mul {ν : Measure X} (τ : Measure (X × Y)) {K : ℝ≥0∞}
    (hK : K ≠ ∞) (hle : τ.map Prod.fst ≤ K • ν) {G : Y → ℂ} (hG : MemLp G 2 (τ.map Prod.snd))
    {F : ℕ → X → ℂ} {H : X → ℂ} (hF : ∀ k, MemLp (F k) 2 ν) (hH : MemLp H 2 ν)
    (hlim : Tendsto (fun k => eLpNorm (F k - H) 2 ν) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ z, conj (G z.2) * F k z.1 ∂τ) atTop
      (𝓝 (∫ z, conj (G z.2) * H z.1 ∂τ)) := by
  have mpf : MeasurePreserving Prod.fst τ (τ.map Prod.fst) := ⟨measurable_fst, rfl⟩
  have h1 := tendsto_toLp_of_le_smul hK hle hF hH hlim
  have h2 := ((Lp.compMeasurePreservingₗᵢ ℂ Prod.fst mpf).continuous.tendsto _).comp h1
  have h3 := (tendsto_const_nhds (x := Lp.compMeasurePreserving Prod.snd
    (⟨measurable_snd, rfl⟩ : MeasurePreserving Prod.snd τ (τ.map Prod.snd))
      (hG.toLp G))).inner (𝕜 := ℂ) h2
  rw [← inner_comp_fst_snd τ (hH.of_measure_le_smul hK hle) hG]
  refine h3.congr fun k => ?_
  rw [← inner_comp_fst_snd τ ((hF k).of_measure_le_smul hK hle) hG]
  rfl

/-- `∫ F(x) conj(F(y)) dτ` is continuous in `F ∈ L²(ν)` when both marginals of `τ` are
`≤ K ν`. -/
theorem tendsto_integral_mul_conj {ν : Measure X} (τ : Measure (X × X)) {K : ℝ≥0∞}
    (hK : K ≠ ∞) (h1 : τ.map Prod.fst ≤ K • ν) (h2 : τ.map Prod.snd ≤ K • ν)
    {F : ℕ → X → ℂ} {H : X → ℂ} (hF : ∀ k, MemLp (F k) 2 ν) (hH : MemLp H 2 ν)
    (hlim : Tendsto (fun k => eLpNorm (F k - H) 2 ν) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ z, F k z.1 * conj (F k z.2) ∂τ) atTop
      (𝓝 (∫ z, H z.1 * conj (H z.2) ∂τ)) := by
  have mpf : MeasurePreserving Prod.fst τ (τ.map Prod.fst) := ⟨measurable_fst, rfl⟩
  have mps : MeasurePreserving Prod.snd τ (τ.map Prod.snd) := ⟨measurable_snd, rfl⟩
  have hf := ((Lp.compMeasurePreservingₗᵢ ℂ Prod.fst mpf).continuous.tendsto _).comp
    (tendsto_toLp_of_le_smul hK h1 hF hH hlim)
  have hs := ((Lp.compMeasurePreservingₗᵢ ℂ Prod.snd mps).continuous.tendsto _).comp
    (tendsto_toLp_of_le_smul hK h2 hF hH hlim)
  have h3 := hs.inner (𝕜 := ℂ) hf
  have e : ∀ G : X → ℂ, ∫ z, G z.1 * conj (G z.2) ∂τ = ∫ z, conj (G z.2) * G z.1 ∂τ :=
    fun G => integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
  rw [e, ← inner_comp_fst_snd τ (hH.of_measure_le_smul hK h1) (hH.of_measure_le_smul hK h2)]
  refine h3.congr fun k => ?_
  rw [e, ← inner_comp_fst_snd τ ((hF k).of_measure_le_smul hK h1)
    ((hF k).of_measure_le_smul hK h2)]
  rfl

/-- `∫ ‖F‖² dμ` is continuous in `F ∈ L²(ν)` when `μ ≤ K ν`. -/
theorem tendsto_integral_norm_sq {μ ν : Measure X} {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hle : μ ≤ K • ν) {F : ℕ → X → ℂ} {H : X → ℂ} (hF : ∀ k, MemLp (F k) 2 ν)
    (hH : MemLp H 2 ν) (hlim : Tendsto (fun k => eLpNorm (F k - H) 2 ν) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, ‖F k x‖ ^ 2 ∂μ) atTop (𝓝 (∫ x, ‖H x‖ ^ 2 ∂μ)) := by
  have h1 := ((continuous_norm.tendsto _).comp
    (tendsto_toLp_of_le_smul hK hle hF hH hlim)).pow 2
  rw [← norm_toLp_sq (hH.of_measure_le_smul hK hle)]
  refine h1.congr fun k => ?_
  simp only [Function.comp_apply]
  exact norm_toLp_sq _

theorem le_smul_trans {μ ρ ν : Measure X} {a b : ℝ≥0∞} (h1 : μ ≤ a • ρ) (h2 : ρ ≤ b • ν) :
    μ ≤ (a * b) • ν := by
  rw [Measure.le_iff'] at h1 h2 ⊢
  intro s
  have e1 := h1 s
  have e2 := h2 s
  rw [Measure.smul_apply, smul_eq_mul] at e1 e2 ⊢
  calc μ s ≤ a * ρ s := e1
    _ ≤ a * (b * ν s) := by gcongr
    _ = a * b * ν s := (mul_assoc _ _ _).symm

/-- On a probability space, `∫ ‖F‖ ≤ (∫ ‖F‖²)^{1/2}`. -/
theorem integral_norm_le_sqrt [TopologicalSpace X] [OpensMeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (F : X →ᵇ ℂ) :
    ∫ x, ‖F x‖ ∂μ ≤ Real.sqrt (∫ x, ‖F x‖ ^ 2 ∂μ) := by
  set m := ∫ x, ‖F x‖ ∂μ with hm
  have i1 : Integrable (fun x => ‖F x‖) μ := F.integrable μ |>.norm
  have i2 : Integrable (fun x => ‖F x‖ ^ 2) μ := by
    refine MemLp.integrable_norm_pow ?_ two_ne_zero
    exact MemLp.of_bound F.continuous.aestronglyMeasurable ‖F‖
      (Eventually.of_forall fun x => F.norm_coe_le_norm x)
  have h0 : 0 ≤ ∫ x, (‖F x‖ - m) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have hexp : ∫ x, (‖F x‖ - m) ^ 2 ∂μ = ∫ x, ‖F x‖ ^ 2 ∂μ - m ^ 2 := by
    have e : ∀ x, (‖F x‖ - m) ^ 2 = ‖F x‖ ^ 2 - (2 * m * ‖F x‖ - m ^ 2) := fun x => by ring
    simp_rw [e]
    have i3 : Integrable (fun x => 2 * m * ‖F x‖ - m ^ 2) μ :=
      (i1.const_mul _).sub (integrable_const _)
    rw [integral_sub i2 i3,
      integral_sub (i1.const_mul (2 * m)) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul, ← hm]
    ring
  rw [hexp] at h0
  exact (le_abs_self m).trans (Real.abs_le_sqrt (by linarith))

end LpHelpers

/-- Bounded continuous functions approximate every `F ∈ L²(ν)`. -/
theorem exists_bcf_tendsto {X : Type*} [TopologicalSpace X] [NormalSpace X] [MeasurableSpace X]
    [BorelSpace X] {ν : Measure X} [IsFiniteMeasure ν] [ν.WeaklyRegular] {F : X → ℂ}
    (hF : MemLp F 2 ν) :
    ∃ G : ℕ → (X →ᵇ ℂ), Tendsto (fun j => eLpNorm (⇑(G j) - F) 2 ν) atTop (𝓝 0) := by
  have hdense := BoundedContinuousFunction.toLp_denseRange (E := ℂ) (μ := ν) (𝕜 := ℂ) (p := 2)
    (by norm_num)
  have hseq : ∀ j : ℕ, ∃ g : X →ᵇ ℂ,
      dist (hF.toLp F) (BoundedContinuousFunction.toLp (E := ℂ) 2 ν ℂ g) < 1 / (j + 1) :=
    fun j => Metric.denseRange_iff.mp hdense _ _ (by positivity)
  choose G hG using hseq
  refine ⟨G, ?_⟩
  have hconv : Tendsto (fun j => BoundedContinuousFunction.toLp (E := ℂ) 2 ν ℂ (G j)) atTop
      (𝓝 (hF.toLp F)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun j => dist_nonneg) (fun j => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [dist_comm]
    exact (hG j).le
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hconv
  refine hconv.congr fun j => ?_
  apply eLpNorm_congr_ae
  filter_upwards [BoundedContinuousFunction.coeFn_toLp (E := ℂ) 2 ν ℂ (G j),
    MemLp.coeFn_toLp hF] with x h1 h2
  simp only [Pi.sub_apply, h1, h2]

/-! ### The finite inequality at each scale -/

theorem sum_filter_dvd_Icc_div {M : Type*} [AddCommMonoid M] {N k : ℕ} (hk : 0 < k)
    (f : ℕ → M) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n => k ∣ n), f n =
      ∑ m ∈ Finset.Icc 1 (N / k), f (k * m) := by
  rw [← Finset.sum_image (f := f) (g := fun m => k * m)
    (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hk h)]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, m, rfl⟩
    refine ⟨m, ⟨?_, ?_⟩, rfl⟩
    · rcases Nat.eq_zero_or_pos m with h | h
      · simp [h] at h1
      · exact h
    · exact (Nat.le_div_iff_mul_le hk).mpr (by rw [mul_comm]; exact h2)
  · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
    refine ⟨⟨le_trans h1 (Nat.le_mul_of_pos_left m hk), ?_⟩, dvd_mul_right k m⟩
    have := (Nat.le_div_iff_mul_le hk).mp h2
    rw [mul_comm]
    exact this

variable {P : MorphicPresentation}

/-- `a:prime-transfer` applied to `w_n = 1_{I_N}(n) F(x_{N,n})` and `b = conj b_N`, with the
four quantities bounded by expressions in `F` alone. -/
theorem prime_transfer_window (d : EmpiricalData P) (j : ℕ) (hN : 1 ≤ d.N j)
    (hwin : d.window j ⊆ Finset.Icc 1 (d.N j)) (Ps : Finset ℕ) (hPs : ∀ p ∈ Ps, p.Prime)
    {C : ℝ} (hC : 1 ≤ C) (hb : CoprimeMultiplicative fun n => conj (d.weight j n))
    (hbC : ∀ n, ‖d.weight j n‖ ≤ C) (F : P.SysPoint → ℂ) :
    primeV Ps * ‖((d.N j : ℂ))⁻¹ * ∑ n ∈ d.window j, conj (d.weight j n) * F (d.point j n)‖ ≤
      C * Real.sqrt (((d.N j : ℝ))⁻¹ * ∑ n ∈ Finset.Icc 1 (d.N j), ‖F (d.point j n)‖ ^ 2) *
          Real.sqrt (primeV Ps + ((Ps.card : ℝ) ^ 2 + 2 * Ps.card * primeV Ps) / d.N j) +
        (C + C ^ 2) * ∑ p ∈ Ps, ((d.N j : ℝ))⁻¹ *
          ∑ m ∈ Finset.Icc 1 (d.N j / p ^ 2), ‖F (d.point j (p ^ 2 * m))‖ +
        C ^ 2 * Real.sqrt (∑ p ∈ Ps, ((d.N j : ℝ))⁻¹ *
          ∑ m ∈ Finset.Icc 1 (d.N j / p), ‖F (d.point j (p * m))‖ ^ 2 +
          2 * ∑ p ∈ Ps, ∑ q ∈ Ps.filter (fun q => p < q),
            ‖((d.N j : ℂ))⁻¹ * ∑ m ∈ d.pairSet j p q,
              F (d.point j (p * m)) * conj (F (d.point j (q * m)))‖) := by
  classical
  set N := d.N j with hNdef
  set w : ℕ → ℂ := fun n => if n ∈ d.window j then F (d.point j n) else 0 with hwdef
  have hw : ∀ n, n ∉ Finset.Icc 1 N → w n = 0 := fun n hn => if_neg fun h => hn (hwin h)
  have hwF : ∀ n, ‖w n‖ ≤ ‖F (d.point j n)‖ := by
    intro n
    simp only [w]
    split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  have hpt := prime_transfer Ps hPs hN hC hb (fun n => by rw [Complex.norm_conj]; exact hbC n) hw
  have hS : ∑ n ∈ Finset.Icc 1 N, conj (d.weight j n) * w n =
      ∑ n ∈ d.window j, conj (d.weight j n) * F (d.point j n) := by
    simp only [w, mul_ite, mul_zero]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hwin]
  rw [hS] at hpt
  refine hpt.trans ?_
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  refine add_le_add (add_le_add ?_ ?_) ?_
  · -- the `L²` term
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC0) (Real.sqrt_nonneg _)
    refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact Finset.sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) (hwF n) 2
  · -- the square-divisible term
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← sum_filter_dvd_Icc_div (pow_pos (hPs p hp).pos 2) (fun n => ‖F (d.point j n)‖)]
    exact Finset.sum_le_sum fun n _ => hwF n
  · -- diagonal and off-diagonal terms
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (add_le_add ?_ (le_of_eq ?_)))
      (by positivity)
    · refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Finset.sum_le_sum fun m _ => pow_le_pow_left₀ (norm_nonneg _) (hwF _) 2
    · congr 1
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      congr 2
      rw [EmpiricalData.pairSet, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [w]
      split_ifs with h1 h2 h3 <;> simp_all

/-! ### The limit `N → ∞` for a bounded continuous observable -/

theorem IsFullLimit.tendsto_real {d : EmpiricalData P} {ρ : Measure P.SysPoint}
    (hρ : IsFullLimit d ρ) (g : P.SysPoint →ᵇ ℝ) :
    Tendsto (fun j => ((d.N j : ℝ))⁻¹ * ∑ n ∈ Finset.Icc 1 (d.N j), g (d.point j n)) atTop
      (𝓝 (∫ x, g x ∂ρ)) := by
  have h1 := hρ.2 (bcfOfReal g)
  have hint : ∫ x, bcfOfReal g x ∂ρ = ((∫ x, g x ∂ρ : ℝ) : ℂ) := integral_ofReal
  rw [hint] at h1
  have h2 := tendsto_re_of_ofReal (a := fun j => ((d.N j : ℝ))⁻¹ *
    ∑ n ∈ Finset.Icc 1 (d.N j), g (d.point j n)) (h1.congr fun j => by
      simp only [bcfOfReal_apply]; push_cast; rfl)
  simpa using h2

theorem tendsto_real_of_multiples {d : EmpiricalData P} {ρ : Measure P.SysPoint} {k : ℕ}
    (h : ∀ f : P.SysPoint →ᵇ ℂ, Tendsto (fun j => (k : ℂ) / d.N j *
      ∑ m ∈ Finset.Icc 1 (d.N j / k), f (d.point j (k * m))) atTop (𝓝 (∫ x, f x ∂ρ)))
    (g : P.SysPoint →ᵇ ℝ) :
    Tendsto (fun j => (k : ℝ) / d.N j * ∑ m ∈ Finset.Icc 1 (d.N j / k), g (d.point j (k * m)))
      atTop (𝓝 (∫ x, g x ∂ρ)) := by
  have h1 := h (bcfOfReal g)
  have hint : ∫ x, bcfOfReal g x ∂ρ = ((∫ x, g x ∂ρ : ℝ) : ℂ) := integral_ofReal
  rw [hint] at h1
  have h2 := tendsto_re_of_ofReal (a := fun j => (k : ℝ) / d.N j *
    ∑ m ∈ Finset.Icc 1 (d.N j / k), g (d.point j (k * m))) (h1.congr fun j => by
      simp only [bcfOfReal_apply]; push_cast; rfl)
  simpa using h2

/-- `N⁻¹ ∑_{m ≤ N/k} g(x_{km}) → k⁻¹ ∫ g dρ`. -/
theorem tendsto_inv_multiples {d : EmpiricalData P} {ρ : Measure P.SysPoint} {k : ℕ}
    (hk : 1 ≤ k)
    (h : ∀ f : P.SysPoint →ᵇ ℂ, Tendsto (fun j => (k : ℂ) / d.N j *
      ∑ m ∈ Finset.Icc 1 (d.N j / k), f (d.point j (k * m))) atTop (𝓝 (∫ x, f x ∂ρ)))
    (g : P.SysPoint →ᵇ ℝ) :
    Tendsto (fun j => ((d.N j : ℝ))⁻¹ * ∑ m ∈ Finset.Icc 1 (d.N j / k), g (d.point j (k * m)))
      atTop (𝓝 ((k : ℝ)⁻¹ * ∫ x, g x ∂ρ)) := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  refine ((tendsto_real_of_multiples h g).const_mul ((k : ℝ)⁻¹)).congr fun j => ?_
  field_simp

/-- The bounded continuous functions `‖F‖`, `‖F‖²`, `F(x) conj F(y)` and
`conj(clamp(y₀)) F(x)`. -/
def bcfNorm (F : P.SysPoint →ᵇ ℂ) : P.SysPoint →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => ‖F x‖)
    (continuous_norm.comp F.continuous) ‖F‖ (fun x => by
      rw [norm_norm]; exact F.norm_coe_le_norm x)

def bcfNormSq (F : P.SysPoint →ᵇ ℂ) : P.SysPoint →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => ‖F x‖ ^ 2)
    ((continuous_norm.comp F.continuous).pow 2) (‖F‖ ^ 2) (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (F.norm_coe_le_norm x) 2)

def bcfPair (F : P.SysPoint →ᵇ ℂ) : P.SysPoint × P.SysPoint →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z => F z.1 * conj (F z.2))
    ((F.continuous.comp continuous_fst).mul
      (Complex.continuous_conj.comp (F.continuous.comp continuous_snd))) (‖F‖ * ‖F‖)
    (fun z => by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (F.norm_coe_le_norm _) (F.norm_coe_le_norm _) (norm_nonneg _)
        (norm_nonneg _))

def bcfPairing (C : ℝ) (hC : 0 ≤ C) (F : P.SysPoint →ᵇ ℂ) : P.JointPoint →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z => conj (clampC C (z.2 0)) * F z.1)
    ((Complex.continuous_conj.comp ((continuous_clampC C).comp
      ((continuous_apply 0).comp continuous_snd))).mul (F.continuous.comp continuous_fst))
    (2 * C * ‖F‖) (fun z => by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (norm_clampC_le hC _) (F.norm_coe_le_norm _) (norm_nonneg _)
        (by positivity))

/-- Paper, proof of d:ac-transfer: the inequality `d:prime-variance` for a bounded
continuous observable, after `N → ∞` along data with joint limit `ξ`, full limit `ρ`,
`|I_N|/N → c`, `d:multiples-marginal` for `p` and `p²`, and pair limits `τ_{p,q}`. -/
theorem transfer_limit_bcf {d : EmpiricalData P} (hst : d.Standing)
    {ξ : Measure P.JointPoint} (hξ : IsJointLimit d ξ) {ρ : Measure P.SysPoint}
    (hρ : IsFullLimit d ρ) {c : ℝ} (hc : 0 < c)
    (hcl : Tendsto (fun j => ((d.window j).card : ℝ) / d.N j) atTop (𝓝 c))
    (Ps : Finset ℕ) (hPs : ∀ p ∈ Ps, p.Prime)
    (hm1 : ∀ p ∈ Ps, ∀ f : P.SysPoint →ᵇ ℂ, Tendsto (fun j => (p : ℂ) / d.N j *
      ∑ m ∈ Finset.Icc 1 (d.N j / p), f (d.point j (p * m))) atTop (𝓝 (∫ x, f x ∂ρ)))
    (hm2 : ∀ p ∈ Ps, ∀ f : P.SysPoint →ᵇ ℂ, Tendsto (fun j => ((p ^ 2 : ℕ) : ℂ) / d.N j *
      ∑ m ∈ Finset.Icc 1 (d.N j / p ^ 2), f (d.point j (p ^ 2 * m))) atTop
        (𝓝 (∫ x, f x ∂ρ)))
    (τ : ℕ → ℕ → Measure (P.SysPoint × P.SysPoint))
    (hτ : ∀ p ∈ Ps, ∀ q ∈ Ps, ∀ f : P.SysPoint × P.SysPoint →ᵇ ℂ,
      Tendsto (fun j => ∫ z, f z ∂(d.pairMeasure j p q)) atTop (𝓝 (∫ z, f z ∂(τ p q))))
    {C : ℝ} (hC : 1 ≤ C) (hbC : ∀ j n, ‖d.weight j n‖ ≤ C) (F : P.SysPoint →ᵇ ℂ) :
    primeV Ps * (c * ‖∫ z, conj (z.2 0) * F z.1 ∂ξ‖) ≤
      C * Real.sqrt (∫ x, ‖F x‖ ^ 2 ∂ρ) * Real.sqrt (primeV Ps) +
      (C + C ^ 2) * ∑ p ∈ Ps, ((p ^ 2 : ℕ) : ℝ)⁻¹ * ∫ x, ‖F x‖ ∂ρ +
      C ^ 2 * Real.sqrt (∑ p ∈ Ps, (p : ℝ)⁻¹ * ∫ x, ‖F x‖ ^ 2 ∂ρ +
        2 * ∑ p ∈ Ps, ∑ q ∈ Ps.filter (fun q => p < q),
          ‖∫ z, F z.1 * conj (F z.2) ∂(τ p q)‖) := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have := hξ.1
  have := hρ.1
  have hwin : ∀ j, d.window j ⊆ Finset.Icc 1 (d.N j) := fun j =>
    Finset.Icc_subset_Icc (hst.one_le_lo j) (hst.hi_le_N j)
  obtain ⟨c₀, hc₀, hwl⟩ := hst.window_large
  have hev : ∀ᶠ j in atTop, 1 ≤ d.N j ∧ 0 < (d.window j).card := by
    filter_upwards [hwl, hst.tendsto_N.eventually_ge_atTop 1] with j hj hN
    refine ⟨hN, ?_⟩
    have : (0 : ℝ) < (d.window j).card :=
      lt_of_lt_of_le (mul_pos hc₀ (by exact_mod_cast hN)) hj
    exact_mod_cast this
  -- the left side
  set Φ := bcfPairing C hC0 F with hΦ
  have hae : ∀ᵐ z ∂ξ, z.2 ∈ weightBall C :=
    ae_of_ae_map measurable_snd.aemeasurable (hξ.ae_weightBall_of hC0 hbC
      (hev.mono fun j hj => Finset.card_pos.mp hj.2))
  have hΦint : ∫ z, Φ z ∂ξ = ∫ z, conj (z.2 0) * F z.1 ∂ξ :=
    integral_congr_ae (hae.mono fun z hz => by
      show conj (clampC C (z.2 0)) * F z.1 = _
      rw [clampC_of_norm_le (hz 0)])
  have hL : Tendsto (fun j => primeV Ps * ‖((d.N j : ℂ))⁻¹ *
      ∑ n ∈ d.window j, conj (d.weight j n) * F (d.point j n)‖) atTop
      (𝓝 (primeV Ps * (c * ‖∫ z, conj (z.2 0) * F z.1 ∂ξ‖))) := by
    have h1 := hξ.2 Φ
    rw [hΦint] at h1
    have h2 : Tendsto (fun j => ((((d.window j).card : ℝ) / d.N j : ℝ) : ℂ)) atTop
        (𝓝 (c : ℂ)) := (Complex.continuous_ofReal.tendsto c).comp hcl
    have h4 := ((continuous_norm.tendsto _).comp (h2.mul h1)).const_mul (primeV Ps)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc] at h4
    refine h4.congr' (hev.mono fun j hj => ?_)
    simp only [Function.comp_apply]
    congr 2
    have hterm : ∀ n ∈ d.window j, Φ (d.point j n, weightPoint (d.weight j) n) =
        conj (d.weight j n) * F (d.point j n) := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (hwin j hn)).1
      have hw0 : weightPoint (d.weight j) n 0 = d.weight j n := coord0_weightPoint _ hn1
      show conj (clampC C (weightPoint (d.weight j) n 0)) * F (d.point j n) = _
      rw [hw0, clampC_of_norm_le (hbC j n)]
    rw [EmpiricalData.average, Finset.sum_congr rfl hterm]
    have hcard : ((d.window j).card : ℂ) ≠ 0 := by exact_mod_cast hj.2.ne'
    have hN0 : ((d.N j : ℂ)) ≠ 0 := by exact_mod_cast (by omega : d.N j ≠ 0)
    push_cast
    field_simp
  -- the right side
  have hA : Tendsto (fun j => Real.sqrt (((d.N j : ℝ))⁻¹ *
      ∑ n ∈ Finset.Icc 1 (d.N j), ‖F (d.point j n)‖ ^ 2)) atTop
      (𝓝 (Real.sqrt (∫ x, ‖F x‖ ^ 2 ∂ρ))) :=
    (Real.continuous_sqrt.tendsto _).comp (hρ.tendsto_real (bcfNormSq F))
  have hV : Tendsto (fun j => Real.sqrt (primeV Ps +
      ((Ps.card : ℝ) ^ 2 + 2 * Ps.card * primeV Ps) / d.N j)) atTop
      (𝓝 (Real.sqrt (primeV Ps))) := by
    have h0 : Tendsto (fun j => ((Ps.card : ℝ) ^ 2 + 2 * Ps.card * primeV Ps) / d.N j) atTop
        (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hst.tendsto_N)
    have h1 : Tendsto (fun j => primeV Ps +
        ((Ps.card : ℝ) ^ 2 + 2 * Ps.card * primeV Ps) / d.N j) atTop (𝓝 (primeV Ps + 0)) :=
      tendsto_const_nhds.add h0
    rw [add_zero] at h1
    exact (Real.continuous_sqrt.tendsto _).comp h1
  have hR : Tendsto (fun j => ∑ p ∈ Ps, ((d.N j : ℝ))⁻¹ *
      ∑ m ∈ Finset.Icc 1 (d.N j / p ^ 2), ‖F (d.point j (p ^ 2 * m))‖) atTop
      (𝓝 (∑ p ∈ Ps, ((p ^ 2 : ℕ) : ℝ)⁻¹ * ∫ x, ‖F x‖ ∂ρ)) :=
    tendsto_finsetSum _ fun p hp =>
      tendsto_inv_multiples (k := p ^ 2) (Nat.one_le_pow _ _ (hPs p hp).pos) (hm2 p hp)
        (bcfNorm F)
  have hD : Tendsto (fun j => ∑ p ∈ Ps, ((d.N j : ℝ))⁻¹ *
      ∑ m ∈ Finset.Icc 1 (d.N j / p), ‖F (d.point j (p * m))‖ ^ 2) atTop
      (𝓝 (∑ p ∈ Ps, (p : ℝ)⁻¹ * ∫ x, ‖F x‖ ^ 2 ∂ρ)) :=
    tendsto_finsetSum _ fun p hp =>
      tendsto_inv_multiples (k := p) (hPs p hp).pos (hm1 p hp) (bcfNormSq F)
  have hE : Tendsto (fun j => ∑ p ∈ Ps, ∑ q ∈ Ps.filter (fun q => p < q),
      ‖((d.N j : ℂ))⁻¹ * ∑ m ∈ d.pairSet j p q,
        F (d.point j (p * m)) * conj (F (d.point j (q * m)))‖) atTop
      (𝓝 (∑ p ∈ Ps, ∑ q ∈ Ps.filter (fun q => p < q),
        ‖∫ z, F z.1 * conj (F z.2) ∂(τ p q)‖)) := by
    refine tendsto_finsetSum _ fun p hp => tendsto_finsetSum _ fun q hq => ?_
    have := (continuous_norm.tendsto _).comp
      (hτ p hp q (Finset.mem_filter.mp hq).1 (bcfPair F))
    refine this.congr fun j => ?_
    simp only [Function.comp_apply]
    rw [d.integral_pairMeasure]
    rfl
  have hRHS := (((hA.const_mul C).mul hV).add (hR.const_mul (C + C ^ 2))).add
    (((Real.continuous_sqrt.tendsto _).comp (hD.add (hE.const_mul 2))).const_mul (C ^ 2))
  refine le_of_tendsto_of_tendsto hL hRHS (hev.mono fun j hj => ?_)
  have hb : CoprimeMultiplicative fun n => conj (d.weight j n) := by
    intro m n hm hn hmn
    simp only
    rw [hst.weight_mult j m n hm hn hmn, map_mul]
  exact prime_transfer_window d j hj.1 (hwin j) Ps hPs hC hb (hbC j) F

/-- `S₂ = ∑_{p ∈ 𝓟} p⁻²`. -/
def primeS2 (Ps : Finset ℕ) : ℝ := ∑ p ∈ Ps, ((p ^ 2 : ℕ) : ℝ)⁻¹

theorem primeS2_nonneg (Ps : Finset ℕ) : 0 ≤ primeS2 Ps :=
  Finset.sum_nonneg fun p _ => inv_nonneg.mpr (Nat.cast_nonneg _)

/-- Paper, proof of d:ac-transfer: the limit inequality of `transfer_limit_bcf` for every
`H ∈ L²(ν)`, where `ρ ≤ K ν` (`d:empirical-domination`), obtained from bounded continuous
approximations `F_k → H` in `L²(ν)`. -/
theorem transfer_limit_L2 {d : EmpiricalData P} (hst : d.Standing)
    {ξ : Measure P.JointPoint} (hξ : IsJointLimit d ξ) {ρ : Measure P.SysPoint}
    (hρ : IsFullLimit d ρ) {c : ℝ} (hc : 0 < c)
    (hcl : Tendsto (fun j => ((d.window j).card : ℝ) / d.N j) atTop (𝓝 c))
    (Ps : Finset ℕ) (hPs : ∀ p ∈ Ps, p.Prime)
    (hm1 : ∀ p ∈ Ps, ∀ f : P.SysPoint →ᵇ ℂ, Tendsto (fun j => (p : ℂ) / d.N j *
      ∑ m ∈ Finset.Icc 1 (d.N j / p), f (d.point j (p * m))) atTop (𝓝 (∫ x, f x ∂ρ)))
    (hm2 : ∀ p ∈ Ps, ∀ f : P.SysPoint →ᵇ ℂ, Tendsto (fun j => ((p ^ 2 : ℕ) : ℂ) / d.N j *
      ∑ m ∈ Finset.Icc 1 (d.N j / p ^ 2), f (d.point j (p ^ 2 * m))) atTop
        (𝓝 (∫ x, f x ∂ρ)))
    (τ : ℕ → ℕ → Measure (P.SysPoint × P.SysPoint))
    (hτ : ∀ p ∈ Ps, ∀ q ∈ Ps, ∀ f : P.SysPoint × P.SysPoint →ᵇ ℂ,
      Tendsto (fun j => ∫ z, f z ∂(d.pairMeasure j p q)) atTop (𝓝 (∫ z, f z ∂(τ p q))))
    (hτ1 : ∀ p ∈ Ps, ∀ q ∈ Ps, (τ p q).map Prod.fst ≤ ρ)
    (hτ2 : ∀ p ∈ Ps, ∀ q ∈ Ps, (τ p q).map Prod.snd ≤ ρ)
    {ν : Measure P.SysPoint} [IsFiniteMeasure ν] {K : ℝ≥0∞} (hK : K ≠ ∞) (hρν : ρ ≤ K • ν)
    {C : ℝ} (hC : 1 ≤ C) (hbC : ∀ j n, ‖d.weight j n‖ ≤ C)
    {H : P.SysPoint → ℂ} (hH : MemLp H 2 ν) :
    primeV Ps * (c * ‖∫ z, conj (z.2 0) * H z.1 ∂ξ‖) ≤
      C * Real.sqrt (∫ x, ‖H x‖ ^ 2 ∂ρ) * Real.sqrt (primeV Ps) +
      (C + C ^ 2) * primeS2 Ps * Real.sqrt (∫ x, ‖H x‖ ^ 2 ∂ρ) +
      C ^ 2 * Real.sqrt (primeV Ps * ∫ x, ‖H x‖ ^ 2 ∂ρ +
        2 * ∑ p ∈ Ps, ∑ q ∈ Ps.filter (fun q => p < q),
          ‖∫ z, H z.1 * conj (H z.2) ∂(τ p q)‖) := by
  have := hξ.1
  have := hρ.1
  obtain ⟨F, hFlim⟩ := exists_bcf_tendsto hH
  have hFmem : ∀ k, MemLp (⇑(F k)) 2 ν := fun k =>
    MemLp.of_bound (F k).continuous.aestronglyMeasurable ‖F k‖
      (Eventually.of_forall fun x => (F k).norm_coe_le_norm x)
  -- the inequality for each approximation
  have hbound : ∀ k, primeV Ps * (c * ‖∫ z, conj (z.2 0) * F k z.1 ∂ξ‖) ≤
      C * Real.sqrt (∫ x, ‖F k x‖ ^ 2 ∂ρ) * Real.sqrt (primeV Ps) +
      (C + C ^ 2) * primeS2 Ps * Real.sqrt (∫ x, ‖F k x‖ ^ 2 ∂ρ) +
      C ^ 2 * Real.sqrt (primeV Ps * ∫ x, ‖F k x‖ ^ 2 ∂ρ +
        2 * ∑ p ∈ Ps, ∑ q ∈ Ps.filter (fun q => p < q),
          ‖∫ z, F k z.1 * conj (F k z.2) ∂(τ p q)‖) := by
    intro k
    have h1 := transfer_limit_bcf hst hξ hρ hc hcl Ps hPs hm1 hm2 τ hτ hC hbC (F k)
    have e1 : ∑ p ∈ Ps, ((p ^ 2 : ℕ) : ℝ)⁻¹ * ∫ x, ‖F k x‖ ∂ρ =
        primeS2 Ps * ∫ x, ‖F k x‖ ∂ρ := by rw [primeS2, Finset.sum_mul]
    have e2 : ∑ p ∈ Ps, (p : ℝ)⁻¹ * ∫ x, ‖F k x‖ ^ 2 ∂ρ =
        primeV Ps * ∫ x, ‖F k x‖ ^ 2 ∂ρ := by rw [primeV, Finset.sum_mul]
    rw [e1, e2] at h1
    have h2 : (C + C ^ 2) * (primeS2 Ps * ∫ x, ‖F k x‖ ∂ρ) ≤
        (C + C ^ 2) * (primeS2 Ps * Real.sqrt (∫ x, ‖F k x‖ ^ 2 ∂ρ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (integral_norm_le_sqrt ρ (F k))
        (primeS2_nonneg Ps)) (by positivity)
    rw [← mul_assoc] at h2
    linarith
  -- passage to the limit `k → ∞`
  have hξν : ξ.map Prod.fst ≤ (ENNReal.ofReal c⁻¹ * K) • ν :=
    le_smul_trans (marginal_le_of_full hst hξ hρ hc hcl) hρν
  have hK' : ENNReal.ofReal c⁻¹ * K ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK
  have hL : Tendsto (fun k => primeV Ps * (c * ‖∫ z, conj (z.2 0) * F k z.1 ∂ξ‖)) atTop
      (𝓝 (primeV Ps * (c * ‖∫ z, conj (z.2 0) * H z.1 ∂ξ‖))) := by
    have h := tendsto_integral_conj_mul ξ hK' hξν (hξ.memLp_coord0 hst) hFmem hH hFlim
    exact ((h.norm.const_mul c).const_mul (primeV Ps))
  have hA : Tendsto (fun k => Real.sqrt (∫ x, ‖F k x‖ ^ 2 ∂ρ)) atTop
      (𝓝 (Real.sqrt (∫ x, ‖H x‖ ^ 2 ∂ρ))) :=
    (tendsto_integral_norm_sq hK hρν hFmem hH hFlim).sqrt
  have hT : Tendsto (fun k => ∑ p ∈ Ps, ∑ q ∈ Ps.filter (fun q => p < q),
      ‖∫ z, F k z.1 * conj (F k z.2) ∂(τ p q)‖) atTop
      (𝓝 (∑ p ∈ Ps, ∑ q ∈ Ps.filter (fun q => p < q),
        ‖∫ z, H z.1 * conj (H z.2) ∂(τ p q)‖)) := by
    refine tendsto_finsetSum _ fun p hp => tendsto_finsetSum _ fun q hq => ?_
    have hq' := (Finset.mem_filter.mp hq).1
    have : IsFiniteMeasure (τ p q) := by
      constructor
      have := hτ1 p hp q hq'
      have h0 : (τ p q).map Prod.fst Set.univ ≤ ρ Set.univ := this Set.univ
      rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at h0
      exact lt_of_le_of_lt h0 (measure_lt_top _ _)
    have h1 : (τ p q).map Prod.fst ≤ K • ν := (hτ1 p hp q hq').trans hρν
    have h2 : (τ p q).map Prod.snd ≤ K • ν := (hτ2 p hp q hq').trans hρν
    exact (tendsto_integral_mul_conj (τ p q) hK h1 h2 hFmem hH hFlim).norm
  have hR := (((hA.const_mul C).mul_const (Real.sqrt (primeV Ps))).add
    (hA.const_mul ((C + C ^ 2) * primeS2 Ps))).add
    ((((tendsto_integral_norm_sq hK hρν hFmem hH hFlim).const_mul (primeV Ps)).add
      (hT.const_mul 2)).sqrt.const_mul (C ^ 2))
  exact le_of_tendsto_of_tendsto' hL hR hbound

end

end GelfondSarnak.Morphic
