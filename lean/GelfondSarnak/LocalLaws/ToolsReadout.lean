import GelfondSarnak.LocalLaws.ToolsReadoutKernel

/-!
# Lemma `a:readout-smoothing`

Paper, `appendices/tools.tex`, Lemma `a:readout-smoothing` ("One
boundary estimate for bounded readouts") and its telescoping addendum. The proof is the one of
the paper with `δ = K^{−1/8}`:

* `f_K = ∑_{‖k‖_∞≤K} w_K(k)f̂(k)e(k·x)`, `|f_K| ≤ 1`, coefficient mass `≤ (2K+1)^d`;
* outside `Γ_δ` the readout `f` is constant on the `δ`-box around `x` (a connected subset of
  `Γᶜ`), so `|f − f_K| ≤ 2·(kernel mass outside the δ-box) ≤ d/(2Kδ²)`;
* the convolution of the kernel with `1_{Γ_{2δ}}` is at least `1/2` on `Γ_δ`, so Fourier
  expansion gives `ν(Γ_δ) ≤ 2(|Γ_{2δ}| + (2K+1)^dη) ≤ 2(2Bδ + (2K+1)^dη)`;
* expanding `f_K` and using its constant coefficient `∫ f` gives the second term;
* boundedly many smaller `K` are absorbed by the constant.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open MeasureTheory UnitAddTorus
open scoped BigOperators

attribute [local instance] isProbabilityMeasure_volume_circle isProbabilityMeasure_volume_torus

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem norm_mFourier_apply (n : ι → ℤ) (x : UnitAddTorus ι) : ‖mFourier n x‖ = 1 := by
  rw [mFourier_apply', norm_prod]
  exact Finset.prod_eq_one fun i _ => GelfondSarnak.Morphic.norm_fourier_apply _ _

theorem continuous_mFourier_apply (n : ι → ℤ) : Continuous fun x : UnitAddTorus ι => mFourier n x :=
  (mFourier n).continuous

theorem norm_mFourierCoeff_le {f : UnitAddTorus ι → ℂ} (hfb : ∀ x, ‖f x‖ ≤ 1) (n : ι → ℤ) :
    ‖mFourierCoeff f n‖ ≤ 1 := by
  rw [mFourierCoeff_eq_integral_volume]
  calc ‖∫ t, mFourier (-n) t * f t‖ ≤ ∫ _ : UnitAddTorus ι, (1 : ℝ) :=
        norm_integral_le_of_norm_le (integrable_const 1) (ae_of_all _ fun t => by
          rw [norm_mul, norm_mFourier_apply, one_mul]; exact hfb t)
    _ = 1 := by simp

theorem mFourierCoeff_zero_eq (f : UnitAddTorus ι → ℂ) :
    mFourierCoeff f 0 = ∫ t, f t := by
  rw [mFourierCoeff_eq_integral_volume, neg_zero]
  congr 1; funext t
  rw [show mFourier (0 : ι → ℤ) t = 1 from by rw [UnitAddTorus.mFourier_zero]; rfl, one_mul]

/-! ### The smoothed readout -/

theorem integrable_kernel_mul {K : ℕ} {f : UnitAddTorus ι → ℂ}
    (hf : AEStronglyMeasurable f volume) (hfb : ∀ x, ‖f x‖ ≤ 1) (x : UnitAddTorus ι) :
    Integrable fun y => ((fejerKernelProd K (x - y) : ℝ) : ℂ) * f y :=
  (integrable_fejerKernelProd_sub K x).ofReal.mul_bdd hf (ae_of_all _ hfb)

/-- `f_K = ∑_{‖k‖_∞≤K} w_K(k)f̂(k)e(k·x)`. -/
theorem fejerSmooth_expand {K : ℕ} (hK : 1 ≤ K) {f : UnitAddTorus ι → ℂ}
    (hf : AEStronglyMeasurable f volume) (hfb : ∀ x, ‖f x‖ ≤ 1) (x : UnitAddTorus ι) :
    fejerSmooth K f x =
      ∑ k ∈ torusBox K, ((fejerWeight K k : ℂ) * mFourierCoeff f k) * mFourier k x := by
  unfold fejerSmooth
  simp_rw [fejerKernelProd_expand hK, mFourier_sub_apply, Finset.sum_mul]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [mFourierCoeff_eq_integral_volume]
    have : ∀ y, ((fejerWeight K k : ℝ) : ℂ) * (mFourier k x * mFourier (-k) y) * f y =
        (((fejerWeight K k : ℝ) : ℂ) * mFourier k x) * (mFourier (-k) y * f y) :=
      fun y => by ring
    simp_rw [this]
    rw [integral_const_mul]
    ring
  · intro k _
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun y => ?_)
    · exact ((continuous_const.mul (continuous_const.mul
        (continuous_mFourier_apply _))).aestronglyMeasurable).mul hf
    · rw [norm_mul, norm_mul, norm_mul, norm_mFourier_apply, norm_mFourier_apply,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (fejerWeight_nonneg K k)]
      have := fejerWeight_le_one K k
      have := hfb y
      nlinarith [norm_nonneg (f y)]

theorem continuous_fejerSmooth {K : ℕ} (hK : 1 ≤ K) {f : UnitAddTorus ι → ℂ}
    (hf : AEStronglyMeasurable f volume) (hfb : ∀ x, ‖f x‖ ≤ 1) :
    Continuous (fejerSmooth K f) := by
  have : fejerSmooth K f = fun x =>
      ∑ k ∈ torusBox K, ((fejerWeight K k : ℂ) * mFourierCoeff f k) * mFourier k x := by
    funext x; exact fejerSmooth_expand hK hf hfb x
  rw [this]
  exact continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_mFourier_apply k)

/-- `|f_K| ≤ 1`. -/
theorem norm_fejerSmooth_le {K : ℕ} (hK : 1 ≤ K) {f : UnitAddTorus ι → ℂ}
    (hfb : ∀ x, ‖f x‖ ≤ 1) (x : UnitAddTorus ι) : ‖fejerSmooth K f x‖ ≤ 1 := by
  unfold fejerSmooth
  calc ‖∫ y, ((fejerKernelProd K (x - y) : ℝ) : ℂ) * f y‖
      ≤ ∫ y, fejerKernelProd K (x - y) :=
        norm_integral_le_of_norm_le (integrable_fejerKernelProd_sub K x)
          (ae_of_all _ fun y => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (fejerKernelProd_nonneg K _)]
            calc fejerKernelProd K (x - y) * ‖f y‖ ≤ fejerKernelProd K (x - y) * 1 :=
                  mul_le_mul_of_nonneg_left (hfb y) (fejerKernelProd_nonneg K _)
              _ = _ := mul_one _)
    _ = 1 := integral_fejerKernelProd_sub hK x

/-- The absolute coefficient mass of `f_K` is at most `(2K + 1)^d`. -/
theorem coeffMass_fejerSmooth_le {K : ℕ} {f : UnitAddTorus ι → ℂ} (hfb : ∀ x, ‖f x‖ ≤ 1) :
    ∑ k ∈ torusBox K, ‖(fejerWeight K k : ℂ) * mFourierCoeff f k‖ ≤
      (2 * (K : ℝ) + 1) ^ Fintype.card ι := by
  rw [← card_torusBox K]
  calc ∑ k ∈ torusBox K, ‖(fejerWeight K k : ℂ) * mFourierCoeff f k‖
      ≤ ∑ _k ∈ torusBox (ι := ι) K, (1 : ℝ) := Finset.sum_le_sum fun k _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (fejerWeight_nonneg K k)]
        have := fejerWeight_le_one K k
        have := norm_mFourierCoeff_le hfb k
        nlinarith [norm_nonneg (mFourierCoeff f k), fejerWeight_nonneg K k]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]

/-- `|∫ f_K dν − ν(1)f̂(0)| ≤ (2K + 1)^dη` under the Fourier bound for `ν`. -/
theorem norm_integral_fejerSmooth_sub_le {K : ℕ} (hK : 1 ≤ K) {f : UnitAddTorus ι → ℂ}
    (hf : AEStronglyMeasurable f volume) (hfb : ∀ x, ‖f x‖ ≤ 1)
    (ν : Measure (UnitAddTorus ι)) [IsFiniteMeasure ν] {η : ℝ} (hη : 0 ≤ η)
    (hν : ∀ k : ι → ℤ, k ≠ 0 → (∀ i, |k i| ≤ (K : ℤ)) → ‖∫ x, mFourier k x ∂ν‖ ≤ η) :
    ‖(∫ x, fejerSmooth K f x ∂ν) - ((ν Set.univ).toReal : ℂ) * mFourierCoeff f 0‖ ≤
      (2 * (K : ℝ) + 1) ^ Fintype.card ι * η := by
  simp_rw [fejerSmooth_expand hK hf hfb]
  have hint : ∀ k ∈ torusBox K, Integrable (fun x : UnitAddTorus ι =>
      ((fejerWeight K k : ℂ) * mFourierCoeff f k) * mFourier k x) ν := fun k _ =>
    (continuous_const.mul (continuous_mFourier_apply k)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ hint]
  simp_rw [integral_const_mul]
  rw [← Finset.add_sum_erase _ _ (zero_mem_torusBox K)]
  have h0 : (fejerWeight K (0 : ι → ℤ) : ℂ) * mFourierCoeff f 0 * ∫ x, mFourier 0 x ∂ν =
      ((ν Set.univ).toReal : ℂ) * mFourierCoeff f 0 := by
    rw [fejerWeight_zero, UnitAddTorus.mFourier_zero]
    simp only [ContinuousMap.one_apply, integral_const, smul_eq_mul, mul_one, Complex.ofReal_one,
      one_mul]
    rw [Measure.real, Complex.real_smul, mul_one]; ring
  rw [h0, add_sub_cancel_left]
  calc ‖∑ k ∈ (torusBox K).erase 0, (fejerWeight K k : ℂ) * mFourierCoeff f k *
        ∫ x, mFourier k x ∂ν‖
      ≤ ∑ k ∈ (torusBox K).erase 0, ‖(fejerWeight K k : ℂ) * mFourierCoeff f k *
        ∫ x, mFourier k x ∂ν‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ (torusBox (ι := ι) K).erase 0, η := Finset.sum_le_sum fun k hk => by
        have hk0 : k ≠ 0 := Finset.ne_of_mem_erase hk
        have hkb : ∀ i, |k i| ≤ (K : ℤ) := by
          intro i
          have := (Fintype.mem_piFinset.1 (Finset.mem_of_mem_erase hk)) i
          rw [Finset.mem_Icc] at this
          exact abs_le.2 this
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (fejerWeight_nonneg K k)]
        have h1 := fejerWeight_le_one K k
        have h2 := norm_mFourierCoeff_le hfb k
        have h3 := hν k hk0 hkb
        have h4 : fejerWeight K k * ‖mFourierCoeff f k‖ ≤ 1 := by
          nlinarith [norm_nonneg (mFourierCoeff f k), fejerWeight_nonneg K k]
        calc fejerWeight K k * ‖mFourierCoeff f k‖ * ‖∫ x, mFourier k x ∂ν‖
            ≤ 1 * η := mul_le_mul h4 h3 (norm_nonneg _) zero_le_one
          _ = η := one_mul η
    _ ≤ ∑ _k ∈ torusBox (ι := ι) K, η :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => hη
    _ = (2 * (K : ℝ) + 1) ^ Fintype.card ι * η := by
        rw [Finset.sum_const, nsmul_eq_mul, card_torusBox]

/-! ### Constancy away from the jump set -/

theorem norm_coe_le_abs' (r : ℝ) : ‖((r : ℝ) : UnitAddCircle)‖ ≤ |r| := by
  have := AddCircle.norm_eq (p := (1 : ℝ)) (x := r)
  simp only [inv_one, one_mul, mul_one] at this
  rw [this]
  simpa using round_le r 0

/-- If `x ∉ Γ_δ` and `‖x − y‖ < δ`, then `f y = f x`: the segment from `x` to `y` is a
connected subset of `Γᶜ`. -/
theorem eq_of_not_mem_thickening {f : UnitAddTorus ι → ℂ} {Γ : Set (UnitAddTorus ι)}
    (hconst : ∀ x ∈ Γᶜ, ∀ y ∈ connectedComponentIn Γᶜ x, f y = f x) {δ : ℝ} (hδ : 0 < δ)
    {x : UnitAddTorus ι} (hx : x ∉ Metric.thickening δ Γ) {y : UnitAddTorus ι}
    (hy : ‖x - y‖ < δ) : f y = f x := by
  have hxΓ : x ∈ Γᶜ := fun h => hx (Metric.self_subset_thickening hδ Γ h)
  choose u hu using fun i => GelfondSarnak.Morphic.exists_rep (y i - x i)
  let p : ℝ → UnitAddTorus ι := fun s i => x i + ((s * u i : ℝ) : UnitAddCircle)
  have hp : Continuous p := by
    refine continuous_pi fun i => continuous_const.add ?_
    exact (AddCircle.continuous_mk' (p := (1 : ℝ))).comp (continuous_id.mul continuous_const)
  have hp0 : p 0 = x := by
    funext i; simp [p]
  have hp1 : p 1 = y := by
    funext i; simp only [p, one_mul]; rw [(hu i).1]; abel
  have hball : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖x - p s‖ < δ := by
    intro s hs
    refine (pi_norm_lt_iff hδ).2 fun i => ?_
    have h1 : (x - p s) i = -((s * u i : ℝ) : UnitAddCircle) := by
      simp only [p, Pi.sub_apply]; abel
    rw [h1, norm_neg]
    calc ‖((s * u i : ℝ) : UnitAddCircle)‖ ≤ |s * u i| := norm_coe_le_abs' _
      _ ≤ |u i| := by
          rw [abs_mul, abs_of_nonneg hs.1]
          exact mul_le_of_le_one_left (abs_nonneg _) hs.2
      _ = ‖y i - x i‖ := (hu i).2
      _ ≤ ‖y - x‖ := norm_le_pi_norm (y - x) i
      _ = ‖x - y‖ := norm_sub_rev _ _
      _ < δ := hy
  have hsub : p '' Set.Icc 0 1 ⊆ Γᶜ := by
    rintro _ ⟨s, hs, rfl⟩ hΓ
    exact hx (Metric.mem_thickening_iff.2 ⟨p s, hΓ, by rw [dist_eq_norm]; exact hball s hs⟩)
  have hconn : IsPreconnected (p '' Set.Icc 0 1) := isPreconnected_Icc.image p hp.continuousOn
  have hxmem : x ∈ p '' Set.Icc 0 1 := ⟨0, ⟨le_refl _, zero_le_one⟩, hp0⟩
  have hymem : y ∈ p '' Set.Icc 0 1 := ⟨1, ⟨zero_le_one, le_refl _⟩, hp1⟩
  exact hconst x hxΓ y (hconn.subset_connectedComponentIn hxmem hsub hymem)

/-- Off `Γ_δ`, `|f − f_K| ≤ d/(2Kδ²)`. -/
theorem norm_sub_fejerSmooth_le_of_not_mem {K : ℕ} (hK : 1 ≤ K) {f : UnitAddTorus ι → ℂ}
    (hf : AEStronglyMeasurable f volume) (hfb : ∀ x, ‖f x‖ ≤ 1) {Γ : Set (UnitAddTorus ι)}
    (hconst : ∀ x ∈ Γᶜ, ∀ y ∈ connectedComponentIn Γᶜ x, f y = f x) {δ : ℝ} (hδ : 0 < δ)
    {x : UnitAddTorus ι} (hx : x ∉ Metric.thickening δ Γ) :
    ‖f x - fejerSmooth K f x‖ ≤ 2 * (Fintype.card ι / (4 * K * δ ^ 2)) := by
  have hone : f x = ∫ y, ((fejerKernelProd K (x - y) : ℝ) : ℂ) * f x := by
    rw [integral_mul_const, integral_complex_ofReal, integral_fejerKernelProd_sub hK x]
    simp
  have hdiff : f x - fejerSmooth K f x =
      ∫ y, ((fejerKernelProd K (x - y) : ℝ) : ℂ) * (f x - f y) := by
    unfold fejerSmooth
    conv_lhs => rw [hone]
    have h0 : Integrable fun y : UnitAddTorus ι => ((fejerKernelProd K (x - y) : ℝ) : ℂ) :=
      (integrable_fejerKernelProd_sub K x).ofReal
    have h1 : Integrable fun y : UnitAddTorus ι =>
        ((fejerKernelProd K (x - y) : ℝ) : ℂ) * f x := h0.mul_const _
    have h2 : Integrable fun y : UnitAddTorus ι =>
        ((fejerKernelProd K (x - y) : ℝ) : ℂ) * f y := integrable_kernel_mul hf hfb x
    rw [← integral_sub h1 h2]
    congr 1; funext y; ring
  rw [hdiff]
  have hbound : ∀ y, ‖((fejerKernelProd K (x - y) : ℝ) : ℂ) * (f x - f y)‖ ≤
      2 * (fejerKernelProd K (x - y) * (if δ ≤ ‖x - y‖ then 1 else 0)) := by
    intro y
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (fejerKernelProd_nonneg K _)]
    split_ifs with h
    · have : ‖f x - f y‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hfb x, hfb y])
      nlinarith [fejerKernelProd_nonneg K (x - y)]
    · have hy : ‖x - y‖ < δ := lt_of_not_ge h
      rw [eq_of_not_mem_thickening hconst hδ hx hy, sub_self, norm_zero]
      simp
  have hint : Integrable fun y : UnitAddTorus ι =>
      2 * (fejerKernelProd K (x - y) * (if δ ≤ ‖x - y‖ then 1 else 0)) := by
    refine Integrable.const_mul ?_ _
    refine (integrable_fejerKernelProd_sub K x).mul_bdd ?_ (c := 1) (ae_of_all _ fun y => ?_)
    · exact (Measurable.ite (measurableSet_le measurable_const
        ((continuous_norm.comp (continuous_const.sub continuous_id)).measurable))
        measurable_const measurable_const).aestronglyMeasurable
    · split_ifs <;> simp
  calc ‖∫ y, ((fejerKernelProd K (x - y) : ℝ) : ℂ) * (f x - f y)‖
      ≤ ∫ y, 2 * (fejerKernelProd K (x - y) * (if δ ≤ ‖x - y‖ then 1 else 0)) :=
        norm_integral_le_of_norm_le hint (ae_of_all _ hbound)
    _ = 2 * ∫ y, fejerKernelProd K (x - y) * (if δ ≤ ‖x - y‖ then 1 else 0) :=
        integral_const_mul _ _
    _ ≤ 2 * (Fintype.card ι / (4 * K * δ ^ 2)) :=
        mul_le_mul_of_nonneg_left (integral_fejerKernelProd_tail_le hK hδ x) (by norm_num)

/-! ### The sample mass of the boundary neighbourhood -/

/-- `ν(Γ_δ) ≤ 2(|Γ_{2δ}| + (2K + 1)^dη)` when `d/(4Kδ²) ≤ 1/2`. -/
theorem measure_thickening_le {K : ℕ} (hK : 1 ≤ K) {Γ : Set (UnitAddTorus ι)} {δ : ℝ}
    (hδ : 0 < δ) (hKδ : Fintype.card ι / (4 * K * δ ^ 2) ≤ 1 / 2)
    (ν : Measure (UnitAddTorus ι)) [IsFiniteMeasure ν] (hν1 : ν Set.univ ≤ 1) {η : ℝ}
    (hη : 0 ≤ η)
    (hν : ∀ k : ι → ℤ, k ≠ 0 → (∀ i, |k i| ≤ (K : ℤ)) → ‖∫ x, mFourier k x ∂ν‖ ≤ η) :
    (ν (Metric.thickening δ Γ)).toReal ≤
      2 * ((volume (Metric.thickening (2 * δ) Γ)).toReal +
        (2 * (K : ℝ) + 1) ^ Fintype.card ι * η) := by
  set U := Metric.thickening (2 * δ) Γ with hU
  have hUm : MeasurableSet U := Metric.isOpen_thickening.measurableSet
  set gR : UnitAddTorus ι → ℝ := U.indicator 1 with hgR
  set g : UnitAddTorus ι → ℂ := fun y => ((gR y : ℝ) : ℂ) with hg
  have hgR01 : ∀ y, 0 ≤ gR y ∧ gR y ≤ 1 := by
    intro y; simp only [hgR, Set.indicator]; split_ifs <;> norm_num
  have hgm : AEStronglyMeasurable g volume :=
    (Complex.measurable_ofReal.comp (measurable_one.indicator hUm)).aestronglyMeasurable
  have hgb : ∀ y, ‖g y‖ ≤ 1 := fun y => by
    simp only [hg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hgR01 y).1]
    exact (hgR01 y).2
  -- `g_K` is real and nonnegative, and at least `1/2` on `Γ_δ`
  set GR : UnitAddTorus ι → ℝ := fun x => ∫ y, fejerKernelProd K (x - y) * gR y with hGR
  have hGeq : ∀ x, fejerSmooth K g x = ((GR x : ℝ) : ℂ) := by
    intro x
    unfold fejerSmooth
    simp only [hg, hGR, ← Complex.ofReal_mul]
    exact integral_complex_ofReal
  have hGR0 : ∀ x, 0 ≤ GR x := fun x =>
    integral_nonneg fun y => mul_nonneg (fejerKernelProd_nonneg K _) (hgR01 y).1
  have hGRhalf : ∀ x ∈ Metric.thickening δ Γ, 1 / 2 ≤ GR x := by
    intro x hx
    obtain ⟨z, hzΓ, hxz⟩ := Metric.mem_thickening_iff.1 hx
    have hpt : ∀ y, fejerKernelProd K (x - y) * (1 - (if δ ≤ ‖x - y‖ then 1 else 0)) ≤
        fejerKernelProd K (x - y) * gR y := by
      intro y
      apply mul_le_mul_of_nonneg_left _ (fejerKernelProd_nonneg K _)
      split_ifs with h
      · simp only [sub_self]; exact (hgR01 y).1
      · have hy : ‖x - y‖ < δ := lt_of_not_ge h
        have hyU : y ∈ U := by
          refine Metric.mem_thickening_iff.2 ⟨z, hzΓ, ?_⟩
          calc dist y z ≤ dist y x + dist x z := dist_triangle _ _ _
            _ < δ + δ := by
                apply add_lt_add _ hxz
                rw [dist_eq_norm, norm_sub_rev]; exact hy
            _ = 2 * δ := by ring
        simp [hgR, Set.indicator_of_mem hyU]
    have hint1 : Integrable fun y : UnitAddTorus ι =>
        fejerKernelProd K (x - y) * (1 - (if δ ≤ ‖x - y‖ then 1 else 0)) := by
      refine (integrable_fejerKernelProd_sub K x).mul_bdd ?_ (c := 1) (ae_of_all _ fun y => ?_)
      · exact (measurable_const.sub (Measurable.ite (measurableSet_le measurable_const
          ((continuous_norm.comp (continuous_const.sub continuous_id)).measurable))
          measurable_const measurable_const)).aestronglyMeasurable
      · split_ifs <;> simp
    have hint2 : Integrable fun y : UnitAddTorus ι => fejerKernelProd K (x - y) * gR y :=
      (integrable_fejerKernelProd_sub K x).mul_bdd
        (measurable_one.indicator hUm).aestronglyMeasurable (c := 1)
        (ae_of_all _ fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hgR01 y).1]; exact (hgR01 y).2)
    have hint3 : Integrable fun y : UnitAddTorus ι =>
        fejerKernelProd K (x - y) * (if δ ≤ ‖x - y‖ then 1 else 0) := by
      refine (integrable_fejerKernelProd_sub K x).mul_bdd ?_ (c := 1) (ae_of_all _ fun y => ?_)
      · exact (Measurable.ite (measurableSet_le measurable_const
          ((continuous_norm.comp (continuous_const.sub continuous_id)).measurable))
          measurable_const measurable_const).aestronglyMeasurable
      · split_ifs <;> simp
    have hlow : 1 - Fintype.card ι / (4 * K * δ ^ 2) ≤ GR x := by
      have h1 := integral_mono hint1 hint2 hpt
      have h2 : ∫ y, fejerKernelProd K (x - y) * (1 - (if δ ≤ ‖x - y‖ then 1 else 0)) =
          1 - ∫ y, fejerKernelProd K (x - y) * (if δ ≤ ‖x - y‖ then 1 else 0) := by
        simp_rw [mul_sub, mul_one]
        rw [integral_sub (integrable_fejerKernelProd_sub K x) hint3,
          integral_fejerKernelProd_sub hK x]
      have h3 := integral_fejerKernelProd_tail_le hK hδ x
      rw [h2] at h1
      simp only [hGR]
      linarith
    linarith
  -- integrate against `ν`
  have hGRm : Measurable GR := by
    have hc := continuous_fejerSmooth hK hgm hgb
    have : GR = fun x => (fejerSmooth K g x).re := by
      funext x; rw [hGeq x, Complex.ofReal_re]
    rw [this]
    exact Complex.continuous_re.measurable.comp hc.measurable
  have hGRint : Integrable GR ν := by
    refine Integrable.of_bound hGRm.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
    have := norm_fejerSmooth_le hK hgb x
    rw [hGeq x, Complex.norm_real] at this
    exact this
  have hstep1 : (ν (Metric.thickening δ Γ)).toReal ≤ 2 * ∫ x, GR x ∂ν := by
    have hmeas : MeasurableSet (Metric.thickening δ Γ) :=
      Metric.isOpen_thickening.measurableSet
    rw [← integral_const_mul]
    calc (ν (Metric.thickening δ Γ)).toReal =
          ∫ x, (Metric.thickening δ Γ).indicator 1 x ∂ν := by
          rw [integral_indicator_one hmeas, Measure.real]
      _ ≤ ∫ x, 2 * GR x ∂ν := by
          refine integral_mono ((integrable_const (1 : ℝ)).indicator hmeas)
            (hGRint.const_mul 2) fun x => ?_
          by_cases hx : x ∈ Metric.thickening δ Γ
          · rw [Set.indicator_of_mem hx]; simp only [Pi.one_apply]; linarith [hGRhalf x hx]
          · rw [Set.indicator_of_notMem hx]; linarith [hGR0 x]
  have hstep2 : ∫ x, GR x ∂ν ≤ (volume U).toReal + (2 * (K : ℝ) + 1) ^ Fintype.card ι * η := by
    have hmain := norm_integral_fejerSmooth_sub_le hK hgm hgb ν hη hν
    have hc0 : mFourierCoeff g 0 = ((volume U).toReal : ℂ) := by
      rw [mFourierCoeff_zero_eq]
      simp only [hg, hgR]
      rw [integral_complex_ofReal, integral_indicator_one hUm, Measure.real]
    have hint_eq : ∫ x, fejerSmooth K g x ∂ν = ((∫ x, GR x ∂ν : ℝ) : ℂ) := by
      simp_rw [hGeq]; exact integral_complex_ofReal
    rw [hint_eq, hc0] at hmain
    have hν1' : (ν Set.univ).toReal ≤ 1 := by
      calc (ν Set.univ).toReal ≤ (1 : ENNReal).toReal :=
            ENNReal.toReal_mono ENNReal.one_ne_top hν1
        _ = 1 := ENNReal.toReal_one
    have hre : ∫ x, GR x ∂ν - (ν Set.univ).toReal * (volume U).toReal ≤
        (2 * (K : ℝ) + 1) ^ Fintype.card ι * η := by
      have := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hmain)
      simpa using this
    have hprod : (ν Set.univ).toReal * (volume U).toReal ≤ (volume U).toReal :=
      mul_le_of_le_one_left ENNReal.toReal_nonneg hν1'
    linarith
  linarith

end GelfondSarnak.LocalLaws
