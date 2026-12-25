import GelfondSarnak.Morphic.TwistBranches
import GelfondSarnak.Morphic.WeightIntervals
import GelfondSarnak.Morphic.WeightGeneral
import GelfondSarnak.Morphic.CyclicTuples

/-!
# The case `τ ≠ 0` of `d:height-projection`: absolutely continuous spectra in the common model

Paper, proof of Theorem `d:weight-spectrum`, "Restoring the twist": "`ZA°` has zero nonzero
Fourier coefficients and thus constant spectral density. [...] The spectral measure of `ZA_α` is
the image of `|A_α|² dη_1` by `(x, …) ↦ α + τ/(2πx) (mod 1)`. [...] If `τ ≠ 0` it is absolutely
continuous", and Lemma `d:height-projection`: "The twist restoration above shows that `ZA°` and,
if `τ ≠ 0`, also `Z𝓡A` are absolutely continuous".

This file proves, for `τ ≠ 0`, that `ZA` has absolutely continuous spectral measure in the common
model (`IsTwistModel.hasACSpectrum_ZA`), and hence that the initial-interval weight coordinate of
one-bounded data with twist ratio `τ ≠ 0` has absolutely continuous spectrum
(`hasACSpectrum_oneBounded_twist`). The class of vectors with absolutely continuous spectral
measure is closed under sums (Fejér–Riesz), scalar multiples, rotation by `Z` of eigenvectors and
norm limits.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology Real
open scoped BigOperators ComplexConjugate InnerProductSpace ENNReal NNReal

/-! ### The absolutely continuous class -/

section Hilbert

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem HasACSpectrum.smul' {U : H →ₗᵢ[ℂ] H} {v : H} (h : HasACSpectrum U v) (c : ℂ) :
    HasACSpectrum U (c • v) := by
  obtain ⟨σ, hσ, hac⟩ := h
  exact ⟨_, hσ.smul c, Measure.smul_absolutelyContinuous.trans hac⟩

/-- Sums of absolutely continuous vectors are absolutely continuous (`σ_{v+w} ≤ 2(σ_v + σ_w)`). -/
theorem HasACSpectrum.add' (hH : MorphicInputs.HerglotzIsometry)
    (hD : MorphicInputs.SpectralDomination) {U : H →ₗᵢ[ℂ] H} {v w : H}
    (h1 : HasACSpectrum U v) (h2 : HasACSpectrum U w) : HasACSpectrum U (v + w) := by
  obtain ⟨σ₁, hσ₁, hr1⟩ := h1
  obtain ⟨σ₂, hσ₂, hr2⟩ := h2
  obtain ⟨σ, hσ⟩ := hH H U (v + w)
  refine ⟨σ, hσ, ?_⟩
  have hle := hσ.le_two_add hD hσ₁ hσ₂
  exact (Measure.absolutelyContinuous_of_le hle).trans
    (Measure.smul_absolutelyContinuous.trans (hr1.add_left hr2))

/-- Quantitative closedness: `σ_v(E) ≤ 2‖v − w‖²` on Lebesgue-null sets when `w` is absolutely
continuous. -/
theorem IsSpectralMeasure.measure_le_of_near_ac (hH : MorphicInputs.HerglotzIsometry)
    (hD : MorphicInputs.SpectralDomination) {U : H →ₗᵢ[ℂ] H} {v w : H} {σ : Measure Circle1}
    (hσ : IsSpectralMeasure U v σ) (hw : HasACSpectrum U w) {E : Set Circle1}
    (h0 : (volume : Measure Circle1) E = 0) : σ E ≤ ENNReal.ofReal (2 * ‖v - w‖ ^ 2) := by
  obtain ⟨τ, hτ, hτr⟩ := hw
  obtain ⟨σ', hσ'⟩ := hH H U (v - w)
  have hsum : IsSpectralMeasure U ((v - w) + w) σ := by rwa [sub_add_cancel]
  have hle := hsum.le_two_add hD hσ' hτ
  have h1 := Measure.le_iff'.mp hle E
  rw [Measure.smul_apply, Measure.add_apply, hτr h0, add_zero] at h1
  calc σ E ≤ ENNReal.ofReal 2 * σ' E := h1
    _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (‖v - w‖ ^ 2) := by gcongr; exact hσ'.measure_le E
    _ = ENNReal.ofReal (2 * ‖v - w‖ ^ 2) := (ENNReal.ofReal_mul (by norm_num)).symm

/-- Closedness of the absolutely continuous class. -/
theorem hasACSpectrum_of_approx (hH : MorphicInputs.HerglotzIsometry)
    (hD : MorphicInputs.SpectralDomination) {U : H →ₗᵢ[ℂ] H} {v : H}
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ w, HasACSpectrum U w ∧ 2 * ‖v - w‖ ^ 2 ≤ ε) :
    HasACSpectrum U v := by
  obtain ⟨σ, hσ⟩ := hH H U v
  refine ⟨σ, hσ, Measure.AbsolutelyContinuous.mk fun E _ h0 => ?_⟩
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
  obtain ⟨w, hw, hvw⟩ := happrox ε (NNReal.coe_pos.mpr hε)
  calc σ E ≤ ENNReal.ofReal (2 * ‖v - w‖ ^ 2) := hσ.measure_le_of_near_ac hH hD hw h0
    _ ≤ ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_le_ofReal hvw
    _ = 0 + ((ε : NNReal) : ENNReal) := by rw [ENNReal.ofReal_coe_nnreal, zero_add]

end Hilbert

/-- Rotation preserves absolute continuity. -/
theorem absolutelyContinuous_map_add {σ : Measure Circle1} (h : σ ≪ (volume : Measure Circle1))
    (α : Circle1) : σ.map (· + α) ≪ (volume : Measure Circle1) := by
  refine Measure.AbsolutelyContinuous.mk fun E hE h0 => ?_
  rw [Measure.map_apply (measurable_add_const α) hE]
  exact h (by rw [measure_preimage_add_right]; exact h0)

/-- Finite sums of `L²` functions with absolutely continuous vectors. -/
theorem hasACSpectrum_toLp_finsetSum (hH : MorphicInputs.HerglotzIsometry)
    (hD : MorphicInputs.SpectralDomination) {X : Type} [MeasurableSpace X] {μ : Measure X}
    {T : X → X} (hT : MeasurePreserving T μ μ) {ι : Type*} (F : ι → X → ℂ)
    (hF : ∀ i, MemLp (F i) 2 μ) (s : Finset ι) :
    (∀ i ∈ s, HasACSpectrum (koopman hT) ((hF i).toLp (F i))) →
      ∀ h : MemLp (∑ i ∈ s, F i) 2 μ, HasACSpectrum (koopman hT) (h.toLp (∑ i ∈ s, F i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _ h
    have e : h.toLp (∑ i ∈ (∅ : Finset ι), F i) = (MemLp.zero : MemLp (0 : X → ℂ) 2 μ).toLp 0 :=
      MemLp.toLp_congr _ _ (Eventually.of_forall fun x => by simp)
    rw [e, MemLp.toLp_zero]
    exact hasACSpectrum_zero _
  | insert a s ha ih =>
    intro hA h
    have hs : MemLp (∑ i ∈ s, F i) 2 μ := memLp_finsetSum' s fun i _ => hF i
    have e : h.toLp (∑ i ∈ insert a s, F i) = ((hF a).add hs).toLp (F a + ∑ i ∈ s, F i) :=
      MemLp.toLp_congr _ _ (Eventually.of_forall fun x => by rw [Finset.sum_insert ha])
    rw [e, MemLp.toLp_add (hF a) hs]
    exact (hA a (Finset.mem_insert_self a s)).add' hH hD
      (ih (fun i hi => hA i (Finset.mem_insert_of_mem hi)) hs)

/-! ### The common model with `τ ≠ 0` -/

namespace IsTwistModel

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {S : Ω → Ω} {x : Ω → ℝ}
  {A Z : Ω → ℂ} {τ : ℝ}

/-- `ZA°` has constant spectral density (paper: "`ZA°` has zero nonzero Fourier coefficients and
thus constant spectral density"). -/
theorem hasACSpectrum_mulZ_projCoord (h : IsTwistModel μ S x A Z τ) (hflat : h.ProjectedFlat) :
    HasACSpectrum (koopman h.mp) (h.mulZ h.projCoord) := by
  have := h.prob
  set a := h.projCoord with hadef
  set v := h.mulZ a with hvdef
  have ham : Measurable (a : Ω → ℂ) := (Lp.stronglyMeasurable a).measurable
  have hcorr : ∀ k : ℕ, 1 ≤ k → ⟪v, (⇑(koopman h.mp))^[k] v⟫_ℂ = 0 := by
    intro k hk
    rw [hvdef, mulZ, inner_toLp_koopman_iterate]
    set G : Ω → ℂ := fun ω => conj (a ω) * a (S^[k] ω) with hGdef
    have hSk : Measurable (S^[k]) := (h.mp.iterate k).measurable
    have hGm : Measurable G := (Complex.continuous_conj.measurable.comp ham).mul (ham.comp hSk)
    have hG : Integrable G μ := by
      have h1 : MemLp (fun ω => conj (a ω)) 2 μ := (Lp.memLp a).star
      have h2 : MemLp (fun ω => a (S^[k] ω)) 2 μ :=
        (Lp.memLp a).comp_measurePreserving (h.mp.iterate k)
      exact h1.integrable_mul h2
    have hIic : ∀ c : ℝ, ∫ ω in x ⁻¹' Set.Iic c, G ω ∂μ = 0 := by
      intro c
      rcases lt_or_ge 0 c with hc | hc
      · exact hflat k hk c hc
      · have hnull : μ (x ⁻¹' Set.Iic c) = 0 :=
          measure_mono_null (fun ω (hω : x ω ≤ c) => show ¬ 0 < x ω from
            not_lt.mpr (hω.trans hc)) (ae_iff.mp h.x_pos)
        exact setIntegral_measure_zero _ hnull
    set φ : ℝ → ℂ := fun t => Complex.exp ((((k : ℝ) * (τ / t) : ℝ) : ℂ) * Complex.I) with hφdef
    have hφm : Measurable φ :=
      ((Complex.measurable_ofReal.comp (measurable_const.mul
        (measurable_const.div measurable_id))).mul_const _).cexp
    have hφb : ∀ t, ‖φ t‖ ≤ 1 := fun t => by
      rw [hφdef, Complex.norm_exp_ofReal_mul_I]
    have hzero := integral_comp_mul_eq_zero_of_Iic h.meas_x hGm hG hIic hφm hφb
    rw [← hzero]
    refine integral_congr_ae ?_
    filter_upwards [h.twist_iterate k] with ω hω
    rw [hω, map_mul]
    have hz : conj (Z ω) * Z ω = 1 := by
      rw [Complex.conj_mul', h.norm_Z]; simp
    simp only [hGdef, hφdef]
    calc conj (Z ω) * conj (a ω) *
          (Complex.exp ((((k : ℝ) * (τ / x ω) : ℝ) : ℂ) * Complex.I) * Z ω * a (S^[k] ω))
        = Complex.exp ((((k : ℝ) * (τ / x ω) : ℝ) : ℂ) * Complex.I) *
            (conj (a ω) * a (S^[k] ω)) * (conj (Z ω) * Z ω) := by ring
      _ = _ := by rw [hz, mul_one]
  refine ⟨(‖v‖ ^ 2).toNNReal • (volume : Measure Circle1), ⟨inferInstance, fun n => ?_⟩,
    Measure.AbsolutelyContinuous.mk fun E _ h0 => by rw [Measure.smul_apply, h0, smul_zero]⟩
  rw [integral_smul_nnreal_measure]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hvol : (volume : Measure Circle1).real Set.univ = 1 := by
      simp [Measure.real, AddCircle.measure_univ]
    simp only [Nat.cast_zero, Function.iterate_zero, id_eq]
    simp_rw [fourier_zero]
    rw [integral_const, hvol, one_smul, inner_self_eq_norm_sq_to_K, NNReal.smul_def,
      Real.coe_toNNReal _ (sq_nonneg _), Complex.real_smul, mul_one]
    push_cast
    rfl
  · rw [integral_fourier_volume (by exact_mod_cast hn.ne'), smul_zero, hcorr n hn]

/-- For `τ ≠ 0`, `Z` times a rational eigenvector is absolutely continuous: its spectral measure
is the image of the absolutely continuous height law `|w|² dμ ∘ x⁻¹` under
`t ↦ q + τ/(2πt) (mod 1)`. -/
theorem hasACSpectrum_mulZ_eigen (h : IsTwistModel μ S x A Z τ) (hτ : τ ≠ 0) {w : Lp ℂ 2 μ}
    (hw : w ∈ rationalEigenvectors (koopman h.mp)) : HasACSpectrum (koopman h.mp) (h.mulZ w) := by
  have := h.prob
  obtain ⟨α, ⟨q, rfl⟩, hα⟩ := hw
  set U := koopman h.mp with hU
  have hpow : ∀ n : ℕ, (⇑U)^[n] w = fourier (n : ℤ) (((q : ℝ) : Circle1)) • w := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, map_smul, hα, smul_smul]
      congr 1
      rw [fourier_coe_apply, fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add]
      congr 1
      push_cast
      ring
  have hwS : ∀ n : ℕ, ∀ᵐ ω ∂μ, w (S^[n] ω) = fourier (n : ℤ) (((q : ℝ) : Circle1)) * w ω := by
    intro n
    have a1 := koopman_iterate_ae_Lp h.mp w n
    rw [hpow n] at a1
    filter_upwards [a1, Lp.coeFn_smul (fourier (n : ℤ) (((q : ℝ) : Circle1))) w] with ω h1 h2
    rw [← Function.comp_apply (f := (w : Ω → ℂ)), ← h1, h2, Pi.smul_apply, smul_eq_mul]
  set d : Ω → NNReal := fun ω => ‖w ω‖₊ ^ 2 with hddef
  have hdm : Measurable d := ((Lp.stronglyMeasurable w).measurable.nnnorm).pow_const 2
  have hdint : Integrable (fun ω => ‖w ω‖ ^ 2) μ := (Lp.memLp w).integrable_norm_pow two_ne_zero
  have hlin : ∫⁻ ω, (d ω : ENNReal) ∂μ ≠ ⊤ := by
    have := hdint.lintegral_lt_top
    refine ne_of_lt (lt_of_le_of_lt (le_of_eq ?_) this)
    refine lintegral_congr fun ω => ?_
    simp only [hddef, ENNReal.coe_pow]
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rfl
  haveI : IsFiniteMeasure (μ.withDensity fun ω => (d ω : ENNReal)) :=
    isFiniteMeasure_withDensity hlin
  set ρ := (μ.withDensity fun ω => (d ω : ENNReal)).map x with hρdef
  have hρac : ρ ≪ volume :=
    ((withDensity_absolutelyContinuous μ _).map h.meas_x).trans h.x_ac
  have hρpos : ρ (Set.Iic 0) = 0 := by
    rw [hρdef, Measure.map_apply h.meas_x measurableSet_Iic]
    exact withDensity_absolutelyContinuous μ _ (measure_mono_null
      (fun ω (hω : x ω ≤ 0) => show ¬ 0 < x ω from not_lt.mpr hω) (ae_iff.mp h.x_pos))
  have hmeasT : Measurable (twistMap (q : ℝ) τ) := measurable_twistMap _ _
  refine ⟨ρ.map (twistMap (q : ℝ) τ), ⟨inferInstance, fun n => ?_⟩,
    map_twist_absolutelyContinuous hρac hρpos hτ (q : ℝ)⟩
  rw [integral_map hmeasT.aemeasurable (fourier _).continuous.aestronglyMeasurable,
    hρdef, integral_map h.meas_x.aemeasurable
      ((fourier _).continuous.comp_aestronglyMeasurable hmeasT.aemeasurable.aestronglyMeasurable),
    integral_withDensity_eq_integral_smul hdm]
  rw [mulZ, inner_toLp_koopman_iterate]
  simp only [fourier_twistMap]
  refine integral_congr_ae ?_
  filter_upwards [h.twist_iterate n, hwS n] with ω h1 h2
  rw [h1, h2, map_mul]
  have hz : conj (Z ω) * Z ω = 1 := by
    rw [Complex.conj_mul', h.norm_Z]; simp
  have hw2 : conj (w ω) * w ω = ((‖w ω‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul']; push_cast; rfl
  rw [NNReal.smul_def, Complex.real_smul]
  simp only [hddef, NNReal.coe_pow, coe_nnnorm]
  calc ((‖w ω‖ ^ 2 : ℝ) : ℂ) * (fourier (n : ℤ) (((q : ℝ) : Circle1)) *
        Complex.exp ((((n : ℝ) * (τ / x ω) : ℝ) : ℂ) * Complex.I))
      = fourier (n : ℤ) (((q : ℝ) : Circle1)) *
          Complex.exp ((((n : ℝ) * (τ / x ω) : ℝ) : ℂ) * Complex.I) * (conj (w ω) * w ω) *
          (conj (Z ω) * Z ω) := by rw [hw2, hz]; push_cast; ring
    _ = conj (Z ω) * conj (w ω) * (Complex.exp ((((n : ℝ) * (τ / x ω) : ℝ) : ℂ) *
          Complex.I) * Z ω * (fourier (n : ℤ) (((q : ℝ) : Circle1)) * w ω)) := by ring

theorem hasACSpectrum_mulZ_of_mem_span (hH : MorphicInputs.HerglotzIsometry)
    (hD : MorphicInputs.SpectralDomination) (h : IsTwistModel μ S x A Z τ) (hτ : τ ≠ 0)
    {w : Lp ℂ 2 μ} (hw : w ∈ Submodule.span ℂ (rationalEigenvectors (koopman h.mp))) :
    HasACSpectrum (koopman h.mp) (h.mulZ w) := by
  induction hw using Submodule.span_induction with
  | mem v hv => exact h.hasACSpectrum_mulZ_eigen hτ hv
  | zero => rw [h.mulZ_zero]; exact hasACSpectrum_zero _
  | add v w _ _ hv hw => rw [h.mulZ_add]; exact hv.add' hH hD hw
  | smul c v _ hv => rw [h.mulZ_smul]; exact hv.smul' c

/-- For `τ ≠ 0`, `Z𝓡A` and more generally `Z` times the closed rational eigenspan is absolutely
continuous (closedness of the class). -/
theorem hasACSpectrum_mulZ_of_mem_eigenspan (hH : MorphicInputs.HerglotzIsometry)
    (hD : MorphicInputs.SpectralDomination) (h : IsTwistModel μ S x A Z τ) (hτ : τ ≠ 0)
    {w : Lp ℂ 2 μ} (hw : w ∈ rationalEigenspan (koopman h.mp)) :
    HasACSpectrum (koopman h.mp) (h.mulZ w) := by
  refine hasACSpectrum_of_approx hH hD fun ε hε => ?_
  rw [rationalEigenspan, ← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hw
  have hδ : 0 < Real.sqrt (ε / 2) := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨w', hw', hdist⟩ := Metric.mem_closure_iff.mp hw _ hδ
  refine ⟨h.mulZ w', h.hasACSpectrum_mulZ_of_mem_span hH hD hτ hw', ?_⟩
  rw [← h.mulZ_sub, h.norm_mulZ, ← dist_eq_norm]
  have h1 : dist w w' ^ 2 ≤ ε / 2 := by
    have := pow_le_pow_left₀ dist_nonneg hdist.le 2
    rwa [Real.sq_sqrt (by positivity)] at this
  linarith

/-- Paper, d:height-projection, case `τ ≠ 0`, in the common model: `ZA = ZA° + Z𝓡A` is
absolutely continuous. -/
theorem hasACSpectrum_ZA (hH : MorphicInputs.HerglotzIsometry)
    (hD : MorphicInputs.SpectralDomination) (h : IsTwistModel μ S x A Z τ) (hτ : τ ≠ 0)
    (hflat : h.ProjectedFlat) (hZA : MemLp (fun ω => Z ω * A ω) 2 μ) :
    HasACSpectrum (koopman h.mp) (hZA.toLp fun ω => Z ω * A ω) := by
  have e1 : hZA.toLp (fun ω => Z ω * A ω) = h.mulZ (h.memLp_A.toLp A) := by
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [MemLp.coeFn_toLp h.memLp_A] with ω hω
    rw [hω]
  have e2 : h.memLp_A.toLp A = h.projCoord +
      rationalProjection (koopman h.mp) (h.memLp_A.toLp A) := by
    rw [projCoord, sub_add_cancel]
  rw [e1, e2, h.mulZ_add]
  refine (h.hasACSpectrum_mulZ_projCoord hflat).add' hH hD ?_
  exact h.hasACSpectrum_mulZ_of_mem_eigenspan hH hD hτ
    (Submodule.starProjection_apply_mem _ _)

end IsTwistModel

/-! ### One-bounded weights on initial intervals with a nonzero twist ratio -/

/-- Paper, d:height-projection, case `τ ≠ 0`, for one-bounded weights on initial intervals:
if the chosen twists satisfy `t_j/N_j → τ ≠ 0` and equation (d:unique-twist), the weight
coordinate of every initial-interval limit has absolutely continuous spectrum. Proof: the common
model at height one (`exists_modelLimit`, `IsModelLimit.isTwistModel`), Proposition
d:projected-flatness (`ProjectedFlatnessModel`), `IsTwistModel.hasACSpectrum_ZA` and the equality
of autocorrelations with `ZA` (`IsModelLimit.integral_corr`). -/
theorem hasACSpectrum_oneBounded_twist (hH : MorphicInputs.HerglotzIsometry)
    (hD : MorphicInputs.SpectralDomination) (hF : ProjectedFlatnessModel)
    {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ} {τ : ℝ} (hτ : τ ≠ 0)
    (hN : Tendsto N atTop atTop) (hN1 : ∀ j, 1 ≤ N j) (hb : ∀ j n, ‖u j n‖ ≤ 1)
    (hu : ∀ j, CoprimeMultiplicative (u j)) (h1 : ∀ j, u j 1 = 1)
    (ht : Tendsto (fun j => t j / N j) atTop (𝓝 τ))
    (hU : UniqueTwist N (fun j => aArr (u j) (t j)))
    {η : Measure Seq2} (hη : IsWeightLimit (fun _ => 1) N u η)
    (hS : MeasurePreserving shift2 η η) (hB : MemLp coord0 2 η) :
    HasACSpectrum (koopman hS) (hB.toLp coord0) := by
  obtain ⟨ψ, hψ, ξ, hξ⟩ := exists_modelLimit N u t hN1 hb
  have hN' : Tendsto (fun j => N (ψ j)) atTop atTop := hN.comp hψ.tendsto_atTop
  have ht' : Tendsto (fun j => t (ψ j) / N (ψ j)) atTop (𝓝 τ) := ht.comp hψ.tendsto_atTop
  have hTM : IsTwistModel ξ modelShift modelX modelA modelZ τ :=
    IsModelLimit.isTwistModel hξ hN' (fun j => hN1 _) (fun j n => hb _ _) ht'
  have hflat := hF (fun j => N (ψ j)) (fun j => u (ψ j)) (fun j => t (ψ j)) τ hN'
    (fun j => hN1 _) (fun j n => hb _ _) (fun j => hu _) (fun j => h1 _) ht' (hU.comp hψ) ξ hξ
    hTM
  have hη' := hη.comp_subseq hψ
  have := hTM.prob
  have hZA : MemLp (fun ω => modelZ ω * modelA ω) 2 ξ :=
    MemLp.of_bound (hTM.meas_Z.mul hTM.meas_A).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by rw [norm_mul, hTM.norm_Z, one_mul]; exact hTM.norm_A ω)
  obtain ⟨σ, hσ, hac⟩ := hTM.hasACSpectrum_ZA hH hD hτ hflat hZA
  refine ⟨σ, ⟨hσ.1, fun n => ?_⟩, hac⟩
  rw [hσ.2 n, inner_toLp_koopman_iterate, inner_coord0_koopman_iterate,
    IsModelLimit.integral_corr hξ hη' (fun j => hN1 _) (fun j n => hb _ _) n]

end
end GelfondSarnak.Morphic
