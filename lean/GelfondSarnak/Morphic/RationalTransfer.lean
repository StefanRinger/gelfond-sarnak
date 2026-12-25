import GelfondSarnak.Morphic.SameComponentReduction

/-!
# Rational projections under dominated invariant measures

Two facts used for the interval clause of `d:weight-spectrum`:

* a vector with absolutely continuous spectral measure is orthogonal to every eigenvector
  of the isometry (Fejér averages along the eigenvalue tend to the mass of the eigenvalue);
* if `μ ≤ K ν` are invariant, the map `L²(ν) → L²(μ)` intertwines the Koopman isometries,
  so it carries the closed rational eigenspan into the closed rational eigenspan.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology ComplexConjugate
open scoped BigOperators ENNReal InnerProductSpace

/-! ### Absolutely continuous vectors are orthogonal to eigenvectors -/

theorem fourier_natCast_eq_pow (k : ℕ) (t : Circle1) :
    fourier (k : ℤ) t = (fourier 1 t) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring, fourier_add, ih, pow_succ]

theorem norm_fourier_apply (n : ℤ) (t : Circle1) : ‖fourier n t‖ = 1 := by
  rw [fourier_apply]
  exact Circle.norm_coe _

theorem fourier_one_injective : Function.Injective fun t : Circle1 => fourier 1 t := by
  intro s t h
  simp only [fourier_one] at h
  exact AddCircle.injective_toCircle one_ne_zero (Circle.coe_injective h)

/-- `‖∑_{k<K} w^k‖ ≤ 2 / ‖w - 1‖` on the unit circle away from `1`. -/
theorem norm_geom_sum_le {w : ℂ} (hw : ‖w‖ = 1) (h1 : w ≠ 1) (K : ℕ) :
    ‖∑ k ∈ Finset.range K, w ^ k‖ ≤ 2 / ‖w - 1‖ := by
  rw [geom_sum_eq h1, norm_div]
  have hpos : 0 < ‖w - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h1)
  gcongr
  calc ‖w ^ K - 1‖ ≤ ‖w ^ K‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, hw, one_pow, norm_one]; norm_num

theorem norm_geom_sum_le_card {w : ℂ} (hw : ‖w‖ = 1) (K : ℕ) :
    ‖∑ k ∈ Finset.range K, w ^ k‖ ≤ K := by
  calc ‖∑ k ∈ Finset.range K, w ^ k‖ ≤ ∑ k ∈ Finset.range K, ‖w ^ k‖ := norm_sum_le _ _
    _ = K := by simp [norm_pow, hw]

/-- Points of the circle are Haar-null. -/
theorem volume_singleton_circle (α : Circle1) : (volume : Measure Circle1) {α} = 0 := by
  have hle : ∀ n : ℕ, (volume : Measure Circle1) {α} ≤ ENNReal.ofReal (2 * (1 / ((n : ℝ) + 1))) := by
    intro n
    calc (volume : Measure Circle1) {α} ≤ volume (Metric.closedBall α (1 / ((n : ℝ) + 1))) :=
          measure_mono (Set.singleton_subset_iff.mpr (Metric.mem_closedBall_self (by positivity)))
      _ = ENNReal.ofReal (min 1 (2 * (1 / ((n : ℝ) + 1)))) := AddCircle.volume_closedBall (T := 1) (x := α) _
      _ ≤ ENNReal.ofReal (2 * (1 / ((n : ℝ) + 1))) := ENNReal.ofReal_le_ofReal (min_le_right _ _)
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (2 * (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 (2 * 0)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    rw [mul_zero] at h1
    simpa using (ENNReal.tendsto_ofReal h1)
  exact le_antisymm (ge_of_tendsto' hlim hle) bot_le

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The eigenvector identity `⟪a, f⟫ = ⟪conj(c)^k Uᵏ a, f⟫` for `U f = c f`. -/
theorem inner_eq_inner_iterate_of_eigen {U : H →ₗᵢ[ℂ] H} {f : H} {c : ℂ}
    (hf : U f = c • f) (a : H) (k : ℕ) :
    ⟪a, f⟫_ℂ = ⟪(conj c) ^ k • (⇑U)^[k] a, f⟫_ℂ := by
  have hfk : (⇑U)^[k] f = c ^ k • f := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Function.iterate_succ_apply', ih, map_smul, hf, smul_smul, pow_succ, mul_comm]
  have h1 := inner_iterate_iterate_same U k a f
  rw [hfk, inner_smul_right] at h1
  rw [inner_smul_left, map_pow, Complex.conj_conj, ← h1]

/-- Paper, used in the interval clause of d:weight-spectrum and in the closedness argument
after `d:projected-flatness`: a vector with absolutely continuous spectral measure is
orthogonal to every eigenvector with an eigenvalue on the unit circle. -/
theorem inner_eq_zero_of_hasACSpectrum_of_eigen {U : H →ₗᵢ[ℂ] H} {a f : H}
    (ha : HasACSpectrum U a) {α : Circle1} (hf : U f = fourier 1 α • f) :
    ⟪a, f⟫_ℂ = 0 := by
  obtain ⟨σ, hσ, hac⟩ := ha
  have := hσ.1
  set c : ℂ := fourier 1 α with hc
  have hcn : ‖c‖ = 1 := norm_fourier_apply 1 α
  -- Fejér averages along the eigenvalue
  set coef : ℕ → ℕ → ℂ := fun K k => (conj c) ^ k / K with hcoef
  set M : ℕ → H := fun K => ∑ k ∈ Finset.range K, coef K k • (⇑U)^[k] a with hM
  have hinner : ∀ K : ℕ, 1 ≤ K → ⟪a, f⟫_ℂ = ⟪M K, f⟫_ℂ := by
    intro K hK
    have hK0 : (K : ℂ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
    rw [hM, sum_inner]
    have : ∀ k ∈ Finset.range K, ⟪coef K k • (⇑U)^[k] a, f⟫_ℂ = ⟪a, f⟫_ℂ / K := by
      intro k _
      simp only [hcoef]
      rw [show (conj c) ^ k / (K : ℂ) = (K : ℂ)⁻¹ * (conj c) ^ k by ring, ← smul_smul,
        inner_smul_left, ← inner_eq_inner_iterate_of_eigen hf a k]
      simp [div_eq_inv_mul]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  -- the norms of the averages tend to zero
  set g : ℕ → Circle1 → ℝ := fun K t =>
    ‖∑ k ∈ Finset.range K, coef K k * fourier (k : ℤ) t‖ ^ 2 with hg
  have hnorm : ∀ K, ‖M K‖ ^ 2 = ∫ t, g K t ∂σ := fun K => norm_sq_poly_eq_integral hσ K (coef K)
  have hgw : ∀ K t, g K t =
      (‖∑ k ∈ Finset.range K, (conj c * fourier 1 t) ^ k‖ / K) ^ 2 := by
    intro K t
    simp only [hg, hcoef]
    congr 1
    rw [show (∑ k ∈ Finset.range K, (conj c) ^ k / (K : ℂ) * fourier (k : ℤ) t) =
        (∑ k ∈ Finset.range K, (conj c * fourier 1 t) ^ k) / K by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [fourier_natCast_eq_pow, mul_pow]; ring]
    rw [norm_div, Complex.norm_natCast]
  have hwn : ∀ t, ‖conj c * fourier 1 t‖ = 1 := fun t => by
    rw [norm_mul, Complex.norm_conj, hcn, norm_fourier_apply, one_mul]
  have hbound : ∀ K, 1 ≤ K → ∀ t, ‖g K t‖ ≤ 1 := by
    intro K hK t
    rw [hgw, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
    have h1 : ‖∑ k ∈ Finset.range K, (conj c * fourier 1 t) ^ k‖ / K ≤ 1 := by
      rw [div_le_one hKpos]; exact norm_geom_sum_le_card (hwn t) K
    have h0 : 0 ≤ ‖∑ k ∈ Finset.range K, (conj c * fourier 1 t) ^ k‖ / K := by positivity
    nlinarith
  have hpt : ∀ t, t ≠ α → Tendsto (fun K => g K t) atTop (𝓝 0) := by
    intro t ht
    have hw1 : conj c * fourier 1 t ≠ 1 := by
      intro h
      apply ht
      apply fourier_one_injective
      have hcc : conj c * c = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hcn]; norm_num
      calc fourier 1 t = c * (conj c * fourier 1 t) := by
            rw [← mul_assoc, mul_comm c, hcc, one_mul]
        _ = c := by rw [h, mul_one]
    set w := conj c * fourier 1 t
    have hle : ∀ K, 1 ≤ K → g K t ≤ (2 / ‖w - 1‖) ^ 2 * (1 / (K : ℝ)) ^ 2 := by
      intro K hK
      rw [hgw, ← mul_pow]
      have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
      gcongr
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (norm_geom_sum_le (hwn t) hw1 K) hKpos.le
    have hlim : Tendsto (fun K : ℕ => (2 / ‖w - 1‖) ^ 2 * (1 / (K : ℝ)) ^ 2) atTop (𝓝 0) := by
      have := (tendsto_one_div_atTop_nhds_zero_nat.pow 2).const_mul ((2 / ‖w - 1‖) ^ 2)
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun K => by positivity)
      ((eventually_ge_atTop 1).mono fun K hK => hle K hK) hlim
  have hα : σ {α} = 0 := hac (volume_singleton_circle α)
  have hae : ∀ᵐ t ∂σ, Tendsto (fun K => g K t) atTop (𝓝 0) := by
    have : ∀ᵐ t ∂σ, t ≠ α := by
      rw [ae_iff]; simpa using hα
    filter_upwards [this] with t ht using hpt t ht
  have hint : Tendsto (fun K => ∫ t, g K t ∂σ) atTop (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (μ := σ) (fun _ => (1 : ℝ))
      (Eventually.of_forall fun K => (Continuous.aestronglyMeasurable (by
        simp only [hg]; fun_prop)))
      ((eventually_ge_atTop 1).mono fun K hK => Eventually.of_forall (hbound K hK))
      (integrable_const 1) hae
    simpa using this
  -- conclusion
  have hMlim : Tendsto (fun K => ‖M K‖) atTop (𝓝 0) := by
    have h2 : Tendsto (fun K => ‖M K‖ ^ 2) atTop (𝓝 0) := by
      simpa only [hnorm] using hint
    have h3 := h2.sqrt
    simp only [Real.sqrt_zero] at h3
    refine h3.congr fun K => ?_
    rw [Real.sqrt_sq (norm_nonneg _)]
  have hle : ∀ K, 1 ≤ K → ‖⟪a, f⟫_ℂ‖ ≤ ‖M K‖ * ‖f‖ := fun K hK => by
    rw [hinner K hK]; exact norm_inner_le_norm _ _
  have hlim2 : Tendsto (fun K => ‖M K‖ * ‖f‖) atTop (𝓝 0) := by
    simpa using hMlim.mul_const ‖f‖
  have h0 : ‖⟪a, f⟫_ℂ‖ ≤ 0 :=
    ge_of_tendsto hlim2 ((eventually_ge_atTop 1).mono fun K hK => hle K hK)
  exact norm_le_zero_iff.mp h0

/-- An absolutely continuous vector is orthogonal to the closed rational eigenspan:
`𝓡a = 0`. -/
theorem rationalProjection_eq_zero_of_hasACSpectrum [CompleteSpace H] {U : H →ₗᵢ[ℂ] H}
    {a : H} (ha : HasACSpectrum U a) : rationalProjection U a = 0 := by
  have hmem : a ∈ (rationalEigenspan U)ᗮ := by
    rw [rationalEigenspan, Submodule.orthogonal_closure, Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction (p := fun u _ => ⟪u, a⟫_ℂ = 0) ?_ ?_ ?_ ?_ hu
    · rintro v ⟨α, -, hv⟩
      rw [inner_eq_zero_symm]
      exact inner_eq_zero_of_hasACSpectrum_of_eigen ha hv
    · simp
    · intro x y _ _ hx hy
      rw [inner_add_left, hx, hy, add_zero]
    · intro c x _ hx
      rw [inner_smul_left, hx, mul_zero]
  rw [rationalProjection, Submodule.starProjection_apply,
    Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr hmem]
  rfl

/-- A vector of the closed rational eigenspan is fixed by `𝓡`. -/
theorem rationalProjection_eq_self [CompleteSpace H] {U : H →ₗᵢ[ℂ] H} {v : H}
    (hv : v ∈ rationalEigenspan U) : rationalProjection U v = v :=
  Submodule.starProjection_eq_self_iff.mpr hv

/-! ### Restriction of `L²` classes to a dominated measure -/

section Restrict

variable {Z : Type*} [MeasurableSpace Z] {μ ν : Measure Z} {K : ℝ≥0∞}

/-- The map `L²(ν) → L²(μ)` for `μ ≤ K ν`. -/
def lpRestrict (hK : K ≠ ∞) (hle : μ ≤ K • ν) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f => ((Lp.memLp f).of_measure_le_smul hK hle).toLp f
      map_add' := fun f g =>
        (MemLp.toLp_congr _ (((Lp.memLp f).of_measure_le_smul hK hle).add
          ((Lp.memLp g).of_measure_le_smul hK hle))
          ((Measure.absolutelyContinuous_of_le_smul hle).ae_le (Lp.coeFn_add f g))).trans
          (MemLp.toLp_add _ _)
      map_smul' := fun c f =>
        (MemLp.toLp_congr _ (((Lp.memLp f).of_measure_le_smul hK hle).const_smul c)
          ((Measure.absolutelyContinuous_of_le_smul hle).ae_le (Lp.coeFn_smul c f))).trans
          (MemLp.toLp_const_smul c _) }
    (K ^ (1 / (2 : ℝ≥0∞)).toReal).toReal (fun f => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hb := eLpNorm_le_of_measure_le_smul (f := (f : Z → ℂ)) (p := 2) hle
      rw [smul_eq_mul] at hb
      rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hK) (Lp.eLpNorm_ne_top f)) hb)

theorem lpRestrict_apply (hK : K ≠ ∞) (hle : μ ≤ K • ν) (f : Lp ℂ 2 ν) :
    lpRestrict hK hle f = ((Lp.memLp f).of_measure_le_smul hK hle).toLp f := rfl

theorem lpRestrict_ae (hK : K ≠ ∞) (hle : μ ≤ K • ν) (f : Lp ℂ 2 ν) :
    (lpRestrict hK hle f : Z → ℂ) =ᵐ[μ] f := by
  rw [lpRestrict_apply]
  exact MemLp.coeFn_toLp _

theorem lpRestrict_toLp (hK : K ≠ ∞) (hle : μ ≤ K • ν) {G : Z → ℂ} (hGν : MemLp G 2 ν)
    (hGμ : MemLp G 2 μ) : lpRestrict hK hle (hGν.toLp G) = hGμ.toLp G := by
  rw [lpRestrict_apply]
  exact MemLp.toLp_congr ((Lp.memLp _).of_measure_le_smul hK hle) hGμ
    ((Measure.absolutelyContinuous_of_le_smul hle).ae_le (MemLp.coeFn_toLp hGν))

theorem lpRestrict_koopman (hK : K ≠ ∞) (hle : μ ≤ K • ν) {S : Z → Z}
    (hSμ : MeasurePreserving S μ μ) (hSν : MeasurePreserving S ν ν) (f : Lp ℂ 2 ν) :
    lpRestrict hK hle (koopman hSν f) = koopman hSμ (lpRestrict hK hle f) := by
  have hac := Measure.absolutelyContinuous_of_le_smul hle
  refine Lp.ext ?_
  have h1 : (lpRestrict hK hle (koopman hSν f) : Z → ℂ) =ᵐ[μ] (f : Z → ℂ) ∘ S :=
    (lpRestrict_ae hK hle _).trans (hac.ae_le (Lp.coeFn_compMeasurePreserving f hSν))
  have h2 : (koopman hSμ (lpRestrict hK hle f) : Z → ℂ) =ᵐ[μ] (f : Z → ℂ) ∘ S :=
    (Lp.coeFn_compMeasurePreserving (lpRestrict hK hle f) hSμ).trans
      ((lpRestrict_ae hK hle f).comp_tendsto hSμ.quasiMeasurePreserving.tendsto_ae)
  exact h1.trans h2.symm

/-- The restriction carries the closed rational eigenspan into the closed rational
eigenspan. -/
theorem lpRestrict_mem_rationalEigenspan (hK : K ≠ ∞) (hle : μ ≤ K • ν) {S : Z → Z}
    (hSμ : MeasurePreserving S μ μ) (hSν : MeasurePreserving S ν ν) {v : Lp ℂ 2 ν}
    (hv : v ∈ rationalEigenspan (koopman hSν)) :
    lpRestrict hK hle v ∈ rationalEigenspan (koopman hSμ) := by
  set Φ := lpRestrict hK hle with hΦ
  have heig : Φ '' rationalEigenvectors (koopman hSν) ⊆ rationalEigenvectors (koopman hSμ) := by
    rintro _ ⟨w, ⟨α, hα, hw⟩, rfl⟩
    refine ⟨α, hα, ?_⟩
    rw [← lpRestrict_koopman hK hle hSμ hSν, hw, map_smul]
  have hspan : (Φ '' (Submodule.span ℂ (rationalEigenvectors (koopman hSν)) : Set _)) ⊆
      Submodule.span ℂ (rationalEigenvectors (koopman hSμ)) := by
    have hle' : Submodule.span ℂ (rationalEigenvectors (koopman hSν)) ≤
        (Submodule.span ℂ (rationalEigenvectors (koopman hSμ))).comap
          (Φ : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 μ) :=
      Submodule.span_le.mpr fun w hw => Submodule.subset_span (heig ⟨w, hw, rfl⟩)
    rintro _ ⟨w, hw, rfl⟩
    exact hle' hw
  have hv' : v ∈ closure (Submodule.span ℂ (rationalEigenvectors (koopman hSν)) : Set _) := by
    rw [← Submodule.topologicalClosure_coe]; exact hv
  have h1 := image_closure_subset_closure_image Φ.continuous ⟨v, hv', rfl⟩
  show Φ v ∈ ((Submodule.span ℂ (rationalEigenvectors (koopman hSμ))).topologicalClosure : Set _)
  rw [Submodule.topologicalClosure_coe]
  exact closure_mono hspan h1

end Restrict

end

end GelfondSarnak.Morphic
