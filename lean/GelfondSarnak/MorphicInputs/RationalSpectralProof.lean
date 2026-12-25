import GelfondSarnak.MorphicInputs.SpectralVectors
import Mathlib.Analysis.InnerProductSpace.MeanErgodic

/-!
# Proof of `RationalSpectralSubspace`

Paper, Section `sec:morphic`, proof of `d:main`: "If the spectral measure of `v` is an
absolutely continuous measure plus a measure carried by `ℚ/ℤ`, then `v − 𝓡v` has absolutely
continuous spectrum", `𝓡` the orthogonal projection onto the closed span `E` of the eigenvectors
with root-of-unity eigenvalues.

Proof for a linear isometry `U` of a complex Hilbert space `H`:

* `E` and `E^⊥` are `U`-invariant (`map_mem_rationalEigenspan`, `map_mem_rationalEigenspan_orth`;
  for an eigenvector `Ue = λe`, `|λ| = 1`, one has `e = U(λ⁻¹e)`, so `⟪Ux, e⟫ = λ⁻¹⟪x, e⟫`);
  hence `σ_v = σ_{𝓡v} + σ_w` for `w = v − 𝓡v`, and `σ_w ≤ σ_v`.
* For `α ∈ ℚ/ℤ` the mean ergodic theorem (Mathlib) for `f = e(−α)U` gives
  `(1/N)∑_{n<N} fⁿw → Pw`, `P` the projection onto `{x | Ux = e(α)x} ⊆ E`, so
  `⟪w, (1/N)∑ fⁿw⟫ → ⟪w, Pw⟫ = 0`. The left side is `∫ (1/N)∑_{n<N} e(n(t−α)) dσ_w(t)`, which
  tends to `σ_w({α})` by dominated convergence (`specMeas_singleton_eq_zero`).
* So `σ_w(ℚ/ℤ) = 0`, and off `ℚ/ℤ` the measure `σ_w ≤ σ_ac + σ_r` is absolutely continuous.
-/

set_option autoImplicit false

namespace GelfondSarnak.MorphicInputs

noncomputable section

open MeasureTheory Filter Topology GelfondSarnak.Morphic
open scoped InnerProductSpace

theorem fourier_natCast_eq_pow (n : ℕ) (x : Circle1) :
    fourier (n : ℤ) x = (fourier (1 : ℤ) x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have e : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
    rw [e, fourier_add, ih, pow_succ]

theorem fourier_one_mul_eq (α t : Circle1) :
    fourier (1 : ℤ) (-α) * fourier (1 : ℤ) t = ((AddCircle.toCircle (-α + t) : Circle) : ℂ) := by
  rw [fourier_one, fourier_one, ← Circle.coe_mul, ← AddCircle.toCircle_add]

theorem fourier_one_mul_eq_one_iff (α t : Circle1) :
    fourier (1 : ℤ) (-α) * fourier (1 : ℤ) t = 1 ↔ t = α := by
  rw [fourier_one_mul_eq]
  constructor
  · intro h
    have h0 : AddCircle.toCircle (-α + t) = AddCircle.toCircle (0 : Circle1) := by
      apply Circle.coe_injective
      rw [h]; exact fourier_zero'.symm
    have h1 := AddCircle.injective_toCircle one_ne_zero h0
    rw [neg_add_eq_zero] at h1
    exact h1.symm
  · rintro rfl
    rw [neg_add_cancel]; exact fourier_zero'

theorem fourier_one_mul_neg (α : Circle1) : fourier (1 : ℤ) α * fourier (1 : ℤ) (-α) = 1 := by
  rw [mul_comm, fourier_one_mul_eq_one_iff]

/-- Averages of powers of a unimodular number. -/
theorem tendsto_avg_pow (z : ℂ) (hz : ‖z‖ = 1) :
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, z ^ n) atTop
      (𝓝 (if z = 1 then 1 else 0)) := by
  split_ifs with h1
  · subst h1
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    rw [inv_mul_cancel₀ this]
  · refine squeeze_zero_norm (a := fun N : ℕ => (N : ℝ)⁻¹ * (2 / ‖z - 1‖)) (fun N => ?_) ?_
    · rw [geom_sum_eq h1, norm_mul, norm_inv, Complex.norm_natCast, norm_div]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
      apply div_le_div_of_nonneg_right _ (norm_nonneg _)
      calc ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, hz, one_pow, norm_one]; norm_num
    · have := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (2 / ‖z - 1‖)
      simpa using this

theorem norm_avg_pow_le (z : ℂ) (hz : ‖z‖ = 1) (N : ℕ) :
    ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, z ^ n‖ ≤ 1 := by
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hs : ‖∑ n ∈ Finset.range N, z ^ n‖ ≤ N := by
    refine (norm_sum_le _ _).trans ?_
    simp [norm_pow, hz]
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0; simp
  · have hN : (0 : ℝ) < N := by exact_mod_cast hpos
    calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.range N, z ^ n‖ ≤ (N : ℝ)⁻¹ * N :=
          mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hN.le)
      _ = 1 := inv_mul_cancel₀ hN.ne'

section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (U : H →ₗᵢ[ℂ] H)

theorem map_mem_span_rationalEigenvectors {x : H}
    (hx : x ∈ Submodule.span ℂ (rationalEigenvectors U)) :
    U x ∈ Submodule.span ℂ (rationalEigenvectors U) := by
  induction hx using Submodule.span_induction with
  | mem e he =>
    obtain ⟨α, hα, he'⟩ := he
    rw [he']
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, hα, he'⟩)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [LinearIsometry.map_smul]; exact Submodule.smul_mem _ _ hx

theorem mem_closure_of_mem_rationalEigenspan {x : H} (hx : x ∈ rationalEigenspan U) :
    x ∈ closure (Submodule.span ℂ (rationalEigenvectors U) : Set H) := by
  rw [← Submodule.topologicalClosure_coe]; exact hx

/-- `E` is `U`-invariant. -/
theorem map_mem_rationalEigenspan {x : H} (hx : x ∈ rationalEigenspan U) :
    U x ∈ rationalEigenspan U := by
  have hcl : IsClosed {y : H | U y ∈ rationalEigenspan U} :=
    (Submodule.isClosed_topologicalClosure _).preimage U.continuous
  have hsub : (Submodule.span ℂ (rationalEigenvectors U) : Set H) ⊆
      {y : H | U y ∈ rationalEigenspan U} := fun y hy =>
    Submodule.le_topologicalClosure _ (map_mem_span_rationalEigenvectors U hy)
  exact closure_minimal hsub hcl (mem_closure_of_mem_rationalEigenspan U hx)

theorem iterate_mem_rationalEigenspan {x : H} (hx : x ∈ rationalEigenspan U) (n : ℕ) :
    (⇑U)^[n] x ∈ rationalEigenspan U := by
  induction n with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact map_mem_rationalEigenspan U ih

theorem rationalEigenvectors_subset {e : H} (he : e ∈ rationalEigenvectors U) :
    e ∈ rationalEigenspan U :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span he)

/-- `E^⊥` is `U`-invariant. -/
theorem map_mem_rationalEigenspan_orth {x : H} (hx : x ∈ (rationalEigenspan U)ᗮ) :
    U x ∈ (rationalEigenspan U)ᗮ := by
  have hS : rationalEigenvectors U ⊆ ((ℂ ∙ U x)ᗮ : Submodule ℂ H) := by
    intro e he
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
    obtain ⟨α, hα, he'⟩ := he
    have hc : fourier (1 : ℤ) α ≠ 0 := by
      intro h0; have := norm_fourier_apply 1 α; rw [h0, norm_zero] at this; norm_num at this
    have he2 : e = U ((fourier (1 : ℤ) α)⁻¹ • e) := by
      rw [LinearIsometry.map_smul, he', smul_smul, inv_mul_cancel₀ hc, one_smul]
    have hxe : ⟪x, e⟫_ℂ = 0 :=
      Submodule.inner_left_of_mem_orthogonal (rationalEigenvectors_subset U ⟨α, hα, he'⟩) hx
    rw [he2, LinearIsometry.inner_map_map, inner_smul_right, hxe, mul_zero]
  have hspan : Submodule.span ℂ (rationalEigenvectors U) ≤ (ℂ ∙ U x)ᗮ := Submodule.span_le.mpr hS
  have hE : rationalEigenspan U ≤ (ℂ ∙ U x)ᗮ :=
    Submodule.topologicalClosure_minimal _ hspan (Submodule.isClosed_orthogonal _)
  rw [Submodule.mem_orthogonal']
  intro u hu
  have := hE hu
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at this
  exact this

theorem iterate_mem_rationalEigenspan_orth {x : H} (hx : x ∈ (rationalEigenspan U)ᗮ) (n : ℕ) :
    (⇑U)^[n] x ∈ (rationalEigenspan U)ᗮ := by
  induction n with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact map_mem_rationalEigenspan_orth U ih

/-- A vector orthogonal to all eigenvectors with root-of-unity eigenvalues has no spectral mass at
a rational point (mean ergodic theorem and dominated convergence). -/
theorem specMeas_singleton_eq_zero [CompleteSpace H] {w : H} (hw : w ∈ (rationalEigenspan U)ᗮ)
    {α : Circle1} (hα : α ∈ rationalPoints) : specMeas U w {α} = 0 := by
  set c : ℂ := fourier (1 : ℤ) (-α) with hcdef
  have hc : ‖c‖ = 1 := norm_fourier_apply _ _
  set f : H →L[ℂ] H := c • U.toContinuousLinearMap with hfdef
  have hf : ‖f‖ ≤ 1 := (ContinuousLinearMap.opNorm_smul_le c _).trans (by
    rw [hc, one_mul]; exact LinearIsometry.norm_toContinuousLinearMap_le U)
  have hfapp : ∀ y : H, f y = c • U y := fun y => rfl
  have hiter : ∀ n : ℕ, (⇑f)^[n] w = c ^ n • (⇑U)^[n] w := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', hfapp,
        LinearIsometry.map_smul, smul_smul, pow_succ, mul_comm]
  -- the mean ergodic theorem
  have hmet := ContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection f hf w
  obtain ⟨L, hL, hLmem⟩ : ∃ L : H, Tendsto (fun N => birkhoffAverage ℂ (⇑f) _root_.id N w) atTop
      (𝓝 L) ∧ L ∈ f.eqLocus (1 : H →L[ℂ] H) := ⟨_, hmet, Submodule.coe_mem _⟩
  have hfix : f L = L := by
    have h := LinearMap.mem_eqLocus.mp hLmem
    simpa using h
  have hLE : L ∈ rationalEigenspan U := by
    apply rationalEigenvectors_subset
    refine ⟨α, hα, ?_⟩
    have h1 : c • U L = L := (hfapp L).symm.trans hfix
    calc U L = (fourier (1 : ℤ) α * c) • U L := by rw [hcdef, fourier_one_mul_neg, one_smul]
      _ = fourier (1 : ℤ) α • L := by rw [mul_smul, h1]
  have hwL : ⟪w, L⟫_ℂ = 0 := Submodule.inner_left_of_mem_orthogonal hLE hw
  have hlim1 : Tendsto (fun N => ⟪w, birkhoffAverage ℂ (⇑f) _root_.id N w⟫_ℂ) atTop (𝓝 0) := by
    have := Filter.Tendsto.inner (𝕜 := ℂ) (tendsto_const_nhds (x := w)) hL
    rwa [hwL] at this
  -- the averages as integrals
  set σ := specMeas U w with hσdef
  set g : ℕ → Circle1 → ℂ := fun N t =>
    (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, (c * fourier (1 : ℤ) t) ^ n with hgdef
  have hzt : ∀ t, ‖c * fourier (1 : ℤ) t‖ = 1 := fun t => by
    rw [norm_mul, hc, norm_fourier_apply, one_mul]
  have hint : ∀ N, ⟪w, birkhoffAverage ℂ (⇑f) _root_.id N w⟫_ℂ = ∫ t, g N t ∂σ := by
    intro N
    have hg : g N = fun t => (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, c ^ n * fourier (n : ℤ) t := by
      funext t
      simp only [hgdef, mul_pow, fourier_natCast_eq_pow]
    have hsum := integral_finsetSum (μ := σ) (Finset.range N)
      (f := fun n t => c ^ n * fourier (n : ℤ) t)
      (fun n _ => (integrable_fourier_specMeas σ (n : ℤ)).const_mul (c ^ n))
    rw [hg, integral_const_mul, hsum]
    simp only [integral_const_mul]
    rw [birkhoffAverage, birkhoffSum, inner_smul_right, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [id, hiter, inner_smul_right, ← (specMeas_spec U w).2 n]
  -- dominated convergence
  set g₀ : Circle1 → ℂ := Set.indicator {α} (fun _ => (1 : ℂ)) with hg₀def
  have hlim2 : Tendsto (fun N => ∫ t, g N t ∂σ) atTop (𝓝 (∫ t, g₀ t ∂σ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun N => ?_)
      (integrable_const _) (fun N => Eventually.of_forall fun t => norm_avg_pow_le _ (hzt t) N)
      (Eventually.of_forall fun t => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      exact continuous_const.mul (continuous_finset_sum _ fun n _ =>
        (continuous_const.mul (fourier (1 : ℤ)).continuous).pow n)
    · have h := tendsto_avg_pow _ (hzt t)
      by_cases ht : t = α
      · rw [if_pos ((fourier_one_mul_eq_one_iff α t).mpr ht)] at h
        rw [hg₀def, Set.indicator_of_mem (by simp [ht])]
        exact h
      · rw [if_neg (fun h' => ht ((fourier_one_mul_eq_one_iff α t).mp h'))] at h
        rw [hg₀def, Set.indicator_of_notMem (by simpa using ht)]
        exact h
  have hval : ∫ t, g₀ t ∂σ = ((σ.real {α} : ℝ) : ℂ) := by
    rw [hg₀def, integral_indicator (measurableSet_singleton α), setIntegral_const,
      Complex.real_smul, mul_one]
  have h0 : ((σ.real {α} : ℝ) : ℂ) = 0 := by
    have hlim3 : Tendsto (fun N => ∫ t, g N t ∂σ) atTop (𝓝 0) := by
      refine hlim1.congr fun N => hint N
    rw [← hval]
    exact tendsto_nhds_unique hlim2 hlim3
  have h0' : σ.real {α} = 0 := by exact_mod_cast h0
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h0'

end

/-- Proof of `RationalSpectralSubspace` (sources in
`MorphicInputs/SpectralStandard.lean`). -/
theorem rationalSpectralSubspace_holds : RationalSpectralSubspace := by
  intro H _ _ _ U v σac σr hσ hac hr
  set E := rationalEigenspan U with hEdef
  set w := v - rationalProjection U v with hwdef
  have hw : w ∈ Eᗮ := Submodule.sub_starProjection_mem_orthogonal v
  have hRv : rationalProjection U v ∈ E := by
    rw [rationalProjection, Submodule.starProjection_apply]
    exact (E.orthogonalProjectionOnto v).2
  -- additivity of spectral measures along `E ⊕ E^⊥`
  have hsplit : specMeas U v = specMeas U (rationalProjection U v) + specMeas U w := by
    have h := specMeas_add_of_orth U (x := rationalProjection U v) (y := w)
      (fun n => Submodule.inner_right_of_mem_orthogonal hRv
        (iterate_mem_rationalEigenspan_orth U hw n))
      (fun n => Submodule.inner_left_of_mem_orthogonal (iterate_mem_rationalEigenspan U hRv n) hw)
    have e : rationalProjection U v + w = v := by rw [hwdef]; abel
    rwa [e] at h
  have hv : specMeas U v = σac + σr := (eq_specMeas U hσ).symm
  have hle : specMeas U w ≤ σac + σr := by
    rw [← hv, hsplit]; exact Measure.le_add_left le_rfl
  -- no mass at rational points
  have hN : specMeas U w rationalPoints = 0 := by
    have e : rationalPoints = ⋃ q : ℚ, ({((q : ℝ) : Circle1)} : Set Circle1) := by
      ext x; simp [rationalPoints, eq_comm]
    rw [e]
    exact measure_iUnion_null fun q => specMeas_singleton_eq_zero U hw ⟨q, rfl⟩
  refine ⟨specMeas U w, specMeas_spec U w, fun A hA => ?_⟩
  have h1 : specMeas U w (A ∩ rationalPoints) = 0 := measure_mono_null Set.inter_subset_right hN
  have h2 : specMeas U w (A \ rationalPoints) = 0 := by
    refine le_antisymm ((Measure.le_iff'.1 hle _).trans ?_) zero_le
    rw [Measure.add_apply]
    have e1 : σac (A \ rationalPoints) = 0 := measure_mono_null Set.diff_subset (hac hA)
    have e2 : σr (A \ rationalPoints) = 0 := measure_mono_null (fun x hx => hx.2) hr
    rw [e1, e2, add_zero]
  refine le_antisymm ((measure_le_inter_add_diff _ A rationalPoints).trans ?_) zero_le
  rw [h1, h2, add_zero]

end

end GelfondSarnak.MorphicInputs
