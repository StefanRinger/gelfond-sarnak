import GelfondSarnak.Morphic.SpectralCalculus
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Proof of the Herglotz–Bochner statement for isometries

This file proves the standard statement `HerglotzIsometry` (module `SpectralFacts`): every
vector `v` of a complex inner product space has a spectral measure for every linear isometry
`U`, a finite measure `σ` on `𝕋` with `∫ e(nt) dσ(t) = ⟪v, Uⁿ v⟫` for `n ≥ 0`.

Proof (Herglotz's theorem, Katznelson, *An Introduction to Harmonic Analysis*, Ch. I, §7):
the Fejér densities
`f_N(t) = (N+1)⁻¹ ‖∑_{k ≤ N} e(-kt) Uᵏ v‖²` are nonnegative, have total mass `‖v‖²` and
Fourier coefficients `∫ e(nt) f_N(t) dt = (1 - n/(N+1)) ⟪v, Uⁿ v⟫` for `n ≤ N + 1`
(`integral_fourier_mul_fejerDensity`). The normalized measures `f_N dt / ‖v‖²` are probability
measures; the space of probability measures on the compact circle is compact and metrizable
(Mathlib, `Prokhorov`, `LevyProkhorovMetric`), so a subsequence converges weakly, and the limit
times `‖v‖²` is the spectral measure.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace GelfondSarnak.MorphicInputs

noncomputable section

open MeasureTheory Filter Topology Finset GelfondSarnak.Morphic
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `∫ e(mt) dt = [m = 0]` on `𝕋`. -/
theorem integral_fourier_circle (m : ℤ) :
    ∫ t, fourier m t ∂(volume : Measure Circle1) = if m = 0 then 1 else 0 := by
  split_ifs with hm
  · subst hm
    simp only [fourier_zero, integral_const]
    simp [Measure.real, AddCircle.measure_univ]
  · exact integral_eq_zero_of_add_right_eq_neg (fourier_add_half_inv_index hm one_pos)

/-- The vector `∑_{k ≤ N} e(-kt) Uᵏ v`. -/
def fejerVec (U : H →ₗᵢ[ℂ] H) (v : H) (N : ℕ) (t : Circle1) : H :=
  ∑ k ∈ range (N + 1), fourier (-(k : ℤ)) t • (⇑U)^[k] v

/-- The Fejér density `(N+1)⁻¹ ‖∑_{k ≤ N} e(-kt) Uᵏ v‖²`. -/
def fejerDensity (U : H →ₗᵢ[ℂ] H) (v : H) (N : ℕ) (t : Circle1) : ℝ :=
  ‖fejerVec U v N t‖ ^ 2 / (N + 1)

theorem fejerDensity_nonneg (U : H →ₗᵢ[ℂ] H) (v : H) (N : ℕ) (t : Circle1) :
    0 ≤ fejerDensity U v N t := by
  unfold fejerDensity; positivity

theorem continuous_fejerVec (U : H →ₗᵢ[ℂ] H) (v : H) (N : ℕ) :
    Continuous (fejerVec U v N) := by
  unfold fejerVec
  exact continuous_finset_sum _ fun k _ => (fourier _).continuous.smul continuous_const

theorem continuous_fejerDensity (U : H →ₗᵢ[ℂ] H) (v : H) (N : ℕ) :
    Continuous (fejerDensity U v N) := by
  unfold fejerDensity
  exact ((continuous_fejerVec U v N).norm.pow 2).div_const _

/-- Expansion of the Fejér density: `‖∑ e(-kt) x_k‖² = ∑_{j,k} e((j-k)t) ⟪x_j, x_k⟫`. -/
theorem fejerDensity_expand (U : H →ₗᵢ[ℂ] H) (v : H) (N : ℕ) (t : Circle1) :
    ((fejerDensity U v N t : ℝ) : ℂ) = ((N : ℂ) + 1)⁻¹ * ∑ j ∈ range (N + 1),
      ∑ k ∈ range (N + 1), fourier ((j : ℤ) - k) t * ⟪(⇑U)^[j] v, (⇑U)^[k] v⟫_ℂ := by
  have h1 : ((‖fejerVec U v N t‖ : ℂ)) ^ 2 = ⟪fejerVec U v N t, fejerVec U v N t⟫_ℂ :=
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (fejerVec U v N t)).symm
  unfold fejerDensity
  push_cast
  rw [h1, div_eq_inv_mul]
  congr 1
  unfold fejerVec
  rw [sum_inner]
  refine sum_congr rfl fun j _ => ?_
  rw [inner_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [inner_smul_left, inner_smul_right, ← fourier_neg, neg_neg, ← mul_assoc, ← fourier_add,
    ← sub_eq_add_neg]

/-- Fourier coefficients of the Fejér density. -/
theorem integral_fourier_mul_fejerDensity (U : H →ₗᵢ[ℂ] H) (v : H) (N n : ℕ) (hn : n ≤ N + 1) :
    ∫ t, fourier (n : ℤ) t * ((fejerDensity U v N t : ℝ) : ℂ) ∂(volume : Measure Circle1) =
      ((N : ℂ) + 1 - n) / ((N : ℂ) + 1) * ⟪v, (⇑U)^[n] v⟫_ℂ := by
  have hint : ∀ (m : ℤ) (c : ℂ), Integrable (fun t : Circle1 => fourier m t * c) volume :=
    fun m c => integrable_fourier_poly _ _ ((fourier m).continuous.mul continuous_const)
  simp_rw [fejerDensity_expand, mul_sum, ← mul_assoc]
  have step : ∀ t : Circle1, ∀ j k : ℕ, fourier (n : ℤ) t * ((N : ℂ) + 1)⁻¹ *
      fourier ((j : ℤ) - k) t * ⟪(⇑U)^[j] v, (⇑U)^[k] v⟫_ℂ =
      fourier ((n : ℤ) + ((j : ℤ) - k)) t * (((N : ℂ) + 1)⁻¹ * ⟪(⇑U)^[j] v, (⇑U)^[k] v⟫_ℂ) := by
    intro t j k
    rw [fourier_add]; ring
  simp_rw [step]
  rw [integral_finset_sum _ fun j _ => integrable_finset_sum _ fun k _ => hint _ _]
  simp_rw [integral_finset_sum _ fun k _ => hint _ _, integral_mul_const,
    integral_fourier_circle]
  -- only `k = j + n` survives
  have hcond : ∀ j k : ℕ, ((n : ℤ) + ((j : ℤ) - k) = 0) ↔ k = j + n := by
    intro j k; omega
  simp_rw [hcond, ite_mul, one_mul, zero_mul]
  rw [sum_congr rfl fun j _ => sum_ite_eq' (range (N + 1)) (j + n)
    (fun k => ((N : ℂ) + 1)⁻¹ * ⟪(⇑U)^[j] v, (⇑U)^[k] v⟫_ℂ)]
  have hin : ∀ j : ℕ, ⟪(⇑U)^[j] v, (⇑U)^[j + n] v⟫_ℂ = ⟪v, (⇑U)^[n] v⟫_ℂ := by
    intro j
    rw [Function.iterate_add_apply, inner_iterate_iterate_same]
  simp_rw [hin, mem_range]
  rw [← sum_filter, sum_const]
  have hcard : (filter (fun j => j + n < N + 1) (range (N + 1))).card = N + 1 - n := by
    rw [show filter (fun j => j + n < N + 1) (range (N + 1)) = range (N + 1 - n) by
      ext j; simp only [mem_filter, mem_range]; omega, card_range]
  rw [hcard, nsmul_eq_mul, Nat.cast_sub hn]
  push_cast
  field_simp

/-- The normalized Fejér measure `f_N dt / ‖v‖²`. -/
def fejerMeasure (U : H →ₗᵢ[ℂ] H) (v : H) (N : ℕ) : Measure Circle1 :=
  volume.withDensity fun t => ENNReal.ofReal (fejerDensity U v N t / ‖v‖ ^ 2)

theorem integral_fejerMeasure (U : H →ₗᵢ[ℂ] H) (v : H) (N : ℕ) (g : Circle1 → ℂ) :
    ∫ t, g t ∂fejerMeasure U v N =
      ∫ t, ((fejerDensity U v N t / ‖v‖ ^ 2 : ℝ) : ℂ) * g t ∂(volume : Measure Circle1) := by
  have hm : Measurable fun t => (fejerDensity U v N t / ‖v‖ ^ 2).toNNReal :=
    (((continuous_fejerDensity U v N).div_const _).measurable).real_toNNReal
  unfold fejerMeasure
  rw [show (fun t => ENNReal.ofReal (fejerDensity U v N t / ‖v‖ ^ 2)) =
    fun t => ((fejerDensity U v N t / ‖v‖ ^ 2).toNNReal : ℝ≥0∞) from rfl,
    integral_withDensity_eq_integral_smul hm]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only
  rw [NNReal.smul_def, Real.coe_toNNReal _ (div_nonneg (fejerDensity_nonneg U v N t)
    (sq_nonneg _)), Complex.real_smul]

theorem integral_fourier_fejerMeasure (U : H →ₗᵢ[ℂ] H) (v : H) (N n : ℕ) (hn : n ≤ N + 1) :
    ∫ t, fourier (n : ℤ) t ∂fejerMeasure U v N =
      ((‖v‖ ^ 2 : ℝ) : ℂ)⁻¹ * (((N : ℂ) + 1 - n) / ((N : ℂ) + 1) * ⟪v, (⇑U)^[n] v⟫_ℂ) := by
  rw [integral_fejerMeasure, ← integral_fourier_mul_fejerDensity U v N n hn, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only
  push_cast
  ring

theorem integral_fejerDensity (U : H →ₗᵢ[ℂ] H) (v : H) (N : ℕ) :
    ∫ t, fejerDensity U v N t ∂(volume : Measure Circle1) = ‖v‖ ^ 2 := by
  have h := integral_fourier_mul_fejerDensity U v N 0 (Nat.zero_le _)
  simp only [Nat.cast_zero, fourier_zero, one_mul, sub_zero, Function.iterate_zero, id] at h
  have hvv : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
  rw [integral_complex_ofReal, div_self (by exact_mod_cast Nat.succ_ne_zero N), one_mul,
    hvv] at h
  exact Complex.ofReal_injective h

theorem isProbabilityMeasure_fejerMeasure (U : H →ₗᵢ[ℂ] H) {v : H} (hv : v ≠ 0) (N : ℕ) :
    IsProbabilityMeasure (fejerMeasure U v N) := by
  have hv2 : (0 : ℝ) < ‖v‖ ^ 2 := by positivity
  constructor
  unfold fejerMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_div, integral_fejerDensity, div_self hv2.ne', ENNReal.ofReal_one]
  · exact (BoundedContinuousFunction.mkOfCompact
      ⟨_, (continuous_fejerDensity U v N).div_const (‖v‖ ^ 2)⟩).integrable _
  · exact Eventually.of_forall fun t => div_nonneg (fejerDensity_nonneg U v N t) hv2.le

theorem tendsto_fejer_factor (n : ℕ) :
    Tendsto (fun N : ℕ => ((N : ℂ) + 1 - n) / ((N : ℂ) + 1)) atTop (𝓝 1) := by
  have hr : Tendsto (fun N : ℕ => (1 : ℝ) - n * (1 / ((N : ℝ) + 1))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (n : ℝ))
  have hc := (Complex.continuous_ofReal.tendsto 1).comp hr
  rw [Complex.ofReal_one] at hc
  refine hc.congr fun N => ?_
  have hN : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  simp only [Function.comp]
  push_cast
  field_simp

/-- Proof of `HerglotzIsometry` (Herglotz–Bochner for isometries). -/
theorem herglotzIsometry_holds : HerglotzIsometry := by
  intro H _ _ U v
  by_cases hv : v = 0
  · refine ⟨0, ⟨inferInstance, fun n => ?_⟩⟩
    subst hv
    simp
  have hv2 : (0 : ℝ) < ‖v‖ ^ 2 := by positivity
  let P : ℕ → ProbabilityMeasure Circle1 := fun N =>
    ⟨fejerMeasure U v N, isProbabilityMeasure_fejerMeasure U hv N⟩
  obtain ⟨Q, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (x := P) fun _ => Set.mem_univ _
  refine ⟨(‖v‖₊ ^ 2 : ℝ≥0) • (Q : Measure Circle1), ⟨inferInstance, fun n => ?_⟩⟩
  have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 hlim
    (BoundedContinuousFunction.mkOfCompact (fourier (n : ℤ)))
  simp only [BoundedContinuousFunction.mkOfCompact_apply] at h1
  have h2 : Tendsto (fun k => ∫ t, fourier (n : ℤ) t ∂((P ∘ φ) k : Measure Circle1)) atTop
      (𝓝 (((‖v‖ ^ 2 : ℝ) : ℂ)⁻¹ * (1 * ⟪v, (⇑U)^[n] v⟫_ℂ))) := by
    have hlimf := ((tendsto_fejer_factor n).comp hφ.tendsto_atTop).mul_const ⟪v, (⇑U)^[n] v⟫_ℂ
      |>.const_mul (((‖v‖ ^ 2 : ℝ) : ℂ)⁻¹)
    refine hlimf.congr' ?_
    filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop n] with k hk
    simp only [Function.comp, P, ProbabilityMeasure.coe_mk]
    rw [integral_fourier_fejerMeasure U v (φ k) n (by omega)]
  have h3 := tendsto_nhds_unique h1 h2
  have e : ((‖v‖₊ ^ 2 : ℝ≥0) : ℝ) = ‖v‖ ^ 2 := by push_cast; rfl
  have hne : ((‖v‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hv2.ne'
  rw [integral_smul_nnreal_measure, h3, NNReal.smul_def, Complex.real_smul, e, one_mul,
    ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

end

end GelfondSarnak.MorphicInputs
