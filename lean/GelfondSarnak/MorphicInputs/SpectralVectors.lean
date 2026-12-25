import GelfondSarnak.MorphicInputs.SpectralStandard
import GelfondSarnak.MorphicInputs.HerglotzProof
import GelfondSarnak.MorphicInputs.SpectralDominationProof
import GelfondSarnak.Morphic.SpectralCalculus
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Spectral measures of vectors

Tools for the proofs of the standard statements `LebesgueSpectralDecomposition` and
`RationalSpectralSubspace` (`MorphicInputs/SpectralStandard.lean`).

* For a linear isometry `U`, `specMeas U v` is the spectral measure of `v` (Herglotz–Bochner,
  `herglotzIsometry_holds`); it is unique (`eq_specMeas`), has mass `‖v‖²`, satisfies
  `σ_{x+y} ≤ 2σ_x + 2σ_y` (spectral domination, `specMeas_add_le`) and is additive on vectors
  whose orbits are orthogonal (`specMeas_add_of_orth`). The vectors with absolutely continuous
  spectral measure form a closed subspace (`acSubmodule`, `isClosed_acSubmodule`).
* For a unitary `V` (a linear isometry equivalence), two-sided trigonometric polynomials act on
  vectors (`polyVec`), `σ_{P(V)x} = |P|² σ_x` (`specMeas_polyVec`), trigonometric polynomials are
  dense in `L²(μ)` for indicators (`exists_polyC_approx`); hence every vector splits into an
  absolutely continuous and a singular part (`exists_ac_singular_decomp`), and absolutely
  continuous vectors are orthogonal to singular ones (`inner_eq_zero_of_ac_singular`).
-/

set_option autoImplicit false

namespace GelfondSarnak.MorphicInputs

noncomputable section

open MeasureTheory Filter Topology Finset GelfondSarnak.Morphic
open scoped InnerProductSpace ComplexConjugate ENNReal

section Isometry

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (U : H →ₗᵢ[ℂ] H)

/-- The spectral measure of `v` for the linear isometry `U`. -/
def specMeas (v : H) : Measure Circle1 := Classical.choose (herglotzIsometry_holds H U v)

theorem specMeas_spec (v : H) : IsSpectralMeasure U v (specMeas U v) :=
  Classical.choose_spec (herglotzIsometry_holds H U v)

instance (v : H) : IsFiniteMeasure (specMeas U v) := (specMeas_spec U v).1

/-- Spectral measures are unique. -/
theorem eq_specMeas {v : H} {σ : Measure Circle1} (hσ : IsSpectralMeasure U v σ) :
    σ = specMeas U v := by
  have := hσ.1
  exact measure_eq_of_fourier_eq fun n => (hσ.2 n).trans ((specMeas_spec U v).2 n).symm

theorem integrable_fourier_specMeas (σ : Measure Circle1) [IsFiniteMeasure σ] (n : ℤ) :
    Integrable (fun t => fourier n t) σ :=
  integrable_fourier_poly σ _ (fourier n).continuous

theorem specMeas_real_univ (v : H) : (specMeas U v).real Set.univ = ‖v‖ ^ 2 := by
  have h := (specMeas_spec U v).2 0
  simp only [Nat.cast_zero, fourier_zero, integral_const, Complex.real_smul, mul_one,
    Function.iterate_zero, id_eq] at h
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  exact h

theorem specMeas_univ (v : H) : specMeas U v Set.univ = ENNReal.ofReal (‖v‖ ^ 2) := by
  rw [← specMeas_real_univ, ofReal_measureReal]

theorem specMeas_le_norm_sq (v : H) (s : Set Circle1) :
    specMeas U v s ≤ ENNReal.ofReal (‖v‖ ^ 2) :=
  (measure_mono (Set.subset_univ s)).trans (specMeas_univ U v).le

theorem specMeas_zero : specMeas U 0 = 0 := by
  rw [← Measure.measure_univ_eq_zero, specMeas_univ, norm_zero]
  norm_num

/-- Spectral domination: `σ_{x+y} ≤ 2σ_x + 2σ_y`. -/
theorem specMeas_add_le (x y : H) :
    specMeas U (x + y) ≤ (2 : ℝ≥0∞) • specMeas U x + (2 : ℝ≥0∞) • specMeas U y := by
  have hcont : ∀ (K : ℕ) (c : ℕ → ℂ),
      Continuous fun t : Circle1 => ‖∑ k ∈ range K, c k * fourier (k : ℤ) t‖ ^ 2 := fun K c =>
    ((continuous_finsetSum _ fun k _ => continuous_const.mul (fourier _).continuous).norm).pow 2
  have hint : ∀ (σ : Measure Circle1) [IsFiniteMeasure σ] (K : ℕ) (c : ℕ → ℂ),
      Integrable (fun t : Circle1 => ‖∑ k ∈ range K, c k * fourier (k : ℤ) t‖ ^ 2) σ :=
    fun σ _ K c => (BoundedContinuousFunction.mkOfCompact ⟨_, hcont K c⟩).integrable σ
  have h := spectralDomination_holds (specMeas U (x + y)) (specMeas U x + specMeas U y) 2
    (by norm_num) (fun K c => by
      rw [← norm_sq_poly_eq_integral (specMeas_spec U (x + y)),
        integral_add_measure (hint _ K c) (hint _ K c),
        ← norm_sq_poly_eq_integral (specMeas_spec U x),
        ← norm_sq_poly_eq_integral (specMeas_spec U y)]
      have e : ∑ k ∈ range K, c k • (⇑U)^[k] (x + y) =
          ∑ k ∈ range K, c k • (⇑U)^[k] x + ∑ k ∈ range K, c k • (⇑U)^[k] y := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun k _ => ?_
        rw [iterate_map_add, smul_add]
      rw [e]
      have h1 := norm_add_le (∑ k ∈ range K, c k • (⇑U)^[k] x)
        (∑ k ∈ range K, c k • (⇑U)^[k] y)
      nlinarith [norm_nonneg (∑ k ∈ range K, c k • (⇑U)^[k] x + ∑ k ∈ range K, c k • (⇑U)^[k] y),
        norm_nonneg (∑ k ∈ range K, c k • (⇑U)^[k] x),
        norm_nonneg (∑ k ∈ range K, c k • (⇑U)^[k] y),
        sq_nonneg (‖∑ k ∈ range K, c k • (⇑U)^[k] x‖ - ‖∑ k ∈ range K, c k • (⇑U)^[k] y‖)])
  rw [smul_add] at h
  simpa [ENNReal.ofReal_ofNat] using h

theorem specMeas_smul (c : ℂ) (x : H) :
    specMeas U (c • x) = ENNReal.ofReal (‖c‖ ^ 2) • specMeas U x := by
  symm
  apply eq_specMeas
  refine ⟨Measure.smul_finite _ ENNReal.ofReal_ne_top, fun n => ?_⟩
  rw [integral_smul_measure, (specMeas_spec U x).2 n, ENNReal.toReal_ofReal (by positivity),
    ← LinearIsometry.coe_pow, map_smul, inner_smul_left, inner_smul_right, LinearIsometry.coe_pow,
    ← mul_assoc, Complex.conj_mul', Complex.real_smul]
  push_cast
  ring

/-- Spectral measures are additive on vectors with mutually orthogonal orbits. -/
theorem specMeas_add_of_orth {x y : H} (h1 : ∀ n : ℕ, ⟪x, (⇑U)^[n] y⟫_ℂ = 0)
    (h2 : ∀ n : ℕ, ⟪y, (⇑U)^[n] x⟫_ℂ = 0) :
    specMeas U (x + y) = specMeas U x + specMeas U y := by
  symm
  apply eq_specMeas
  refine ⟨inferInstance, fun n => ?_⟩
  rw [integral_add_measure (integrable_fourier_specMeas _ _) (integrable_fourier_specMeas _ _),
    (specMeas_spec U x).2 n, (specMeas_spec U y).2 n, iterate_map_add, inner_add_left,
    inner_add_right, inner_add_right, h1 n, h2 n]
  ring

theorem hasACSpectrum_iff (v : H) : HasACSpectrum U v ↔ specMeas U v ≪ volume := by
  constructor
  · rintro ⟨σ, hσ, hac⟩
    rwa [← eq_specMeas U hσ]
  · intro h
    exact ⟨_, specMeas_spec U v, h⟩

theorem hasSingularSpectrum_iff (v : H) :
    HasSingularSpectrum U v ↔ specMeas U v ⟂ₘ volume := by
  constructor
  · rintro ⟨σ, hσ, hs⟩
    rwa [← eq_specMeas U hσ]
  · intro h
    exact ⟨_, specMeas_spec U v, h⟩

/-- The vectors with absolutely continuous spectral measure. -/
def acSubmodule : Submodule ℂ H where
  carrier := {v | specMeas U v ≪ (volume : Measure Circle1)}
  zero_mem' := by
    show specMeas U 0 ≪ volume
    rw [specMeas_zero]
    exact Measure.AbsolutelyContinuous.zero _
  add_mem' := fun {x y} hx hy => by
    show specMeas U (x + y) ≪ volume
    have hx' : specMeas U x ≪ volume := hx
    have hy' : specMeas U y ≪ volume := hy
    exact (Measure.absolutelyContinuous_of_le (specMeas_add_le U x y)).trans
      ((hx'.smul_left (2 : ℝ≥0∞)).add_left (hy'.smul_left (2 : ℝ≥0∞)))
  smul_mem' := fun c x hx => by
    show specMeas U (c • x) ≪ volume
    have hx' : specMeas U x ≪ volume := hx
    rw [specMeas_smul]
    exact hx'.smul_left _

theorem mem_acSubmodule (v : H) : v ∈ acSubmodule U ↔ specMeas U v ≪ volume := Iff.rfl

theorem isClosed_acSubmodule : IsClosed (acSubmodule U : Set H) := by
  refine isClosed_of_closure_subset fun x hx => ?_
  show specMeas U x ≪ volume
  intro E hE
  have hy : ∀ j : ℕ, ∃ y ∈ (acSubmodule U : Set H), dist x y < 1 / ((j : ℝ) + 1) := fun j =>
    Metric.mem_closure_iff.1 hx _ (by positivity)
  choose y hyS hyd using hy
  have hbound : ∀ j : ℕ, specMeas U x E ≤ 2 * ENNReal.ofReal ((1 / ((j : ℝ) + 1)) ^ 2) := by
    intro j
    have hyE : specMeas U (y j) E = 0 := (hyS j : specMeas U (y j) ≪ volume) hE
    have hle := specMeas_add_le U (y j) (x - y j)
    rw [add_sub_cancel] at hle
    calc specMeas U x E ≤ ((2 : ℝ≥0∞) • specMeas U (y j) + (2 : ℝ≥0∞) • specMeas U (x - y j)) E :=
          hle E
      _ = 2 * specMeas U (x - y j) E := by
          rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, hyE]
          simp
      _ ≤ 2 * ENNReal.ofReal ((1 / ((j : ℝ) + 1)) ^ 2) := by
          gcongr
          refine (specMeas_le_norm_sq U _ E).trans (ENNReal.ofReal_le_ofReal ?_)
          rw [← dist_eq_norm]
          exact pow_le_pow_left₀ dist_nonneg (hyd j).le 2
  have hlim : Tendsto (fun j : ℕ => 2 * ENNReal.ofReal ((1 / ((j : ℝ) + 1)) ^ 2)) atTop
      (𝓝 0) := by
    have h0 : Tendsto (fun j : ℕ => (1 / ((j : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
      have h0' : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using h0'.pow 2
    have h1 := ENNReal.tendsto_ofReal h0
    rw [ENNReal.ofReal_zero] at h1
    simpa using ENNReal.Tendsto.const_mul h1 (Or.inr ENNReal.ofNat_ne_top)
  exact le_antisymm (ge_of_tendsto' hlim hbound) bot_le

end Isometry

section Unitary

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (V : K ≃ₗᵢ[ℂ] K)

theorem zpow_natCast_apply (n : ℕ) (x : K) :
    (V ^ (n : ℤ)) x = (⇑V.toLinearIsometry)^[n] x := by
  rw [zpow_natCast]
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, LinearIsometryEquiv.coe_mul, Function.comp_apply, ih,
      Function.iterate_succ_apply]
    rfl

theorem zpow_mul_apply (k m : ℤ) (x : K) : (V ^ k) ((V ^ m) x) = (V ^ (k + m)) x := by
  rw [zpow_add, LinearIsometryEquiv.coe_mul, Function.comp_apply]

/-- `⟪V^k x, V^m x⟫ = ∫ e((m−k)t) dσ_x` for all integers `k, m`. -/
theorem inner_zpow_zpow (x : K) (k m : ℤ) :
    ⟪(V ^ k) x, (V ^ m) x⟫_ℂ =
      ∫ t, fourier (m - k) t ∂(specMeas V.toLinearIsometry x) := by
  have hσ := specMeas_spec V.toLinearIsometry x
  have e : (V ^ m) x = (V ^ k) ((V ^ (m - k)) x) := by
    rw [zpow_mul_apply, add_sub_cancel]
  rw [e, LinearIsometryEquiv.inner_map_map]
  generalize m - k = j
  rcases Int.eq_nat_or_neg j with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast_apply]
    exact (hσ.2 n).symm
  · have h1 : ⟪x, (V ^ (-(n : ℤ))) x⟫_ℂ = ⟪(V ^ (n : ℤ)) x, x⟫_ℂ := by
      rw [← LinearIsometryEquiv.inner_map_map (V ^ (n : ℤ)) x ((V ^ (-(n : ℤ))) x),
        zpow_mul_apply, add_neg_cancel, zpow_zero, LinearIsometryEquiv.coe_one, id]
    rw [h1, ← inner_conj_symm, zpow_natCast_apply, ← hσ.2 n]
    simp_rw [fourier_neg]
    rw [integral_conj]

/-- A two-sided trigonometric polynomial `∑ c_k e(kt)` applied to `x`: `∑ c_k V^k x`. -/
def polyVec (x : K) : (ℤ →₀ ℂ) →ₗ[ℂ] K := Finsupp.linearCombination ℂ fun k => (V ^ k) x

/-- The trigonometric polynomial `∑ c_k e(kt)` as a continuous function. -/
def polyC : (ℤ →₀ ℂ) →ₗ[ℂ] C(Circle1, ℂ) :=
  Finsupp.linearCombination ℂ fun k : ℤ => (fourier k : C(Circle1, ℂ))

theorem polyVec_eq (x : K) (c : ℤ →₀ ℂ) :
    polyVec V x c = ∑ k ∈ c.support, c k • (V ^ k) x := by
  simp [polyVec, Finsupp.linearCombination_apply, Finsupp.sum]

theorem polyC_apply (c : ℤ →₀ ℂ) (t : Circle1) :
    polyC c t = ∑ k ∈ c.support, c k * fourier k t := by
  simp [polyC, Finsupp.linearCombination_apply, Finsupp.sum]

theorem polyVec_single_zero (x : K) : polyVec V x (Finsupp.single 0 1) = x := by
  simp [polyVec]

theorem polyC_single_zero (t : Circle1) : polyC (Finsupp.single 0 1) t = 1 := by
  simp [polyC]

theorem continuous_normSq_polyC (c : ℤ →₀ ℂ) : Continuous fun t => ‖polyC c t‖ ^ 2 :=
  ((polyC c).continuous.norm).pow 2

/-- `⟪P(V)x, V^n P(V)x⟫ = ∫ e(nt)|P(t)|² dσ_x`. -/
theorem inner_polyVec_zpow (x : K) (c : ℤ →₀ ℂ) (n : ℤ) :
    ⟪polyVec V x c, (V ^ n) (polyVec V x c)⟫_ℂ =
      ∫ t, fourier n t * ((‖polyC c t‖ ^ 2 : ℝ) : ℂ) ∂(specMeas V.toLinearIsometry x) := by
  set σ := specMeas V.toLinearIsometry x
  have hVn : (V ^ n) (polyVec V x c) = ∑ l ∈ c.support, c l • (V ^ (n + l)) x := by
    rw [polyVec_eq, map_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [map_smul, zpow_mul_apply]
  rw [hVn, polyVec_eq, sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, inner_zpow_zpow]
  have hpt : ∀ t, fourier n t * ((‖polyC c t‖ ^ 2 : ℝ) : ℂ) =
      ∑ k ∈ c.support, ∑ l ∈ c.support, conj (c k) * (c l * fourier (n + l - k) t) := by
    intro t
    rw [Complex.ofReal_pow, ← Complex.conj_mul', polyC_apply, map_sum, sum_mul, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [map_mul, sub_eq_add_neg, fourier_add, fourier_add, fourier_neg]
    ring
  have hint : ∀ j : ℤ, Integrable (fun t => fourier j t) σ := integrable_fourier_specMeas σ
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_finsetSum _ fun k _ =>
    integrable_finsetSum _ fun l _ => ((hint _).const_mul _).const_mul _]
  refine sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => ((hint _).const_mul _).const_mul _]
  refine sum_congr rfl fun l _ => ?_
  rw [integral_const_mul, integral_const_mul]

theorem norm_sq_polyVec (x : K) (c : ℤ →₀ ℂ) :
    ‖polyVec V x c‖ ^ 2 = ∫ t, ‖polyC c t‖ ^ 2 ∂(specMeas V.toLinearIsometry x) := by
  have h := inner_polyVec_zpow V x c 0
  simp only [zpow_zero, LinearIsometryEquiv.coe_one, id, fourier_zero, one_mul] at h
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), integral_complex_ofReal] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  exact h

/-- `σ_{P(V)x} = |P|² σ_x`. -/
theorem specMeas_polyVec (x : K) (c : ℤ →₀ ℂ) :
    specMeas V.toLinearIsometry (polyVec V x c) =
      (specMeas V.toLinearIsometry x).withDensity fun t => ENNReal.ofReal (‖polyC c t‖ ^ 2) := by
  set σ := specMeas V.toLinearIsometry x
  have hint : Integrable (fun t => ‖polyC c t‖ ^ 2) σ :=
    (BoundedContinuousFunction.mkOfCompact ⟨_, continuous_normSq_polyC c⟩).integrable σ
  symm
  apply eq_specMeas
  refine ⟨isFiniteMeasure_withDensity_ofReal hint.hasFiniteIntegral, fun n => ?_⟩
  have hmeas : Measurable fun t => ENNReal.ofReal (‖polyC c t‖ ^ 2) :=
    ENNReal.measurable_ofReal.comp (continuous_normSq_polyC c).measurable
  rw [integral_withDensity_eq_integral_toReal_smul hmeas
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← zpow_natCast_apply, inner_polyVec_zpow]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only
  rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul, mul_comm]

theorem specMeas_polyVec_apply (x : K) (c : ℤ →₀ ℂ) {B : Set Circle1} (hB : MeasurableSet B) :
    specMeas V.toLinearIsometry (polyVec V x c) B =
      ∫⁻ t in B, ENNReal.ofReal (‖polyC c t‖ ^ 2) ∂(specMeas V.toLinearIsometry x) := by
  rw [specMeas_polyVec, withDensity_apply _ hB]

end Unitary

section Density

/-- `‖u − w‖² ≤ 2‖u − e‖² + 2‖w − e‖²`. -/
theorem normSq_sub_le_two {E : Type*} [SeminormedAddCommGroup E] (u w e : E) :
    ‖u - w‖ ^ 2 ≤ 2 * ‖u - e‖ ^ 2 + 2 * ‖w - e‖ ^ 2 := by
  have h := norm_sub_le_norm_sub_add_norm_sub u e w
  rw [norm_sub_rev e w] at h
  nlinarith [norm_nonneg (u - w), norm_nonneg (u - e), norm_nonneg (w - e),
    sq_nonneg (‖u - e‖ - ‖w - e‖)]

theorem integrable_normSq_polyC_sub (μ : Measure Circle1) [IsFiniteMeasure μ] (c : ℤ →₀ ℂ)
    {E : Set Circle1} (hE : MeasurableSet E) :
    Integrable (fun t => ‖polyC c t - E.indicator (fun _ => (1 : ℂ)) t‖ ^ 2) μ := by
  refine Integrable.of_bound (((polyC c).continuous.measurable.sub
    (measurable_const.indicator hE)).norm.pow_const 2).aestronglyMeasurable
    ((‖polyC c‖ + 1) ^ 2) (Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : ‖polyC c t‖ ≤ ‖polyC c‖ := ContinuousMap.norm_coe_le_norm _ t
  have h2 : ‖E.indicator (fun _ => (1 : ℂ)) t‖ ≤ 1 :=
    le_trans (norm_indicator_le_norm_self _ _) (by simp)
  have h3 := norm_sub_le (polyC c t) (E.indicator (fun _ => (1 : ℂ)) t)
  exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2

/-- Trigonometric polynomials approximate indicators of Borel sets in `L²(μ)`. -/
theorem exists_polyC_approx (μ : Measure Circle1) [IsFiniteMeasure μ] {E : Set Circle1}
    (hE : MeasurableSet E) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℤ →₀ ℂ, ∫ t, ‖polyC c t - E.indicator (fun _ => (1 : ℂ)) t‖ ^ 2 ∂μ < ε := by
  set f : Circle1 → ℂ := E.indicator fun _ => (1 : ℂ) with hf_def
  have hf1 : ∀ t, ‖f t‖ ≤ 1 := fun t => le_trans (norm_indicator_le_norm_self _ _) (by simp)
  have hmem : MemLp f (ENNReal.ofReal 2) μ :=
    memLp_indicator_const _ hE (1 : ℂ) (Or.inr (measure_ne_top μ E))
  obtain ⟨g, hg, -⟩ := hmem.exists_boundedContinuous_integral_rpow_sub_le
    (by norm_num : (0 : ℝ) < 2) (by positivity : (0 : ℝ) < ε / 4)
  set M := μ.real Set.univ with hM
  have hM0 : 0 ≤ M := measureReal_nonneg
  set δ : ℝ := min 1 (ε / (8 * (M + 1))) with hδ
  have hδpos : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ ε / (8 * (M + 1)) := min_le_right _ _
  have hgc : g.toContinuousMap ∈ closure (Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ)))) :
      Set C(Circle1, ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, span_fourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨p, hp, hpd⟩ := Metric.mem_closure_iff.1 hgc δ hδpos
  rw [SetLike.mem_coe, ← Finsupp.range_linearCombination] at hp
  obtain ⟨c, rfl⟩ := hp
  refine ⟨c, ?_⟩
  have hpt : ∀ t, ‖polyC c t - g t‖ ≤ δ := fun t => by
    have h1 := ContinuousMap.norm_coe_le_norm
      (Finsupp.linearCombination ℂ (fourier (T := (1 : ℝ))) c - g.toContinuousMap) t
    rw [dist_comm, dist_eq_norm] at hpd
    exact h1.trans hpd.le
  have hgb : ∀ t, ‖g t‖ ≤ ‖g‖ := fun t => g.norm_coe_le_norm t
  have hint1 : Integrable (fun t => ‖polyC c t - g t‖ ^ 2) μ :=
    Integrable.of_bound (((polyC c).continuous.sub g.continuous).norm.pow 2).aestronglyMeasurable
      (δ ^ 2) (Eventually.of_forall fun t => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hpt t) 2)
  have hint2 : Integrable (fun t => ‖g t - f t‖ ^ 2) μ :=
    Integrable.of_bound ((g.continuous.measurable.sub
      (measurable_const.indicator hE)).norm.pow_const 2).aestronglyMeasurable
      ((‖g‖ + 1) ^ 2) (Eventually.of_forall fun t => by
        rw [Real.norm_of_nonneg (by positivity)]
        have h3 := norm_sub_le (g t) (f t)
        exact pow_le_pow_left₀ (norm_nonneg _) (by linarith [hgb t, hf1 t]) 2)
  have hint3 := integrable_normSq_polyC_sub μ c hE
  have h1 : ∫ t, ‖polyC c t - g t‖ ^ 2 ∂μ ≤ δ ^ 2 * M := by
    calc ∫ t, ‖polyC c t - g t‖ ^ 2 ∂μ ≤ ∫ _t, δ ^ 2 ∂μ :=
          integral_mono hint1 (integrable_const _) fun t =>
            pow_le_pow_left₀ (norm_nonneg _) (hpt t) 2
      _ = δ ^ 2 * M := by rw [integral_const, smul_eq_mul, mul_comm]
  have h2 : ∫ t, ‖g t - f t‖ ^ 2 ∂μ ≤ ε / 4 := by
    have e : (fun t => ‖g t - f t‖ ^ 2) = fun t => ‖f t - g t‖ ^ (2 : ℝ) := by
      funext t
      rw [norm_sub_rev, Real.rpow_two]
    rw [e]
    exact hg
  have h3 : δ ^ 2 * M ≤ ε / 8 := by
    have h4 : δ ^ 2 ≤ ε / (8 * (M + 1)) := (pow_le_of_le_one hδpos.le hδ1 two_ne_zero).trans hδ2
    calc δ ^ 2 * M ≤ ε / (8 * (M + 1)) * M := mul_le_mul_of_nonneg_right h4 hM0
      _ ≤ ε / 8 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  calc ∫ t, ‖polyC c t - f t‖ ^ 2 ∂μ
      ≤ ∫ t, (2 * ‖polyC c t - g t‖ ^ 2 + 2 * ‖f t - g t‖ ^ 2) ∂μ := by
        refine integral_mono hint3 ((hint1.const_mul 2).add ?_) fun t => normSq_sub_le_two _ _ _
        simpa only [norm_sub_rev] using hint2.const_mul 2
    _ = 2 * ∫ t, ‖polyC c t - g t‖ ^ 2 ∂μ + 2 * ∫ t, ‖g t - f t‖ ^ 2 ∂μ := by
        simp_rw [norm_sub_rev (f _) (g _)]
        rw [integral_add (hint1.const_mul 2) (hint2.const_mul 2), integral_const_mul,
          integral_const_mul]
    _ ≤ 2 * (δ ^ 2 * M) + 2 * (ε / 4) := by gcongr
    _ < ε := by linarith

end Density

section UnitaryDecomp

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (V : K ≃ₗᵢ[ℂ] K)

theorem tendsto_two_mul_ofReal_add {u v : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (hv : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun j => 2 * ENNReal.ofReal (u j) + 2 * ENNReal.ofReal (v j)) atTop (𝓝 0) := by
  have h1 := ENNReal.tendsto_ofReal hu
  have h2 := ENNReal.tendsto_ofReal hv
  rw [ENNReal.ofReal_zero] at h1 h2
  have h3 : Tendsto (fun j => (2 : ℝ≥0∞) * ENNReal.ofReal (u j)) atTop (𝓝 (2 * 0)) :=
    ENNReal.Tendsto.const_mul h1 (Or.inr ENNReal.ofNat_ne_top)
  have h4 : Tendsto (fun j => (2 : ℝ≥0∞) * ENNReal.ofReal (v j)) atTop (𝓝 (2 * 0)) :=
    ENNReal.Tendsto.const_mul h2 (Or.inr ENNReal.ofNat_ne_top)
  simpa using h3.add h4

theorem tendsto_one_div_succ : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- LEBESGUE DECOMPOSITION FOR A UNITARY: every vector is an absolutely continuous plus a
singular vector. The singular part is the limit of `P_j(V)x` for trigonometric polynomials
`P_j → 1_E` in `L²(σ_x)`, where `E` is a Lebesgue null set carrying the singular part of
`σ_x`. -/
theorem exists_ac_singular_decomp (x : K) :
    ∃ a s : K, x = a + s ∧ specMeas V.toLinearIsometry a ≪ volume ∧
      specMeas V.toLinearIsometry s ⟂ₘ volume := by
  set U' := V.toLinearIsometry with hU'
  set σ := specMeas U' x with hσ_def
  have hms := Measure.mutuallySingular_singularPart σ (volume : Measure Circle1)
  set E : Set Circle1 := hms.nullSetᶜ with hE_def
  have hEm : MeasurableSet E := hms.measurableSet_nullSet.compl
  have hEvol : (volume : Measure Circle1) E = 0 := hms.measure_compl_nullSet
  have hσF : ∀ F : Set Circle1, (volume : Measure Circle1) F = 0 → σ (F ∩ Eᶜ) = 0 := by
    intro F hF0
    have hdec := Measure.haveLebesgueDecomposition_add σ (volume : Measure Circle1)
    have h1 : σ.singularPart volume (F ∩ Eᶜ) = 0 := by
      refine measure_mono_null Set.inter_subset_right ?_
      rw [hE_def, compl_compl]
      exact hms.measure_nullSet
    have h2 : ((volume : Measure Circle1).withDensity (σ.rnDeriv volume)) (F ∩ Eᶜ) = 0 :=
      withDensity_absolutelyContinuous _ _ (measure_mono_null Set.inter_subset_left hF0)
    calc σ (F ∩ Eᶜ) = (σ.singularPart volume +
          (volume : Measure Circle1).withDensity (σ.rnDeriv volume)) (F ∩ Eᶜ) := by
          rw [← hdec]
      _ = 0 := by rw [Measure.add_apply, h1, h2, add_zero]
  set f : Circle1 → ℂ := E.indicator fun _ => (1 : ℂ) with hf_def
  have happ : ∀ j : ℕ, ∃ c : ℤ →₀ ℂ, ∫ t, ‖polyC c t - f t‖ ^ 2 ∂σ < 1 / ((j : ℝ) + 1) :=
    fun j => exists_polyC_approx σ hEm (by positivity)
  choose c hc using happ
  have hint : ∀ d : ℤ →₀ ℂ, Integrable (fun t => ‖polyC d t - f t‖ ^ 2) σ := fun d =>
    integrable_normSq_polyC_sub σ d hEm
  have hnn : ∀ d : ℤ →₀ ℂ, (0 : Circle1 → ℝ) ≤ᵐ[σ] fun t => ‖polyC d t - f t‖ ^ 2 := fun d =>
    Eventually.of_forall fun t => by positivity
  set y : ℕ → K := fun j => polyVec V x (c j) with hy_def
  -- Cauchy
  have hdist : ∀ j k : ℕ, dist (y j) (y k) ^ 2 ≤ 2 / ((j : ℝ) + 1) + 2 / ((k : ℝ) + 1) := by
    intro j k
    rw [dist_eq_norm, hy_def]
    simp only
    rw [← map_sub, norm_sq_polyVec]
    calc ∫ t, ‖polyC (c j - c k) t‖ ^ 2 ∂σ
        ≤ ∫ t, (2 * ‖polyC (c j) t - f t‖ ^ 2 + 2 * ‖polyC (c k) t - f t‖ ^ 2) ∂σ := by
          refine integral_mono ((BoundedContinuousFunction.mkOfCompact
            ⟨_, continuous_normSq_polyC (c j - c k)⟩).integrable σ)
            (((hint _).const_mul 2).add ((hint _).const_mul 2)) fun t => ?_
          simp only
          rw [map_sub, ContinuousMap.sub_apply]
          exact normSq_sub_le_two _ _ _
      _ = 2 * ∫ t, ‖polyC (c j) t - f t‖ ^ 2 ∂σ + 2 * ∫ t, ‖polyC (c k) t - f t‖ ^ 2 ∂σ := by
          rw [integral_add ((hint _).const_mul 2) ((hint _).const_mul 2), integral_const_mul,
            integral_const_mul]
      _ ≤ 2 * (1 / ((j : ℝ) + 1)) + 2 * (1 / ((k : ℝ) + 1)) := by
          gcongr
          · exact (hc j).le
          · exact (hc k).le
      _ = _ := by ring
  have hcauchy : CauchySeq y := by
    refine cauchySeq_of_le_tendsto_0 (fun N : ℕ => Real.sqrt (4 / ((N : ℝ) + 1)))
      (fun n m N hn hm => ?_) ?_
    · rw [← Real.sqrt_sq dist_nonneg]
      apply Real.sqrt_le_sqrt
      refine (hdist n m).trans ?_
      have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
      have hm' : (N : ℝ) ≤ m := by exact_mod_cast hm
      have h1 : 2 / ((n : ℝ) + 1) ≤ 2 / ((N : ℝ) + 1) := by gcongr
      have h2 : 2 / ((m : ℝ) + 1) ≤ 2 / ((N : ℝ) + 1) := by gcongr
      have h3 : (4 : ℝ) / ((N : ℝ) + 1) = 2 / ((N : ℝ) + 1) + 2 / ((N : ℝ) + 1) := by ring
      linarith
    · have h4 : Tendsto (fun N : ℕ => 4 / ((N : ℝ) + 1)) atTop (𝓝 0) := by
        have := tendsto_one_div_succ.const_mul 4
        simpa [div_eq_mul_inv] using this
      have h5 := (Real.continuous_sqrt.tendsto 0).comp h4
      rw [Real.sqrt_zero] at h5
      exact h5
  obtain ⟨s, hs⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hns : Tendsto (fun j => ‖y j - s‖ ^ 2) atTop (𝓝 0) := by
    have := (tendsto_iff_norm_sub_tendsto_zero.1 hs).pow 2
    simpa using this
  have hns' : Tendsto (fun j => ‖s - y j‖ ^ 2) atTop (𝓝 0) := by
    simpa only [norm_sub_rev] using hns
  -- the singular part
  have hsing : specMeas U' s Eᶜ = 0 := by
    have hbound : ∀ j : ℕ, specMeas U' s Eᶜ ≤
        2 * ENNReal.ofReal (1 / ((j : ℝ) + 1)) + 2 * ENNReal.ofReal (‖s - y j‖ ^ 2) := by
      intro j
      have hle := specMeas_add_le U' (y j) (s - y j)
      rw [add_sub_cancel] at hle
      have h1 : specMeas U' (y j) Eᶜ ≤ ENNReal.ofReal (1 / ((j : ℝ) + 1)) := by
        rw [hy_def, specMeas_polyVec_apply V x (c j) hEm.compl]
        calc ∫⁻ t in Eᶜ, ENNReal.ofReal (‖polyC (c j) t‖ ^ 2) ∂σ
            = ∫⁻ t in Eᶜ, ENNReal.ofReal (‖polyC (c j) t - f t‖ ^ 2) ∂σ := by
              refine setLIntegral_congr_fun hEm.compl fun t ht => ?_
              rw [hf_def, Set.indicator_of_notMem ht, sub_zero]
          _ ≤ ∫⁻ t, ENNReal.ofReal (‖polyC (c j) t - f t‖ ^ 2) ∂σ :=
              setLIntegral_le_lintegral _ _
          _ = ENNReal.ofReal (∫ t, ‖polyC (c j) t - f t‖ ^ 2 ∂σ) :=
              (ofReal_integral_eq_lintegral_ofReal (hint _) (hnn _)).symm
          _ ≤ ENNReal.ofReal (1 / ((j : ℝ) + 1)) := ENNReal.ofReal_le_ofReal (hc j).le
      have h2 : specMeas U' (s - y j) Eᶜ ≤ ENNReal.ofReal (‖s - y j‖ ^ 2) :=
        specMeas_le_norm_sq _ _ _
      calc specMeas U' s Eᶜ
          ≤ ((2 : ℝ≥0∞) • specMeas U' (y j) + (2 : ℝ≥0∞) • specMeas U' (s - y j)) Eᶜ := hle _
        _ = 2 * specMeas U' (y j) Eᶜ + 2 * specMeas U' (s - y j) Eᶜ := by
          simp [Measure.add_apply, Measure.smul_apply]
        _ ≤ _ := by gcongr
    exact le_antisymm (ge_of_tendsto' (tendsto_two_mul_ofReal_add tendsto_one_div_succ hns')
      hbound) bot_le
  -- the absolutely continuous part
  have hac : specMeas U' (x - s) ≪ volume := by
    intro F hF0
    obtain ⟨F', hFF', hF'm, hF'0⟩ := exists_measurable_superset_of_null hF0
    refine measure_mono_null hFF' ?_
    have hbound : ∀ j : ℕ, specMeas U' (x - s) F' ≤
        2 * ENNReal.ofReal (1 / ((j : ℝ) + 1)) + 2 * ENNReal.ofReal (‖y j - s‖ ^ 2) := by
      intro j
      have hle := specMeas_add_le U' (x - y j) (y j - s)
      rw [sub_add_sub_cancel] at hle
      have hxy : x - y j = polyVec V x (Finsupp.single 0 1 - c j) := by
        rw [map_sub, polyVec_single_zero]
      have h1 : specMeas U' (x - y j) F' ≤ ENNReal.ofReal (1 / ((j : ℝ) + 1)) := by
        rw [hxy, specMeas_polyVec_apply V x _ hF'm, ← lintegral_inter_add_sdiff _ F' hEm]
        have hz : ∫⁻ t in F' \ E, ENNReal.ofReal (‖polyC (Finsupp.single 0 1 - c j) t‖ ^ 2) ∂σ
            = 0 := setLIntegral_measure_zero _ _ (by rw [Set.sdiff_eq]; exact hσF F' hF'0)
        rw [hz, add_zero]
        calc ∫⁻ t in F' ∩ E, ENNReal.ofReal (‖polyC (Finsupp.single 0 1 - c j) t‖ ^ 2) ∂σ
            = ∫⁻ t in F' ∩ E, ENNReal.ofReal (‖polyC (c j) t - f t‖ ^ 2) ∂σ := by
              refine setLIntegral_congr_fun (hF'm.inter hEm) fun t ht => ?_
              rw [map_sub, ContinuousMap.sub_apply, polyC_single_zero, hf_def,
                Set.indicator_of_mem ht.2, norm_sub_rev]
          _ ≤ ∫⁻ t, ENNReal.ofReal (‖polyC (c j) t - f t‖ ^ 2) ∂σ :=
              setLIntegral_le_lintegral _ _
          _ = ENNReal.ofReal (∫ t, ‖polyC (c j) t - f t‖ ^ 2 ∂σ) :=
              (ofReal_integral_eq_lintegral_ofReal (hint _) (hnn _)).symm
          _ ≤ ENNReal.ofReal (1 / ((j : ℝ) + 1)) := ENNReal.ofReal_le_ofReal (hc j).le
      have h2 : specMeas U' (y j - s) F' ≤ ENNReal.ofReal (‖y j - s‖ ^ 2) :=
        specMeas_le_norm_sq _ _ _
      calc specMeas U' (x - s) F'
          ≤ ((2 : ℝ≥0∞) • specMeas U' (x - y j) + (2 : ℝ≥0∞) • specMeas U' (y j - s)) F' :=
            hle _
        _ = 2 * specMeas U' (x - y j) F' + 2 * specMeas U' (y j - s) F' := by
          simp [Measure.add_apply, Measure.smul_apply]
        _ ≤ _ := by gcongr
    exact le_antisymm (ge_of_tendsto' (tendsto_two_mul_ofReal_add tendsto_one_div_succ hns)
      hbound) bot_le
  exact ⟨x - s, s, (sub_add_cancel x s).symm, hac,
    ⟨Eᶜ, hEm.compl, hsing, by rw [compl_compl]; exact hEvol⟩⟩

/-- Coefficients of the conjugate polynomial `t ↦ conj (P t)`. -/
def adjCoeff (c : ℤ →₀ ℂ) : ℤ →₀ ℂ :=
  Finsupp.mapDomain (fun k => -k) (c.mapRange (starRingEnd ℂ) (map_zero _))

omit [CompleteSpace K] in
theorem polyVec_apply' (x : K) (d : ℤ →₀ ℂ) :
    polyVec V x d = d.sum fun k a => a • (V ^ k) x := by
  rw [polyVec, Finsupp.linearCombination_apply]

theorem polyC_apply' (d : ℤ →₀ ℂ) (t : Circle1) : polyC d t = d.sum fun k a => a * fourier k t := by
  rw [polyC_apply]
  rfl

omit [CompleteSpace K] in
theorem polyVec_adjCoeff (x : K) (c : ℤ →₀ ℂ) :
    polyVec V x (adjCoeff c) = ∑ k ∈ c.support, conj (c k) • (V ^ (-k)) x := by
  rw [polyVec_apply', adjCoeff,
    Finsupp.sum_mapDomain_index (h := fun k (a : ℂ) => a • (V ^ k) x) (fun _ => zero_smul _ _)
      (fun _ _ _ => add_smul _ _ _),
    Finsupp.sum_mapRange_index (h := fun k (a : ℂ) => a • (V ^ (-k)) x)
      (fun _ => zero_smul _ _)]
  rfl

theorem polyC_adjCoeff (c : ℤ →₀ ℂ) (t : Circle1) : polyC (adjCoeff c) t = conj (polyC c t) := by
  rw [polyC_apply', adjCoeff,
    Finsupp.sum_mapDomain_index (h := fun k (a : ℂ) => a * fourier k t) (fun _ => zero_mul _)
      (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_mapRange_index (h := fun k (a : ℂ) => a * fourier (-k) t) (fun _ => zero_mul _),
    polyC_apply, map_sum, Finsupp.sum]
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul, fourier_neg]

omit [CompleteSpace K] in
theorem inner_polyVec_adj (a s : K) (c : ℤ →₀ ℂ) :
    ⟪a, polyVec V s c⟫_ℂ = ⟪polyVec V a (adjCoeff c), s⟫_ℂ := by
  rw [polyVec_eq, polyVec_adjCoeff, inner_sum, sum_inner]
  refine sum_congr rfl fun k _ => ?_
  rw [inner_smul_right, inner_smul_left, Complex.conj_conj]
  congr 1
  rw [← LinearIsometryEquiv.inner_map_map (V ^ (-k)) a ((V ^ k) s), zpow_mul_apply,
    neg_add_cancel, zpow_zero, LinearIsometryEquiv.coe_one, id]

omit [CompleteSpace K] in
/-- For a unitary, absolutely continuous vectors are orthogonal to singular ones. -/
theorem inner_eq_zero_of_ac_singular {a s : K} (ha : specMeas V.toLinearIsometry a ≪ volume)
    (hs : specMeas V.toLinearIsometry s ⟂ₘ volume) : ⟪a, s⟫_ℂ = 0 := by
  set σa := specMeas V.toLinearIsometry a
  set σs := specMeas V.toLinearIsometry s
  set E : Set Circle1 := hs.nullSetᶜ with hE_def
  have hEm : MeasurableSet E := hs.measurableSet_nullSet.compl
  have hσsE : σs Eᶜ = 0 := by
    rw [hE_def, compl_compl]
    exact hs.measure_nullSet
  have hσaE : σa E = 0 := ha hs.measure_compl_nullSet
  set f : Circle1 → ℂ := E.indicator fun _ => (1 : ℂ) with hf_def
  have happ : ∀ j : ℕ, ∃ c : ℤ →₀ ℂ,
      ∫ t, ‖polyC c t - f t‖ ^ 2 ∂(σa + σs) < 1 / ((j : ℝ) + 1) :=
    fun j => exists_polyC_approx _ hEm (by positivity)
  choose c hc using happ
  have hsplit : ∀ j : ℕ, ∫ t, ‖polyC (c j) t - f t‖ ^ 2 ∂σa +
      ∫ t, ‖polyC (c j) t - f t‖ ^ 2 ∂σs < 1 / ((j : ℝ) + 1) := fun j => by
    rw [← integral_add_measure (integrable_normSq_polyC_sub _ _ hEm)
      (integrable_normSq_polyC_sub _ _ hEm)]
    exact hc j
  have hnn : ∀ (μ : Measure Circle1) (j : ℕ), 0 ≤ ∫ t, ‖polyC (c j) t - f t‖ ^ 2 ∂μ :=
    fun μ j => integral_nonneg fun t => by positivity
  have hS : ∀ j : ℕ, ‖s - polyVec V s (c j)‖ ^ 2 < 1 / ((j : ℝ) + 1) := by
    intro j
    rw [norm_sub_rev, show polyVec V s (c j) - s = polyVec V s (c j - Finsupp.single 0 1) by
      rw [map_sub, polyVec_single_zero], norm_sq_polyVec]
    have e : ∫ t, ‖polyC (c j - Finsupp.single 0 1) t‖ ^ 2 ∂σs =
        ∫ t, ‖polyC (c j) t - f t‖ ^ 2 ∂σs := by
      refine integral_congr_ae ?_
      have hae : ∀ᵐ t ∂σs, t ∈ E := mem_ae_iff.2 hσsE
      filter_upwards [hae] with t ht
      rw [map_sub, ContinuousMap.sub_apply, polyC_single_zero, hf_def, Set.indicator_of_mem ht]
    rw [e]
    linarith [hsplit j, hnn σa j]
  have hA : ∀ j : ℕ, ‖polyVec V a (adjCoeff (c j))‖ ^ 2 < 1 / ((j : ℝ) + 1) := by
    intro j
    rw [norm_sq_polyVec]
    have e : ∫ t, ‖polyC (adjCoeff (c j)) t‖ ^ 2 ∂σa = ∫ t, ‖polyC (c j) t - f t‖ ^ 2 ∂σa := by
      refine integral_congr_ae ?_
      have hae : ∀ᵐ t ∂σa, t ∉ E := measure_eq_zero_iff_ae_notMem.1 hσaE
      filter_upwards [hae] with t ht
      rw [polyC_adjCoeff, Complex.norm_conj, hf_def, Set.indicator_of_notMem ht, sub_zero]
    rw [e]
    linarith [hsplit j, hnn σs j]
  have hsq : ∀ (v : K) (j : ℕ), ‖v‖ ^ 2 < 1 / ((j : ℝ) + 1) →
      ‖v‖ ≤ Real.sqrt (1 / ((j : ℝ) + 1)) := fun v j h => by
    rw [← Real.sqrt_sq (norm_nonneg v)]
    exact Real.sqrt_le_sqrt h.le
  have hbound : ∀ j : ℕ, ‖⟪a, s⟫_ℂ‖ ≤ (‖a‖ + ‖s‖) * Real.sqrt (1 / ((j : ℝ) + 1)) := by
    intro j
    have e : ⟪a, s⟫_ℂ = ⟪a, s - polyVec V s (c j)⟫_ℂ + ⟪polyVec V a (adjCoeff (c j)), s⟫_ℂ := by
      rw [← inner_polyVec_adj, ← inner_add_right, sub_add_cancel]
    calc ‖⟪a, s⟫_ℂ‖ ≤ ‖⟪a, s - polyVec V s (c j)⟫_ℂ‖ +
          ‖⟪polyVec V a (adjCoeff (c j)), s⟫_ℂ‖ := by rw [e]; exact norm_add_le _ _
      _ ≤ ‖a‖ * ‖s - polyVec V s (c j)‖ + ‖polyVec V a (adjCoeff (c j))‖ * ‖s‖ :=
          add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
      _ ≤ ‖a‖ * Real.sqrt (1 / ((j : ℝ) + 1)) + Real.sqrt (1 / ((j : ℝ) + 1)) * ‖s‖ := by
          gcongr
          · exact hsq _ j (hS j)
          · exact hsq _ j (hA j)
      _ = _ := by ring
  have hlim : Tendsto (fun j : ℕ => (‖a‖ + ‖s‖) * Real.sqrt (1 / ((j : ℝ) + 1))) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ => Real.sqrt (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
      have h5 := (Real.continuous_sqrt.tendsto 0).comp tendsto_one_div_succ
      rw [Real.sqrt_zero] at h5
      exact h5
    simpa using h1.const_mul (‖a‖ + ‖s‖)
  exact norm_le_zero_iff.1 (ge_of_tendsto' hlim hbound)

end UnitaryDecomp

end

end GelfondSarnak.MorphicInputs
