import GelfondSarnak.Morphic.FlatnessAssembly

/-!
# Tools for (d:raw-lower)

Paper, proof of Proposition d:projected-flatness, (d:raw-lower): "Residue counting gives mean
`v + O(J/P₀)` and variance at most `v` for `k_d`. Since `v → ∞`, Chebyshev bounds each failure
of `w_d = 1` by `16/T₀²`. … Finally the correlation at height `Hc/d ∈ [c/ξ, c]` differs from
that at `c` by at most `8(ξ − 1)`, by normalized restriction."

This file proves the measure-theoretic tools:
* integrals of the divisibility tests on any model limit: `E[1_{p∣n}] = 1/p`,
  `E[1_{p∣n} 1_{q∣n}] = 1/(pq)` for coprime `p, q` (`integral_divF`, `integral_divF_mul`);
* the first two moments of `k_d` and Chebyshev for the cutoff (`integral_sum_divF_sq_le`,
  `measure_abs_sub_ge_le`);
* the height law `η_c(x ≤ s) = s/c` (`IsPointLimit.measure_Iic_height`);
* normalized averages over nested sets differ by at most `8(1 − μE/μF)` for tests bounded by
  four (`norm_normAvg_sub_le`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology GelfondSarnak.MorphicInputs
open scoped BigOperators ComplexConjugate BoundedContinuousFunction

/-! ### Sample identities and integrals of divisibility tests -/

/-- `1_{p∣n}` as a real bounded continuous test. -/
def divTest (p : ℕ) : ModelPt →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (divF p) (continuous_divF p) 2
    (fun ω => by rw [Real.norm_eq_abs]; exact abs_divF_le p ω)

theorem divTest_apply (p : ℕ) (ω : ModelPt) : divTest p ω = divF p ω := rfl

/-- Two real tests that agree at every sample have the same integral against a limit. -/
theorem IsPointLimit.integral_eq_of_samples {M : ℕ → ℕ} {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ}
    {t : ℕ → ℝ} {ξ : Measure ModelPt} (hξ : IsPointLimit M (modelPoint N u t) ξ)
    (f g : ModelPt →ᵇ ℝ) (h : ∀ j n, f (modelPoint N u t j n) = g (modelPoint N u t j n)) :
    ∫ ω, f ω ∂ξ = ∫ ω, g ω ∂ξ :=
  tendsto_nhds_unique (hξ.tendsto_real f) ((hξ.tendsto_real g).congr fun j => by
    simp only [h])

theorem integral_divF {M : ℕ → ℕ} {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ}
    (hM : Tendsto M atTop atTop) {ξ : Measure ModelPt} (hξ : IsPointLimit M (modelPoint N u t) ξ)
    {p : ℕ} (hp : 1 ≤ p) : ∫ ω, divF p ω ∂ξ = 1 / p := by
  haveI := hξ.1
  have h := hξ.integral_resFun hM hp (norm_divIndicator_le p)
  have hsum : ∑ r : Fin p, divIndicator p r = 1 := by
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin p)]
    · simp [divIndicator]
    · intro b _ hb
      have : (b : ℕ) ≠ 0 := fun h0 => hb (Fin.ext h0)
      simp [divIndicator, this]
    · simp
  rw [hsum, mul_one] at h
  have hint : Integrable (resFun p (divIndicator p)) ξ :=
    (resTest p (divIndicator p)).integrable ξ
  unfold divF
  have hre : ∫ ω, (resFun p (divIndicator p) ω).re ∂ξ =
      (∫ ω, resFun p (divIndicator p) ω ∂ξ).re := by
    have := integral_re hint
    simpa only [RCLike.re_to_complex] using this
  rw [hre, h, show ((p : ℂ))⁻¹ = (((p : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re,
    one_div]

theorem divF_mul_modelPoint {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : Nat.Coprime p q)
    (N : ℕ → ℕ) (u : ℕ → ℕ → ℂ) (t : ℕ → ℝ) (j n : ℕ) :
    divF p (modelPoint N u t j n) * divF q (modelPoint N u t j n) =
      divF (p * q) (modelPoint N u t j n) := by
  rw [divF_modelPoint hp, divF_modelPoint hq, divF_modelPoint (Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by omega) (by omega)))]
  by_cases h1 : p ∣ n
  · by_cases h2 : q ∣ n
    · rw [if_pos h1, if_pos h2, if_pos (hpq.mul_dvd_of_dvd_of_dvd h1 h2)]; ring
    · rw [if_pos h1, if_neg h2, if_neg fun h => h2 ((Nat.dvd_mul_left q p).trans h)]; ring
  · rw [if_neg h1, if_neg fun h => h1 ((Nat.dvd_mul_right p q).trans h)]; ring

theorem divF_sq_modelPoint {p : ℕ} (hp : 1 ≤ p) (N : ℕ → ℕ) (u : ℕ → ℕ → ℂ) (t : ℕ → ℝ)
    (j n : ℕ) :
    divF p (modelPoint N u t j n) * divF p (modelPoint N u t j n) =
      divF p (modelPoint N u t j n) := by
  rw [divF_modelPoint hp]
  split_ifs <;> ring

theorem integral_divF_mul {M : ℕ → ℕ} {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ}
    (hM : Tendsto M atTop atTop) {ξ : Measure ModelPt} (hξ : IsPointLimit M (modelPoint N u t) ξ)
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : Nat.Coprime p q) :
    ∫ ω, divF p ω * divF q ω ∂ξ = 1 / (p * q) := by
  have h := hξ.integral_eq_of_samples (divTest p * divTest q) (divTest (p * q))
    fun j n => by
      simp only [BoundedContinuousFunction.coe_mul, Pi.mul_apply, divTest_apply]
      exact divF_mul_modelPoint hp hq hpq N u t j n
  simp only [BoundedContinuousFunction.coe_mul, Pi.mul_apply, divTest_apply] at h
  rw [h, integral_divF hM hξ (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega)
    (by omega)))]
  push_cast; ring

theorem integral_divF_sq {M : ℕ → ℕ} {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ}
    (hM : Tendsto M atTop atTop) {ξ : Measure ModelPt} (hξ : IsPointLimit M (modelPoint N u t) ξ)
    {p : ℕ} (hp : 1 ≤ p) : ∫ ω, divF p ω * divF p ω ∂ξ = 1 / p := by
  have h := hξ.integral_eq_of_samples (divTest p * divTest p) (divTest p)
    fun j n => by
      simp only [BoundedContinuousFunction.coe_mul, Pi.mul_apply, divTest_apply]
      exact divF_sq_modelPoint hp N u t j n
  simp only [BoundedContinuousFunction.coe_mul, Pi.mul_apply, divTest_apply] at h
  rw [h, integral_divF hM hξ hp]

/-! ### Moments of `k_d` and Chebyshev -/

theorem integrable_divF {ξ : Measure ModelPt} [IsFiniteMeasure ξ] (p : ℕ) :
    Integrable (divF p) ξ := (divTest p).integrable ξ

theorem integrable_divF_mul {ξ : Measure ModelPt} [IsFiniteMeasure ξ] (p q : ℕ) :
    Integrable (fun ω => divF p ω * divF q ω) ξ := (divTest p * divTest q).integrable ξ

/-- First moment of a sum of divisibility tests over distinct primes. -/
theorem integral_sum_divF {M : ℕ → ℕ} {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ}
    (hM : Tendsto M atTop atTop) {ξ : Measure ModelPt} (hξ : IsPointLimit M (modelPoint N u t) ξ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∫ ω, ∑ p ∈ P, divF p ω ∂ξ = ∑ p ∈ P, (1 : ℝ) / p := by
  haveI := hξ.1
  rw [integral_finset_sum _ fun p _ => integrable_divF p]
  exact Finset.sum_congr rfl fun p hp => integral_divF hM hξ (hP p hp).one_lt.le

/-- Second moment: `E[(∑_{p∈P} 1_{p∣n})²] ≤ m + m²` with `m = ∑ 1/p`. -/
theorem integral_sum_divF_sq_le {M : ℕ → ℕ} {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ}
    (hM : Tendsto M atTop atTop) {ξ : Measure ModelPt} (hξ : IsPointLimit M (modelPoint N u t) ξ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∫ ω, (∑ p ∈ P, divF p ω) ^ 2 ∂ξ ≤
      ∑ p ∈ P, (1 : ℝ) / p + (∑ p ∈ P, (1 : ℝ) / p) ^ 2 := by
  haveI := hξ.1
  have e : ∀ ω, (∑ p ∈ P, divF p ω) ^ 2 = ∑ p ∈ P, ∑ q ∈ P, divF p ω * divF q ω := by
    intro ω; rw [sq, Finset.sum_mul_sum]
  simp_rw [e]
  rw [integral_finset_sum _ fun p _ => integrable_finset_sum _ fun q _ => integrable_divF_mul p q]
  have hterm : ∀ p ∈ P, ∫ ω, ∑ q ∈ P, divF p ω * divF q ω ∂ξ ≤
      1 / p + ∑ q ∈ P, (1 : ℝ) / p * (1 / q) := by
    intro p hp
    rw [integral_finset_sum _ fun q _ => integrable_divF_mul p q]
    rw [← Finset.add_sum_erase P _ hp, ← Finset.add_sum_erase P _ hp]
    have hpp := integral_divF_sq hM hξ (hP p hp).one_lt.le
    have hrest : ∑ q ∈ P.erase p, ∫ ω, divF p ω * divF q ω ∂ξ ≤
        ∑ q ∈ P.erase p, (1 : ℝ) / p * (1 / q) := by
      refine Finset.sum_le_sum fun q hq => ?_
      have hqp : q ≠ p := Finset.ne_of_mem_erase hq
      have hq' : q ∈ P := Finset.mem_of_mem_erase hq
      have hcop : Nat.Coprime p q :=
        (Nat.coprime_primes (hP p hp) (hP q hq')).mpr (Ne.symm hqp)
      rw [integral_divF_mul hM hξ (hP p hp).one_lt.le (hP q hq').one_lt.le hcop]
      rw [one_div_mul_one_div]
    have hpos : (0 : ℝ) ≤ 1 / p * (1 / p) := by positivity
    rw [hpp]
    linarith
  calc ∑ p ∈ P, ∫ ω, ∑ q ∈ P, divF p ω * divF q ω ∂ξ
      ≤ ∑ p ∈ P, (1 / (p : ℝ) + ∑ q ∈ P, (1 : ℝ) / p * (1 / q)) := Finset.sum_le_sum hterm
    _ = ∑ p ∈ P, (1 : ℝ) / p + (∑ p ∈ P, (1 : ℝ) / p) ^ 2 := by
        rw [Finset.sum_add_distrib, sq, Finset.sum_mul_sum]

/-- Chebyshev for a real function with `E f = m` and `E f² ≤ m + m²`. -/
theorem measure_abs_sub_ge_le {ξ : Measure ModelPt} [IsProbabilityMeasure ξ] {f : ModelPt → ℝ}
    (hf : Continuous f) {C : ℝ} (hfC : ∀ ω, |f ω| ≤ C) {m : ℝ} (hm : ∫ ω, f ω ∂ξ = m)
    (h2 : ∫ ω, f ω ^ 2 ∂ξ ≤ m + m ^ 2) {s : ℝ} (hs : 0 < s) :
    (ξ {ω | s ≤ |f ω - m|}).toReal ≤ m / s ^ 2 := by
  have hint : Integrable f ξ := Integrable.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hfC ω)
  have hint2 : Integrable (fun ω => f ω ^ 2) ξ := Integrable.of_bound
    (hf.pow 2).aestronglyMeasurable (C ^ 2) (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hfC ω) 2)
  have hvar : ∫ ω, (f ω - m) ^ 2 ∂ξ ≤ m := by
    have e : ∀ ω, (f ω - m) ^ 2 = (f ω ^ 2 - 2 * m * f ω) + m ^ 2 := fun ω => by ring
    simp_rw [e]
    have i1 : Integrable (fun ω => f ω ^ 2 - 2 * m * f ω) ξ := hint2.sub (hint.const_mul _)
    rw [integral_add i1 (integrable_const _), integral_sub hint2 (hint.const_mul _),
      integral_const_mul, hm, integral_const, probReal_univ, one_smul]
    nlinarith
  have hint3 : Integrable (fun ω => (f ω - m) ^ 2) ξ := by
    have e : (fun ω => (f ω - m) ^ 2) = fun ω => f ω ^ 2 - 2 * m * f ω + m ^ 2 := funext
      fun ω => by ring
    rw [e]; exact (hint2.sub (hint.const_mul _)).add (integrable_const _)
  have hmk := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω => sq_nonneg _) hint3
    (s ^ 2)
  have hsub : {ω | s ≤ |f ω - m|} ⊆ {ω | s ^ 2 ≤ (f ω - m) ^ 2} := fun ω hω => by
    simp only [Set.mem_setOf_eq] at hω ⊢
    rw [← sq_abs (f ω - m)]
    exact pow_le_pow_left₀ hs.le hω 2
  have hmono : (ξ {ω | s ≤ |f ω - m|}).toReal ≤ (ξ {ω | s ^ 2 ≤ (f ω - m) ^ 2}).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  rw [le_div_iff₀ (by positivity)]
  have : s ^ 2 * (ξ {ω | s ^ 2 ≤ (f ω - m) ^ 2}).toReal ≤ m := by
    simpa [Measure.real] using hmk.trans hvar
  nlinarith [sq_nonneg s]

/-! ### The height law at any height -/

/-- `η_c(x ≤ s) = min(s/c, 1)` for a limit `η_c` of the windows `⌊cN_j⌋`. -/
theorem IsPointLimit.measure_Iic_height {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ}
    (hN : Tendsto N atTop atTop) (hu : ∀ j n, ‖u j n‖ ≤ 1) {c : ℝ} (hc : 0 < c)
    {ξ : Measure ModelPt} (hξ : IsPointLimit (fun j => ⌊c * N j⌋₊) (modelPoint N u t) ξ)
    (hM1 : ∀ j, 1 ≤ ⌊c * N j⌋₊) {s : ℝ} (hs : 0 ≤ s) :
    ξ (Prod.fst ⁻¹' Set.Iic s) = ENNReal.ofReal (min (s / c) 1) := by
  set Ms : ℕ → ℕ := fun j => ⌊c * N j⌋₊ with hMs
  have hMsT : Tendsto Ms atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_natCast_atTop_atTop.comp hN).const_mul_atTop hc)
  have hN1 : ∀ j, 1 ≤ N j := by
    intro j
    by_contra h0
    have h0' : N j = 0 := by omega
    have := hM1 j
    rw [h0'] at this
    simp at this
  set ζ := ξ.map (heightScale c⁻¹) with hζdef
  have hζ1 : IsPointLimit Ms (fun j n => heightScale c⁻¹ (modelPoint N u t j n)) ζ :=
    hξ.map_continuous (continuous_heightScale _)
  have hbox : ∀ j, ∀ n ∈ Finset.Icc 1 (Ms j),
      heightScale c⁻¹ (modelPoint N u t j n) ∈ modelBox 1 := by
    intro j n hn
    refine modelPoint_scaled_mem_box hu hc ?_ (hN1 j)
    have h1 : (n : ℝ) ≤ Ms j := by exact_mod_cast (Finset.mem_Icc.mp hn).2
    exact h1.trans (Nat.floor_le (by positivity))
  have hbox' : ∀ j, ∀ n ∈ Finset.Icc 1 (Ms j), modelPoint Ms u t j n ∈ modelBox 1 := by
    intro j n hn
    refine modelPoint_mem_modelBox t hu ?_
    have hMp : (0 : ℝ) < Ms j := by exact_mod_cast hM1 j
    rw [div_le_iff₀ hMp, one_mul]
    exact_mod_cast (Finset.mem_Icc.mp hn).2
  have hζ : IsModelLimit Ms u t ζ :=
    hζ1.of_close (isCompact_modelBox 1) hbox hbox' (heightScale_close hN hc fun j => le_rfl)
  have h1 := hζ.measure_Iic hMsT hM1 (div_nonneg hs hc.le)
  rw [hζdef, Measure.map_apply (continuous_heightScale _).measurable
    (measurable_fst measurableSet_Iic), heightScale_preimage_Iic (inv_pos.mpr hc),
    show s / c / c⁻¹ = s by field_simp] at h1
  exact h1

/-! ### Normalized averages over nested sets -/

/-- For `E ⊆ F` of positive measure and `‖X‖ ≤ 4`,
`‖μ(E)⁻¹ ∫_E X − μ(F)⁻¹ ∫_F X‖ ≤ 8 (1 − μ(E)/μ(F))`. -/
theorem norm_normAvg_sub_le {μ : Measure ModelPt} [IsFiniteMeasure μ] {E F : Set ModelPt}
    (hEm : MeasurableSet E) (hFm : MeasurableSet F) (hEF : E ⊆ F) (hE : 0 < μ.real E)
    {X : ModelPt → ℂ} (hX : Integrable X μ) (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ 4) :
    ‖(μ.real E)⁻¹ • ∫ ω in E, X ω ∂μ - (μ.real F)⁻¹ • ∫ ω in F, X ω ∂μ‖ ≤
      8 * (1 - μ.real E / μ.real F) := by
  have hFE : μ.real E ≤ μ.real F := measureReal_mono hEF
  have hF : 0 < μ.real F := hE.trans_le hFE
  have hsplit : ∫ ω in F, X ω ∂μ = ∫ ω in E, X ω ∂μ + ∫ ω in F \ E, X ω ∂μ := by
    rw [← setIntegral_union disjoint_sdiff_self_right (hFm.diff hEm) hX.integrableOn
      hX.integrableOn, Set.union_diff_cancel hEF]
  have hbE : ‖∫ ω in E, X ω ∂μ‖ ≤ 4 * μ.real E := by
    have := norm_setIntegral_le_of_norm_le_const_ae' (s := E) (C := 4) (measure_lt_top μ E)
      (hXb.mono fun ω h _ => h)
    simpa [Measure.real, mul_comm] using this
  have hbD : ‖∫ ω in F \ E, X ω ∂μ‖ ≤ 4 * μ.real (F \ E) := by
    have := norm_setIntegral_le_of_norm_le_const_ae' (s := F \ E) (C := 4)
      (measure_lt_top μ _) (hXb.mono fun ω h _ => h)
    simpa [Measure.real, mul_comm] using this
  have hD : μ.real (F \ E) = μ.real F - μ.real E := measureReal_sdiff hEF hEm
  rw [hsplit]
  set a := μ.real E
  set b := μ.real F
  set I := ∫ ω in E, X ω ∂μ
  set J := ∫ ω in F \ E, X ω ∂μ
  have e : a⁻¹ • I - b⁻¹ • (I + J) = ((a⁻¹ - b⁻¹ : ℝ) : ℂ) * I - ((b⁻¹ : ℝ) : ℂ) * J := by
    simp only [Complex.real_smul]; push_cast; ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (inv_anti₀ hE hFE)),
    abs_of_pos (inv_pos.mpr hF)]
  rw [hD] at hbD
  have h1 : (a⁻¹ - b⁻¹) * ‖I‖ ≤ (a⁻¹ - b⁻¹) * (4 * a) :=
    mul_le_mul_of_nonneg_left hbE (sub_nonneg.mpr (inv_anti₀ hE hFE))
  have h2 : b⁻¹ * ‖J‖ ≤ b⁻¹ * (4 * (b - a)) :=
    mul_le_mul_of_nonneg_left hbD (inv_pos.mpr hF).le
  have e1 : (a⁻¹ - b⁻¹) * (4 * a) = 4 * (1 - a / b) := by field_simp
  have e2 : b⁻¹ * (4 * (b - a)) = 4 * (1 - a / b) := by field_simp
  linarith

end

end GelfondSarnak.Morphic
