import GelfondSarnak.Morphic.RawLowerPieces
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# (d:raw-lower): the raw lower bound

Paper, proof of Proposition d:projected-flatness, (d:raw-lower):
"On multiples of `d` its summand, before the divisor weight, is
`d⁻¹ E_{Hc/d}[(J_d w_d) conj(J_d A°) S^h((J_d w_d) J_d A°)]`. Here `J_d w_d = w_d`. Equation
(d:projected-multiplicativity) replaces `J_d A°` by `a(d) A°` except on `(n(n+h), d) > 1`, of
mass `≤ 2∑_{p∣d} 1/p ≤ 2J/P₀`. Removing the cutoff costs `O(T₀⁻²)` by Chebyshev, since
`k_d = k` on `(n,d) = 1`. Changing the height from `Hc/d` to `c` costs `O(τ−1)`. Hence each
summand is `d⁻¹ A₀^{ω_C(d)} |a(d)|² [⟨S^h A°, A°⟩_{η_c} + O(T₀⁻² + τ−1 + J/P₀)]`. After a common
rotation the real parts are at least `γ/4` …"

This file proves `RawLowerBound` (stated in `FlatnessAssembly.lean`).

* `integral_one_sub_cutoffF_le`: removing the cutoff costs at most `16/T₀²` (Chebyshev);
* `norm_corr_multiple_sub_le`: the coupling on multiples of `d`;
* `norm_corr_height_sub_le`: the change of height;
* `rawLowerBound_holds`: the assembly.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology GelfondSarnak.MorphicInputs
open scoped BigOperators ComplexConjugate

/-! ### Transfer of almost-sure statements -/

theorem ae_comp_multPt {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ} {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop) {d : ℕ} (hd : 1 ≤ d) {ξ ξd : Measure ModelPt}
    (hξ : IsPointLimit M (modelPoint N u t) ξ)
    (hξd : IsPointLimit (fun j => M j / d) (modelPoint N u t) ξd) {P : ModelPt → Prop}
    (h : ∀ᵐ ω ∂ξ, P ω) : ∀ᵐ ω ∂ξd, P (multPt d ω) :=
  ae_of_ae_map (measurable_multPt d).aemeasurable
    (ae_mono (map_multPt_le hM hd hξ hξd) (Measure.ae_smul_measure h _))

theorem ae_comp_iterate {ξ : Measure ModelPt} (hS : MeasurePreserving modelShift ξ ξ) (k : ℕ)
    {P : ModelPt → Prop} (h : ∀ᵐ ω ∂ξ, P ω) : ∀ᵐ ω ∂ξ, P (modelShift^[k] ω) :=
  (hS.iterate k).quasiMeasurePreserving.ae h

/-! ### Removing the cutoff -/

theorem abs_coreCountF_le (B : ℝ) (d : ℕ) (ω : ModelPt) :
    |coreCountF B d ω| ≤ 2 * ((coreBand B).filter (fun p => ¬ p ∣ d)).card := by
  unfold coreCountF
  calc |∑ p ∈ (coreBand B).filter (fun p => ¬ p ∣ d), divF p ω|
      ≤ ∑ p ∈ (coreBand B).filter (fun p => ¬ p ∣ d), |divF p ω| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ (coreBand B).filter (fun p => ¬ p ∣ d), (2 : ℝ) :=
        Finset.sum_le_sum fun p _ => abs_divF_le p ω
    _ = 2 * ((coreBand B).filter (fun p => ¬ p ∣ d)).card := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

theorem cutoffF_trapezoid_mem (T B : ℝ) (d : ℕ) (ω : ModelPt) :
    0 ≤ cutoffF (trapezoid T) B d ω ∧ cutoffF (trapezoid T) B d ω ≤ 1 :=
  trapezoid_mem _ _

theorem integrable_one_sub_cutoffF {ξ : Measure ModelPt} [IsFiniteMeasure ξ] (T B : ℝ) (d : ℕ) :
    Integrable (fun ω => 1 - cutoffF (trapezoid T) B d ω) ξ :=
  Integrable.of_bound
    ((continuous_const.sub (continuous_cutoffF (continuous_trapezoid T) B d)).aestronglyMeasurable)
    1 (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_le]
      have := cutoffF_trapezoid_mem T B d ω
      constructor <;> linarith [this.1, this.2])

theorem integrable_one_sub_cutoffF' {ξ : Measure ModelPt} [IsFiniteMeasure ξ]
    {w : ModelPt → ℝ} (hw : Continuous w) (hw01 : ∀ ω, 0 ≤ w ω ∧ w ω ≤ 1) :
    Integrable (fun ω => 1 - w ω) ξ :=
  Integrable.of_bound ((continuous_const.sub hw).aestronglyMeasurable) 1
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(hw01 ω).1, (hw01 ω).2])

/-- (d:raw-lower), removing the cutoff: `E[1 − w_d] ≤ 16/T₀²` by Chebyshev, provided the
core primes of `d` carry mass at most `T₀²/16`. -/
theorem integral_one_sub_cutoffF_le {M : ℕ → ℕ} {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ}
    (hM : Tendsto M atTop atTop) {ξ : Measure ModelPt} (hξ : IsPointLimit M (modelPoint N u t) ξ)
    (B : ℝ) (d : ℕ) {T : ℝ} (hT : 0 < T)
    (hΔ : ∑ p ∈ (coreBand B).filter (fun p => p ∣ d), (1 : ℝ) / p ≤ T ^ 2 / 16) :
    ∫ ω, (1 - cutoffF (trapezoid T) B d ω) ∂ξ ≤ 16 / T ^ 2 := by
  haveI := hξ.1
  set P := (coreBand B).filter (fun p => ¬ p ∣ d) with hP
  set v := coreMass B with hv
  set m := ∑ p ∈ P, (1 : ℝ) / p with hm
  set Δ := ∑ p ∈ (coreBand B).filter (fun p => p ∣ d), (1 : ℝ) / p with hΔdef
  have hvm : v = Δ + m := by
    rw [hv, coreMass, hΔdef, hm, hP, Finset.sum_filter_add_sum_filter_not]
  have hΔ0 : 0 ≤ Δ := Finset.sum_nonneg fun p _ => by positivity
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun p _ => by positivity
  have hT2 : 0 < 16 / T ^ 2 := by positivity
  rcases (show 0 ≤ v by linarith).eq_or_lt with hv0 | hvpos
  · -- empty core: the cutoff is identically one
    have h1 : ∀ ω, cutoffF (trapezoid T) B d ω = 1 := fun ω => by
      unfold cutoffF
      rw [← hv, ← hv0, Real.sqrt_zero, div_zero]
      exact trapezoid_eq_one hT (by rw [abs_zero]; positivity)
    simp only [h1, sub_self, integral_zero]
    exact hT2.le
  · set s := T * Real.sqrt v / 4 with hs
    have hsv : Real.sqrt v > 0 := Real.sqrt_pos.mpr hvpos
    have hs0 : 0 < s := by positivity
    have hs2 : s ^ 2 = T ^ 2 / 16 * v := by
      rw [hs, div_pow, mul_pow, Real.sq_sqrt hvpos.le]; ring
    have hΔs : Δ ≤ s := by
      have h1 : Δ ^ 2 ≤ s ^ 2 := by
        rw [hs2]
        calc Δ ^ 2 = Δ * Δ := sq Δ
          _ ≤ T ^ 2 / 16 * v := mul_le_mul hΔ (by linarith) hΔ0 (by positivity)
      by_contra h
      push Not at h
      nlinarith
    set f := coreCountF B d with hf
    set S := {ω : ModelPt | s ≤ |f ω - m|} with hS
    have hSm : MeasurableSet S :=
      (isClosed_le continuous_const
        (((continuous_coreCountF B d).sub continuous_const).abs)).measurableSet
    have hpt : ∀ ω, 1 - cutoffF (trapezoid T) B d ω ≤ S.indicator 1 ω := by
      intro ω
      have hw := cutoffF_trapezoid_mem T B d ω
      by_cases hω : ω ∈ S
      · rw [Set.indicator_of_mem hω, Pi.one_apply]; linarith
      · rw [Set.indicator_of_notMem hω]
        have hlt : |f ω - m| < s := by
          simp only [hS, Set.mem_setOf_eq, not_le] at hω; exact hω
        have hfv : |f ω - v| < 2 * s := by
          calc |f ω - v| = |(f ω - m) - Δ| := by rw [hvm]; ring_nf
            _ ≤ |f ω - m| + |Δ| := abs_sub _ _
            _ < s + s := by rw [abs_of_nonneg hΔ0]; linarith
            _ = 2 * s := by ring
        have hx : |(coreCountF B d ω - coreMass B) / Real.sqrt (coreMass B)| ≤ T / 2 := by
          rw [← hv, ← hf, abs_div, abs_of_pos hsv, div_le_iff₀ hsv]
          have : 2 * s = T / 2 * Real.sqrt v := by rw [hs]; ring
          linarith
        have h1 : cutoffF (trapezoid T) B d ω = 1 := trapezoid_eq_one hT hx
        rw [h1]; norm_num
    have hint2 : Integrable (S.indicator (1 : ModelPt → ℝ)) ξ :=
      (integrable_const (1 : ℝ)).indicator hSm
    have hcheb := measure_abs_sub_ge_le (ξ := ξ) (continuous_coreCountF B d)
      (abs_coreCountF_le B d) (m := m)
      (integral_sum_divF hM hξ P fun p hp => (Finset.mem_filter.mp
        (Finset.mem_filter.mp hp).1).2.1)
      (integral_sum_divF_sq_le hM hξ P fun p hp => (Finset.mem_filter.mp
        (Finset.mem_filter.mp hp).1).2.1) hs0
    calc ∫ ω, (1 - cutoffF (trapezoid T) B d ω) ∂ξ ≤ ∫ ω, S.indicator 1 ω ∂ξ :=
          integral_mono (integrable_one_sub_cutoffF T B d) hint2 hpt
      _ = (ξ S).toReal := by rw [integral_indicator_one hSm]; rfl
      _ ≤ m / s ^ 2 := hcheb
      _ ≤ 16 / T ^ 2 := by
          rw [hs2, div_le_div_iff₀ (by positivity) (by positivity)]
          have : m ≤ v := by linarith
          have : m * T ^ 2 ≤ v * T ^ 2 := mul_le_mul_of_nonneg_right this (by positivity)
          nlinarith

/-! ### The coupling on multiples of `d` -/

theorem norm_wterm_le {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) {x y : ℂ}
    (hx : ‖x‖ ≤ 2) (hy : ‖y‖ ≤ 2) : ‖(a : ℂ) * conj x * ((b : ℂ) * y)‖ ≤ 4 := by
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_conj,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha.1, abs_of_nonneg hb.1]
  calc a * ‖x‖ * (b * ‖y‖) ≤ 1 * 2 * (1 * 2) :=
        mul_le_mul (mul_le_mul ha.2 hx (norm_nonneg _) zero_le_one)
          (mul_le_mul hb.2 hy (norm_nonneg _) zero_le_one) (mul_nonneg hb.1 (norm_nonneg _))
          (by norm_num)
    _ = 4 := by norm_num

theorem norm_le_of_tendsto_aArr {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ} (hu : ∀ j n, ‖u j n‖ ≤ 1) {d : ℕ}
    {ad : ℂ} (had : Tendsto (fun j => aArr (u j) (t j) d) atTop (𝓝 ad)) : ‖ad‖ ≤ 1 :=
  le_of_tendsto' had.norm fun j => norm_aArr_le (hu j) _ _

theorem integrable_one_sub_copF {ξ : Measure ModelPt} [IsFiniteMeasure ξ] (d : ℕ) :
    Integrable (fun ω => 1 - copF d ω) ξ :=
  Integrable.of_bound ((continuous_const.sub (continuous_copF d)).aestronglyMeasurable) 3
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]
      have h := (Complex.abs_re_le_norm _).trans (norm_resFun_le d (copIndicator d) ω)
      calc |1 - copF d ω| ≤ |1| + |copF d ω| := abs_sub _ _
        _ ≤ 1 + 2 := by rw [abs_one]; exact add_le_add le_rfl h
        _ = 3 := by norm_num)

/-- (d:raw-lower), the coupling: on multiples of `d`, the summand (times `d`) is
`|a(d)|² E_{Hc/d}[conj(A°) S^h A°]` up to `16 ∑_{p∣d} 1/p` (the non-coprime part) and
`8 E[1 − w_d]` (the cutoff). -/
theorem norm_corr_multiple_sub_le {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ} {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop) {d : ℕ} (hd : 1 ≤ d) {ξ ξd : Measure ModelPt}
    (hξ : IsPointLimit M (modelPoint N u t) ξ)
    (hξd : IsPointLimit (fun j => M j / d) (modelPoint N u t) ξd)
    (hS : MeasurePreserving modelShift ξ ξ) (hSd : MeasurePreserving modelShift ξd ξd)
    (hA : MemLp modelA 2 ξ) (hAd : MemLp modelA 2 ξd)
    (hu : ∀ j n, ‖u j n‖ ≤ 1) (hmult : ∀ j, CoprimeMultiplicative (u j)) {ad : ℂ}
    (had : Tendsto (fun j => aArr (u j) (t j) d) atTop (𝓝 ad))
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hφ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (B : ℝ) (k : ℕ) :
    ‖(d : ℂ) * ∫ ω, graphTerm (fun ω => divF d ω * cutoffF φ B d ω) (cutoffF φ B d) (k * d)
        (fun ω => conj (projCoordFun ξ hS hA ω)) (projCoordFun ξ hS hA) ω ∂ξ -
      ((‖ad‖ ^ 2 : ℝ) : ℂ) * ∫ ω, conj (projCoordFun ξd hSd hAd ω) *
        projCoordFun ξd hSd hAd (modelShift^[k] ω) ∂ξd‖ ≤
      16 * ∑ p ∈ d.primeFactors, (1 : ℝ) / p +
        ‖ad‖ ^ 2 * (8 * ∫ ω, (1 - cutoffF φ B d ω) ∂ξd) := by
  haveI := hξ.1
  haveI := hξd.1
  have hMd := tendsto_div_const_of_tendsto hM hd
  have hMd1 : ∀ᶠ j in atTop, 1 ≤ M j / d := hMd.eventually_ge_atTop 1
  set A := projCoordFun ξ hS hA with hAdef
  set Ad := projCoordFun ξd hSd hAd with hAddef
  set w := cutoffF φ B d with hw
  have hAmeas : Measurable A := (Lp.stronglyMeasurable _).measurable
  have hAdmeas : Measurable Ad := (Lp.stronglyMeasurable _).measurable
  have hwc : Continuous w := continuous_cutoffF hφ B d
  have hw01 : ∀ ω, 0 ≤ w ω ∧ w ω ≤ 1 := fun ω => hφ01 _
  have hSkm : ∀ m : ℕ, Measurable (modelShift^[m]) := fun m =>
    continuous_modelShift.measurable.iterate m
  have hconj : Measurable (fun z : ℂ => conj z) := Complex.continuous_conj.measurable
  have hofR : Measurable (fun x : ℝ => (x : ℂ)) := Complex.measurable_ofReal
  have had1 : ‖ad‖ ≤ 1 := norm_le_of_tendsto_aArr hu had
  have had2 : ‖ad‖ ^ 2 ≤ 1 := by
    have := norm_nonneg ad
    nlinarith
  -- step 1: restriction to multiples of `d`
  set g : ModelPt → ℂ := fun ω => (w ω : ℂ) * conj (A ω) *
    ((w (modelShift^[k * d] ω) : ℂ) * A (modelShift^[k * d] ω)) with hg
  have hgm : Measurable g :=
    ((hofR.comp hwc.measurable).mul (hconj.comp hAmeas)).mul
      ((hofR.comp (hwc.measurable.comp (hSkm _))).mul (hAmeas.comp (hSkm _)))
  have hgraph : (fun ω => graphTerm (fun ω => divF d ω * w ω) w (k * d)
      (fun ω => conj (A ω)) A ω) = fun ω => (divF d ω : ℂ) * g ω := by
    funext ω
    simp only [graphTerm, hg]
    push_cast
    ring
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have h1 : (d : ℂ) * ∫ ω, graphTerm (fun ω => divF d ω * w ω) w (k * d)
      (fun ω => conj (A ω)) A ω ∂ξ = ∫ ω, g (multPt d ω) ∂ξd := by
    rw [hgraph, integral_divF_mul_eq hM hd hξ hξd hgm.aestronglyMeasurable, ← mul_assoc,
      mul_inv_cancel₀ hd0, one_mul]
  set Y : ModelPt → ℂ := fun ω => g (multPt d ω) with hY
  set Z : ModelPt → ℂ := fun ω => (w ω : ℂ) * conj (Ad ω) *
    ((w (modelShift^[k] ω) : ℂ) * Ad (modelShift^[k] ω)) with hZ
  set X : ModelPt → ℂ := fun ω => conj (Ad ω) * Ad (modelShift^[k] ω) with hX
  have hYm : Measurable Y := hgm.comp (measurable_multPt d)
  have hZm : Measurable Z :=
    ((hofR.comp hwc.measurable).mul (hconj.comp hAdmeas)).mul
      ((hofR.comp (hwc.measurable.comp (hSkm _))).mul (hAdmeas.comp (hSkm _)))
  have hXm : Measurable X := (hconj.comp hAdmeas).mul (hAdmeas.comp (hSkm _))
  have hYeq : ∀ ω, Y ω = (w (multPt d ω) : ℂ) * conj (A (multPt d ω)) *
      ((w (multPt d (modelShift^[k] ω)) : ℂ) * A (multPt d (modelShift^[k] ω))) := by
    intro ω
    simp only [hY, hg, modelShift_iterate_mul_multPt hd k ω]
  -- almost-sure facts on `ξd`
  have e1 : ∀ᵐ ω ∂ξd, w (multPt d ω) = w ω := ae_cutoffF_multPt hd hξd hMd1 hφ B
  have e1k : ∀ᵐ ω ∂ξd, w (multPt d (modelShift^[k] ω)) = w (modelShift^[k] ω) :=
    ae_comp_iterate hSd k e1
  have e2 : ∀ᵐ ω ∂ξd, copF d ω = 1 → A (multPt d ω) = ad * Ad ω :=
    ae_projMult hM hd hξ hξd hS hSd hA hAd hu hmult had
  have e2k : ∀ᵐ ω ∂ξd, copF d (modelShift^[k] ω) = 1 →
      A (multPt d (modelShift^[k] ω)) = ad * Ad (modelShift^[k] ω) :=
    ae_comp_iterate hSd k e2
  have e3 : ∀ᵐ ω ∂ξd, copF d ω = 0 ∨ copF d ω = 1 := ae_copF_mem hd hξd hMd1
  have e3k : ∀ᵐ ω ∂ξd, copF d (modelShift^[k] ω) = 0 ∨ copF d (modelShift^[k] ω) = 1 :=
    ae_comp_iterate hSd k e3
  have e4 : ∀ᵐ ω ∂ξd, ‖A (multPt d ω)‖ ≤ 2 :=
    ae_comp_multPt hM hd hξ hξd (ae_norm_projCoord_le hS hA)
  have e4k : ∀ᵐ ω ∂ξd, ‖A (multPt d (modelShift^[k] ω))‖ ≤ 2 := ae_comp_iterate hSd k e4
  have e5 : ∀ᵐ ω ∂ξd, ‖Ad ω‖ ≤ 2 := ae_norm_projCoord_le hSd hAd
  have e5k : ∀ᵐ ω ∂ξd, ‖Ad (modelShift^[k] ω)‖ ≤ 2 := ae_comp_iterate hSd k e5
  have hYb : ∀ᵐ ω ∂ξd, ‖Y ω‖ ≤ 4 := by
    filter_upwards [e4, e4k] with ω h4 h4k
    rw [hYeq]
    exact norm_wterm_le (hw01 _) (hw01 _) h4 h4k
  have hZb : ∀ᵐ ω ∂ξd, ‖Z ω‖ ≤ 4 := by
    filter_upwards [e5, e5k] with ω h5 h5k
    exact norm_wterm_le (hw01 _) (hw01 _) h5 h5k
  have hXb : ∀ᵐ ω ∂ξd, ‖X ω‖ ≤ 4 := by
    filter_upwards [e5, e5k] with ω h5 h5k
    have := norm_wterm_le (a := 1) (b := 1) (by norm_num) (by norm_num) h5 h5k
    simpa [hX] using this
  have hYi : Integrable Y ξd := Integrable.of_bound hYm.aestronglyMeasurable 4 hYb
  have hZi : Integrable Z ξd := Integrable.of_bound hZm.aestronglyMeasurable 4 hZb
  have hXi : Integrable X ξd := Integrable.of_bound hXm.aestronglyMeasurable 4 hXb
  -- step 2: the non-coprime part
  set c : ModelPt → ℝ := fun ω => 1 - copF d ω with hc
  have hci : Integrable c ξd := integrable_one_sub_copF d
  have hcki : Integrable (fun ω => c (modelShift^[k] ω)) ξd :=
    (hSd.iterate k).integrable_comp_of_integrable hci
  set r : ℂ := ((‖ad‖ ^ 2 : ℝ) : ℂ) with hr
  have hrn : ‖r‖ = ‖ad‖ ^ 2 := by
    rw [hr, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hr1 : ‖r‖ ≤ 1 := by rw [hrn]; exact had2
  have hc01 : ∀ x : ℝ, x = 0 ∨ x = 1 → 0 ≤ 1 - x := by
    rintro x (h | h) <;> rw [h] <;> norm_num
  have hYZ : ∀ᵐ ω ∂ξd, ‖Y ω - r * Z ω‖ ≤ 8 * (c ω + c (modelShift^[k] ω)) := by
    filter_upwards [e1, e1k, e2, e2k, e3, e3k, e4, e4k, e5, e5k] with ω h1 h1k h2 h2k h3 h3k
      h4 h4k h5 h5k
    have hc0 : 0 ≤ c ω := hc01 _ h3
    have hck0 : 0 ≤ c (modelShift^[k] ω) := hc01 _ h3k
    by_cases hcop : copF d ω = 1 ∧ copF d (modelShift^[k] ω) = 1
    · have heq : Y ω = r * Z ω := by
        rw [hYeq, h1, h1k, h2 hcop.1, h2k hcop.2, hr]
        simp only [hZ]
        rw [map_mul]
        have hn : ((‖ad‖ ^ 2 : ℝ) : ℂ) = conj ad * ad := by
          rw [Complex.conj_mul']; push_cast; ring
        rw [hn]
        ring
      rw [heq, sub_self, norm_zero]
      exact mul_nonneg (by norm_num) (add_nonneg hc0 hck0)
    · have h8 : 1 ≤ c ω + c (modelShift^[k] ω) := by
        rcases not_and_or.mp hcop with h | h
        · have : copF d ω = 0 := h3.resolve_right h
          have : c ω = 1 := by simp only [hc, this, sub_zero]
          linarith
        · have : copF d (modelShift^[k] ω) = 0 := h3k.resolve_right h
          have : c (modelShift^[k] ω) = 1 := by simp only [hc, this, sub_zero]
          linarith
      have hY4 : ‖Y ω‖ ≤ 4 := by
        rw [hYeq]; exact norm_wterm_le (hw01 _) (hw01 _) h4 h4k
      have hZ4 : ‖r * Z ω‖ ≤ 4 := by
        rw [norm_mul]
        calc ‖r‖ * ‖Z ω‖ ≤ 1 * 4 :=
              mul_le_mul hr1 (norm_wterm_le (hw01 _) (hw01 _) h5 h5k) (norm_nonneg _)
                zero_le_one
          _ = 4 := one_mul 4
      calc ‖Y ω - r * Z ω‖ ≤ ‖Y ω‖ + ‖r * Z ω‖ := norm_sub_le _ _
        _ ≤ 4 + 4 := add_le_add hY4 hZ4
        _ ≤ 8 * (c ω + c (modelShift^[k] ω)) := by linarith
  have hstep2 : ‖(∫ ω, Y ω ∂ξd) - r * ∫ ω, Z ω ∂ξd‖ ≤
      16 * ∑ p ∈ d.primeFactors, (1 : ℝ) / p := by
    rw [← integral_const_mul, ← integral_sub hYi (hZi.const_mul _)]
    calc ‖∫ ω, (Y ω - r * Z ω) ∂ξd‖ ≤ ∫ ω, 8 * (c ω + c (modelShift^[k] ω)) ∂ξd :=
          norm_integral_le_of_norm_le ((hci.add hcki).const_mul 8) hYZ
      _ = 8 * ((∫ ω, c ω ∂ξd) + ∫ ω, c (modelShift^[k] ω) ∂ξd) := by
          rw [integral_const_mul, integral_add hci hcki]
      _ = 16 * ∫ ω, c ω ∂ξd := by
          rw [integral_comp_iterate_eq hSd k hci.aestronglyMeasurable]; ring
      _ ≤ 16 * ∑ p ∈ d.primeFactors, (1 : ℝ) / p :=
          mul_le_mul_of_nonneg_left (integral_one_sub_copF_le hM hd hξd) (by norm_num)
  -- step 3: removing the cutoff from the coupled term
  have hwi : Integrable (fun ω => 1 - w ω) ξd := integrable_one_sub_cutoffF' hwc hw01
  have hwki : Integrable (fun ω => 1 - w (modelShift^[k] ω)) ξd :=
    (hSd.iterate k).integrable_comp_of_integrable hwi
  have hZX : ∀ᵐ ω ∂ξd, ‖Z ω - X ω‖ ≤ 4 * ((1 - w ω) + (1 - w (modelShift^[k] ω))) := by
    filter_upwards [e5, e5k] with ω h5 h5k
    have heq : Z ω - X ω = ((w ω * w (modelShift^[k] ω) - 1 : ℝ) : ℂ) *
        (conj (Ad ω) * Ad (modelShift^[k] ω)) := by
      simp only [hZ, hX]; push_cast; ring
    have hw1 := hw01 ω
    have hw2 := hw01 (modelShift^[k] ω)
    have hww : |w ω * w (modelShift^[k] ω) - 1| ≤ (1 - w ω) + (1 - w (modelShift^[k] ω)) := by
      rw [abs_le]; constructor <;> nlinarith
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_conj]
    calc |w ω * w (modelShift^[k] ω) - 1| * (‖Ad ω‖ * ‖Ad (modelShift^[k] ω)‖)
        ≤ ((1 - w ω) + (1 - w (modelShift^[k] ω))) * (2 * 2) :=
          mul_le_mul hww (mul_le_mul h5 h5k (norm_nonneg _) (by norm_num))
            (by positivity) (by linarith)
      _ = 4 * ((1 - w ω) + (1 - w (modelShift^[k] ω))) := by ring
  have hstep3 : ‖(∫ ω, Z ω ∂ξd) - ∫ ω, X ω ∂ξd‖ ≤ 8 * ∫ ω, (1 - w ω) ∂ξd := by
    rw [← integral_sub hZi hXi]
    calc ‖∫ ω, (Z ω - X ω) ∂ξd‖
        ≤ ∫ ω, 4 * ((1 - w ω) + (1 - w (modelShift^[k] ω))) ∂ξd :=
          norm_integral_le_of_norm_le ((hwi.add hwki).const_mul 4) hZX
      _ = 4 * ((∫ ω, (1 - w ω) ∂ξd) + ∫ ω, (1 - w (modelShift^[k] ω)) ∂ξd) := by
          rw [integral_const_mul, integral_add hwi hwki]
      _ = 8 * ∫ ω, (1 - w ω) ∂ξd := by
          rw [integral_comp_iterate_eq hSd k (f := fun ω => 1 - w ω) hwi.aestronglyMeasurable]
          ring
  rw [h1]
  calc ‖(∫ ω, Y ω ∂ξd) - r * ∫ ω, X ω ∂ξd‖
      = ‖((∫ ω, Y ω ∂ξd) - r * ∫ ω, Z ω ∂ξd) + r * ((∫ ω, Z ω ∂ξd) - ∫ ω, X ω ∂ξd)‖ := by
        ring_nf
    _ ≤ ‖(∫ ω, Y ω ∂ξd) - r * ∫ ω, Z ω ∂ξd‖ + ‖r‖ * ‖(∫ ω, Z ω ∂ξd) - ∫ ω, X ω ∂ξd‖ :=
        (norm_add_le _ _).trans (by rw [norm_mul])
    _ ≤ 16 * ∑ p ∈ d.primeFactors, (1 : ℝ) / p + ‖ad‖ ^ 2 * (8 * ∫ ω, (1 - w ω) ∂ξd) := by
        rw [hrn]
        exact add_le_add hstep2 (mul_le_mul_of_nonneg_left hstep3 (sq_nonneg _))

/-! ### The change of height -/

theorem integrable_corr {ξ : Measure ModelPt} [IsFiniteMeasure ξ]
    (hS : MeasurePreserving modelShift ξ ξ) (hA : MemLp modelA 2 ξ) (k : ℕ) :
    Integrable (fun ω => conj (projCoordFun ξ hS hA ω) *
      projCoordFun ξ hS hA (modelShift^[k] ω)) ξ ∧
    ∀ᵐ ω ∂ξ, ‖conj (projCoordFun ξ hS hA ω) * projCoordFun ξ hS hA (modelShift^[k] ω)‖ ≤ 4 := by
  have hAm : Measurable (projCoordFun ξ hS hA) := (Lp.stronglyMeasurable _).measurable
  have e5 : ∀ᵐ ω ∂ξ, ‖projCoordFun ξ hS hA ω‖ ≤ 2 := ae_norm_projCoord_le hS hA
  have e5k : ∀ᵐ ω ∂ξ, ‖projCoordFun ξ hS hA (modelShift^[k] ω)‖ ≤ 2 :=
    ae_comp_iterate hS k e5
  have hb : ∀ᵐ ω ∂ξ, ‖conj (projCoordFun ξ hS hA ω) *
      projCoordFun ξ hS hA (modelShift^[k] ω)‖ ≤ 4 := by
    filter_upwards [e5, e5k] with ω h5 h5k
    have := norm_wterm_le (a := 1) (b := 1) (by norm_num) (by norm_num) h5 h5k
    simpa using this
  refine ⟨Integrable.of_bound ?_ 4 hb, hb⟩
  exact ((Complex.continuous_conj.measurable.comp hAm).mul
    (hAm.comp (continuous_modelShift.measurable.iterate k))).aestronglyMeasurable

/-- (d:raw-lower), the change of height: the correlations of the normalized restrictions to
heights `a ≤ b` differ by at most `8 (1 − ξ(x ≤ a)/ξ(x ≤ b))`. -/
theorem norm_corr_height_sub_le {ξ : Measure ModelPt} [IsProbabilityMeasure ξ]
    (hS : MeasurePreserving modelShift ξ ξ) (hA : MemLp modelA 2 ξ) {a b : ℝ} (hab : a ≤ b)
    (ha : 0 < ξ.real (Prod.fst ⁻¹' Set.Iic a))
    (hSa : MeasurePreserving modelShift (normRestrict ξ (Prod.fst ⁻¹' Set.Iic a))
      (normRestrict ξ (Prod.fst ⁻¹' Set.Iic a)))
    (hAa : MemLp modelA 2 (normRestrict ξ (Prod.fst ⁻¹' Set.Iic a)))
    (hSb : MeasurePreserving modelShift (normRestrict ξ (Prod.fst ⁻¹' Set.Iic b))
      (normRestrict ξ (Prod.fst ⁻¹' Set.Iic b)))
    (hAb : MemLp modelA 2 (normRestrict ξ (Prod.fst ⁻¹' Set.Iic b))) (k : ℕ) :
    ‖(∫ ω, conj (projCoordFun _ hSa hAa ω) * projCoordFun _ hSa hAa (modelShift^[k] ω)
        ∂(normRestrict ξ (Prod.fst ⁻¹' Set.Iic a))) -
      ∫ ω, conj (projCoordFun _ hSb hAb ω) * projCoordFun _ hSb hAb (modelShift^[k] ω)
        ∂(normRestrict ξ (Prod.fst ⁻¹' Set.Iic b))‖ ≤
      8 * (1 - ξ.real (Prod.fst ⁻¹' Set.Iic a) / ξ.real (Prod.fst ⁻¹' Set.Iic b)) := by
  have hEa : MeasurableSet (Prod.fst ⁻¹' Set.Iic a : Set ModelPt) :=
    measurable_fst measurableSet_Iic
  have hEb : MeasurableSet (Prod.fst ⁻¹' Set.Iic b : Set ModelPt) :=
    measurable_fst measurableSet_Iic
  have hsub : (Prod.fst ⁻¹' Set.Iic a : Set ModelPt) ⊆ Prod.fst ⁻¹' Set.Iic b :=
    fun ω h => le_trans h hab
  have ha0 : ξ (Prod.fst ⁻¹' Set.Iic a) ≠ 0 := by
    intro h
    rw [measureReal_def, h, ENNReal.toReal_zero] at ha
    exact lt_irrefl _ ha
  have hb0 : ξ (Prod.fst ⁻¹' Set.Iic b) ≠ 0 := fun h => ha0 (measure_mono_null hsub h)
  rw [integral_corr_normRestrict hS hA hEa (modelShift_preimage_height a) ha0 hSa hAa k,
    integral_corr_normRestrict hS hA hEb (modelShift_preimage_height b) hb0 hSb hAb k,
    ENNReal.toReal_inv, ENNReal.toReal_inv]
  obtain ⟨hXi, hXb⟩ := integrable_corr hS hA k
  exact norm_normAvg_sub_le hEa hEb hsub ha hXi hXb

/-! ### The rotation -/

theorem re_rot_lower {C z : ℂ} {r ε : ℝ} (hC : C ≠ 0) (hz : ‖z - (r : ℂ) * C‖ ≤ ε) :
    r * ‖C‖ - ε ≤ (conj C / (‖C‖ : ℂ) * z).re := by
  have hn : (‖C‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hC)
  have h1 : conj C / (‖C‖ : ℂ) * ((r : ℂ) * C) = ((r * ‖C‖ : ℝ) : ℂ) := by
    have : conj C * C = (‖C‖ : ℂ) ^ 2 := Complex.conj_mul' C
    field_simp
    push_cast
    linear_combination (r : ℂ) * this
  have hθ : ‖conj C / (‖C‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      div_self (norm_ne_zero_iff.mpr hC)]
  have h2 : conj C / (‖C‖ : ℂ) * z =
      conj C / (‖C‖ : ℂ) * ((r : ℂ) * C) + conj C / (‖C‖ : ℂ) * (z - (r : ℂ) * C) := by ring
  rw [h2, Complex.add_re, h1, Complex.ofReal_re]
  have h3 : -‖conj C / (‖C‖ : ℂ) * (z - (r : ℂ) * C)‖ ≤
      (conj C / (‖C‖ : ℂ) * (z - (r : ℂ) * C)).re :=
    neg_le_of_abs_le (Complex.abs_re_le_norm _)
  rw [norm_mul, hθ, one_mul] at h3
  linarith

theorem norm_rot {C : ℂ} (hC : C ≠ 0) : ‖conj C / (‖C‖ : ℂ)‖ = 1 := by
  rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_norm,
    div_self (norm_ne_zero_iff.mpr hC)]

/-! ### The prime factors of `d` are large -/

theorem oaiEps_pos : 0 < oaiEps := by unfold oaiEps; norm_num

theorem one_sub_oaiEps_pos : 0 < 1 - oaiEps := by unfold oaiEps; norm_num

theorem oaiEta_le_oaiEps : oaiEta ≤ oaiEps := by unfold oaiEta oaiEps; norm_num

theorem oaiP0_lt_of_mem_bandSet {B : ℝ} (hB : 1 ≤ B) {p : ℕ} (hp : p ∈ bandSet B) :
    oaiP0 B < p := by
  have hlog : B ^ (1 - oaiEps) < Real.log p ∧ p.Prime := by
    rcases Finset.mem_union.mp hp with h | h
    · obtain ⟨-, hpr, h1, -⟩ := Finset.mem_filter.mp h
      refine ⟨lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hB ?_) h1, hpr⟩
      linarith [oaiEta_le_oaiEps]
    · obtain ⟨-, hpr, h1, -⟩ := Finset.mem_filter.mp h
      exact ⟨h1, hpr⟩
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hlog.2.pos
  unfold oaiP0
  calc Real.exp (B ^ (1 - oaiEps)) < Real.exp (Real.log p) := Real.exp_lt_exp.mpr hlog.1
    _ = p := Real.exp_log hp0

/-- `∑_{p∣d} 1/p ≤ J/P₀` for an admissible `d`, with `J ≤ C₀ log B + 1`. -/
theorem sum_inv_primeFactors_le {B C₀ : ℝ} (hB : 1 ≤ B) {d : ℕ}
    (hS : ∀ p ∈ d.primeFactors, p ∈ bandSet B)
    (hJ : (d.primeFactors.card : ℤ) ≤ ⌈C₀ * Real.log B⌉) :
    ∑ p ∈ d.primeFactors, (1 : ℝ) / p ≤ (C₀ * Real.log B + 1) / oaiP0 B := by
  have hP0 : 0 < oaiP0 B := Real.exp_pos _
  have hcard : (d.primeFactors.card : ℝ) ≤ C₀ * Real.log B + 1 := by
    have h1 : ((d.primeFactors.card : ℤ) : ℝ) ≤ (⌈C₀ * Real.log B⌉ : ℝ) := by exact_mod_cast hJ
    have h2 := Int.ceil_lt_add_one (C₀ * Real.log B)
    push_cast at h1
    linarith
  calc ∑ p ∈ d.primeFactors, (1 : ℝ) / p ≤ ∑ p ∈ d.primeFactors, (1 : ℝ) / oaiP0 B :=
        Finset.sum_le_sum fun p hp =>
          one_div_le_one_div_of_le hP0 (oaiP0_lt_of_mem_bandSet hB (hS p hp)).le
    _ = d.primeFactors.card / oaiP0 B := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (C₀ * Real.log B + 1) / oaiP0 B := div_le_div_of_nonneg_right hcard hP0.le

theorem sum_inv_core_dvd_le (B : ℝ) {d : ℕ} (hd : d ≠ 0) :
    ∑ p ∈ (coreBand B).filter (fun p => p ∣ d), (1 : ℝ) / p ≤
      ∑ p ∈ d.primeFactors, (1 : ℝ) / p := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p _ _ => by positivity)
  obtain ⟨hpC, hpd⟩ := Finset.mem_filter.mp hp
  exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hpC).2.1, hpd, hd⟩

/-- `(C₀ log B + 1)/P₀ → 0`. -/
theorem tendsto_logBound_div_P0 {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    Tendsto (fun B => (C₀ * Real.log B + 1) / oaiP0 B) atTop (𝓝 0) := by
  set e := 1 - oaiEps with he
  have he0 : 0 < e := one_sub_oaiEps_pos
  have hy : Tendsto (fun B : ℝ => B ^ e) atTop atTop := tendsto_rpow_atTop he0
  have h1 : Tendsto (fun y : ℝ => y * Real.exp (-y)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 : Tendsto (fun y : ℝ => Real.exp (-y)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  have hg : Tendsto (fun B : ℝ => C₀ / e * (B ^ e * Real.exp (-B ^ e)) + Real.exp (-B ^ e))
      atTop (𝓝 0) := by
    have := ((h1.comp hy).const_mul (C₀ / e)).add (h2.comp hy)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with B hB
    have := Real.log_nonneg hB
    exact div_nonneg (by positivity) (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop 1] with B hB
    have hlog : Real.log B ≤ B ^ e / e := Real.log_le_rpow_div (by linarith) he0
    have hP : oaiP0 B = Real.exp (B ^ e) := rfl
    rw [hP, div_eq_mul_inv, ← Real.exp_neg]
    have hx : 0 < Real.exp (-B ^ e) := Real.exp_pos _
    have : C₀ * Real.log B + 1 ≤ C₀ / e * B ^ e + 1 := by
      have := mul_le_mul_of_nonneg_left hlog hC₀
      have e1 : C₀ * (B ^ e / e) = C₀ / e * B ^ e := by ring
      linarith
    calc (C₀ * Real.log B + 1) * Real.exp (-B ^ e) ≤ (C₀ / e * B ^ e + 1) * Real.exp (-B ^ e) :=
          mul_le_mul_of_nonneg_right this hx.le
      _ = C₀ / e * (B ^ e * Real.exp (-B ^ e)) + Real.exp (-B ^ e) := by ring

/-! ### Assembly -/

/-- Statement, proved: (d:raw-lower) of the paper, proof of Proposition d:projected-flatness.
"Each summand is `d⁻¹ A₀^{ω_C(d)} |a(d)|² [⟨S^h A°, A°⟩_{η_c} + O(T₀⁻² + τ−1 + J/P₀)]`. After a
common rotation the real parts are at least `γ/4` for large `B₀`, and the weighted sum is at
least `γc₀L₀/(4B₀)`." -/
theorem rawLowerBound_holds : RawLowerBound := by
  intro N u t τ hN hN1 hu hmult hu1 ht hU a ha hs c hc ξ hξ hS hA k hk γ hγ hcorr τ' hτ1 hτ2
    hτγ T₀ hT0 hγT C₀ c₀ hC₀ hc₀
  have hsmall := (tendsto_order.1 (tendsto_logBound_div_P0 (C₀ := C₀) (by linarith))).2
    (min (γ / 128) (T₀ ^ 2 / 16)) (by positivity)
  filter_upwards [hsmall, eventually_ge_atTop 1] with B hB hB1
  intro H D hD hDa hDsum ψ hψ ξ' hξ' hM1 hS' hA'
  obtain ⟨hH1, -, hDd⟩ := hD
  have hNψ : Tendsto (fun j => N (ψ j)) atTop atTop := hN.comp hψ.tendsto_atTop
  have huψ : ∀ j n, ‖u (ψ j) n‖ ≤ 1 := fun j n => hu (ψ j) n
  have hmultψ : ∀ j, CoprimeMultiplicative (u (ψ j)) := fun j => hmult (ψ j)
  have hH0 : 0 < H := by linarith
  have hHc : 0 < H * c := mul_pos hH0 hc
  have hM : Tendsto (fun j => ⌊H * c * N (ψ j)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_natCast_atTop_atTop.comp hNψ).const_mul_atTop hHc)
  haveI := hξ'.1
  have hξc := hξ.comp_subseq_model hψ
  have hξeq : ξ = normRestrict ξ' (Prod.fst ⁻¹' Set.Iic c) :=
    IsPointLimit.heightRestrict_eq hNψ huψ hc (by nlinarith) hξ' hξc
  subst hξeq
  set Corr := ∫ ω, conj (projCoordFun _ hS hA ω) * projCoordFun _ hS hA (modelShift^[k] ω)
    ∂(normRestrict ξ' (Prod.fst ⁻¹' Set.Iic c)) with hCorr
  have hC0 : Corr ≠ 0 := fun h => by
    rw [h, norm_zero] at hcorr; linarith
  have hheight : ∀ s : ℝ, 0 ≤ s → ξ'.real (Prod.fst ⁻¹' Set.Iic s) = min (s / (H * c)) 1 :=
    fun s hs0 => by
      rw [measureReal_def, IsPointLimit.measure_Iic_height hNψ huψ hHc hξ' hM1 hs0,
        ENNReal.toReal_ofReal (le_min (by positivity) zero_le_one)]
  have hEc : ξ'.real (Prod.fst ⁻¹' Set.Iic c) = 1 / H := by
    rw [hheight c hc.le, min_eq_left]
    · field_simp
    · rw [div_le_one hHc]; nlinarith
  set θ := conj Corr / (‖Corr‖ : ℂ) with hθ
  have hT2 : 128 / T₀ ^ 2 < γ / 8 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hτ8 : 8 * (τ' - 1) < γ / 8 := by linarith
  have hτ' : 1 - 1 / τ' ≤ τ' - 1 := by
    have hτpos : 0 < τ' := by linarith
    have e : τ' - 1 - (1 - 1 / τ') = (τ' - 1) ^ 2 / τ' := by field_simp; try ring
    have : 0 ≤ (τ' - 1) ^ 2 / τ' := by positivity
    linarith
  have key : ∀ d ∈ D, γ / 4 * (oaiA ^ omegaCore B d / d) ≤
      (θ * (((oaiA ^ omegaCore B d : ℝ) : ℂ) *
        ∫ ω, graphTerm (fun ω => divF d ω * cutoffF (trapezoid T₀) B d ω)
          (cutoffF (trapezoid T₀) B d) (k * d) (fun ω => conj (projCoordFun ξ' hS' hA' ω))
          (projCoordFun ξ' hS' hA') ω ∂ξ')).re := by
    intro d hdD
    obtain ⟨-, hpS, hd1, hHd, hdτ, hJ⟩ := hDd d hdD
    have hd : 1 ≤ d := hd1.le
    have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have hcd : H * c / d ≤ H * c := div_le_self hHc.le (by exact_mod_cast hd)
    have hcd0 : 0 < H * c / d := by positivity
    have hcdc : H * c / d ≤ c := by
      rw [div_le_iff₀ hdpos]; nlinarith
    have hξd0 := hξ'.heightRestrict hNψ huψ hcd0 hcd
    have hfloor : (fun j => ⌊H * c / d * (N (ψ j) : ℝ)⌋₊) =
        fun j => ⌊H * c * N (ψ j)⌋₊ / d := by
      funext j; rw [← Nat.floor_div_natCast]; congr 1; ring
    have hξd : IsPointLimit (fun j => ⌊H * c * N (ψ j)⌋₊ / d)
        (modelPoint (fun j => N (ψ j)) (fun j => u (ψ j)) (fun j => t (ψ j)))
        (normRestrict ξ' (Prod.fst ⁻¹' Set.Iic (H * c / d))) := by
      rw [← hfloor]; exact hξd0
    haveI := hξd.1
    have hSd := measurePreserving_normRestrict hS' (measurable_fst measurableSet_Iic)
      (modelShift_preimage_height (H * c / d))
    have hAd := memLp_modelA_of (normRestrict ξ' (Prod.fst ⁻¹' Set.Iic (H * c / d)))
    have had : Tendsto (fun j => aArr (u (ψ j)) (t (ψ j)) d) atTop (𝓝 (a d)) :=
      (ha d).comp hψ.tendsto_atTop
    have hsumd := sum_inv_primeFactors_le hB1 hpS hJ
    have hlt := hB.le
    have hΔ : ∑ p ∈ (coreBand B).filter (fun p => p ∣ d), (1 : ℝ) / p ≤ T₀ ^ 2 / 16 :=
      (sum_inv_core_dvd_le B (by omega)).trans (hsumd.trans (hlt.trans (min_le_right _ _)))
    have hSig : ∑ p ∈ d.primeFactors, (1 : ℝ) / p ≤ γ / 128 :=
      hsumd.trans (hlt.trans (min_le_left _ _))
    have hcoup := norm_corr_multiple_sub_le hM hd hξ' hξd hS' hSd hA' hAd huψ hmultψ had
      (continuous_trapezoid T₀) (trapezoid_mem T₀) B k
    have hcut := integral_one_sub_cutoffF_le (tendsto_div_const_of_tendsto hM hd) hξd B d hT0 hΔ
    have hEd : ξ'.real (Prod.fst ⁻¹' Set.Iic (H * c / d)) = 1 / d := by
      rw [hheight _ hcd0.le, min_eq_left]
      · field_simp
      · rw [div_le_one hHc]; exact hcd
    have hht := norm_corr_height_sub_le hS' hA' hcdc (by rw [hEd]; positivity) hSd hAd hS hA k
    rw [hEd, hEc] at hht
    have hratio : 1 - 1 / (d : ℝ) / (1 / H) ≤ τ' - 1 := by
      have e : 1 / (d : ℝ) / (1 / H) = H / d := by field_simp
      rw [e]
      have : 1 / τ' ≤ H / d := by
        rw [div_le_div_iff₀ (by linarith) hdpos]; linarith
      linarith
    set Td := ∫ ω, graphTerm (fun ω => divF d ω * cutoffF (trapezoid T₀) B d ω)
          (cutoffF (trapezoid T₀) B d) (k * d) (fun ω => conj (projCoordFun ξ' hS' hA' ω))
          (projCoordFun ξ' hS' hA') ω ∂ξ' with hTd
    set Corrd := ∫ ω, conj (projCoordFun _ hSd hAd ω) * projCoordFun _ hSd hAd (modelShift^[k] ω)
      ∂(normRestrict ξ' (Prod.fst ⁻¹' Set.Iic (H * c / d))) with hCorrd
    set r := ‖a d‖ ^ 2 with hr
    have hr0 : 0 ≤ r := sq_nonneg _
    have hr12 : 1 / 2 ≤ r := hDa d hdD
    have hz : ‖(d : ℂ) * Td - (r : ℂ) * Corr‖ ≤
        16 * (γ / 128) + r * (8 * (16 / T₀ ^ 2) + 8 * (τ' - 1)) := by
      have e : (d : ℂ) * Td - (r : ℂ) * Corr =
          ((d : ℂ) * Td - (r : ℂ) * Corrd) + (r : ℂ) * (Corrd - Corr) := by ring
      rw [e]
      have hrn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
      calc ‖((d : ℂ) * Td - (r : ℂ) * Corrd) + (r : ℂ) * (Corrd - Corr)‖
          ≤ ‖(d : ℂ) * Td - (r : ℂ) * Corrd‖ + r * ‖Corrd - Corr‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, hrn]
        _ ≤ (16 * ∑ p ∈ d.primeFactors, (1 : ℝ) / p +
              r * (8 * ∫ ω, (1 - cutoffF (trapezoid T₀) B d ω)
                ∂(normRestrict ξ' (Prod.fst ⁻¹' Set.Iic (H * c / d))))) +
            r * (8 * (1 - 1 / (d : ℝ) / (1 / H))) :=
            add_le_add hcoup (mul_le_mul_of_nonneg_left hht hr0)
        _ ≤ 16 * (γ / 128) + r * (8 * (16 / T₀ ^ 2) + 8 * (τ' - 1)) := by
            have h1 : 16 * ∑ p ∈ d.primeFactors, (1 : ℝ) / p ≤ 16 * (γ / 128) := by linarith
            have h2 : r * (8 * ∫ ω, (1 - cutoffF (trapezoid T₀) B d ω)
                ∂(normRestrict ξ' (Prod.fst ⁻¹' Set.Iic (H * c / d)))) ≤
                r * (8 * (16 / T₀ ^ 2)) := mul_le_mul_of_nonneg_left (by linarith) hr0
            have h3 : r * (8 * (1 - 1 / (d : ℝ) / (1 / H))) ≤ r * (8 * (τ' - 1)) :=
              mul_le_mul_of_nonneg_left (by linarith) hr0
            nlinarith
    have hrot := re_rot_lower hC0 hz
    have hlow : γ / 4 ≤ (θ * ((d : ℂ) * Td)).re := by
      have h1 : r * γ ≤ r * ‖Corr‖ := mul_le_mul_of_nonneg_left hcorr hr0
      have h2 : 0 ≤ γ - 8 * (16 / T₀ ^ 2) - 8 * (τ' - 1) := by
        have : 8 * (16 / T₀ ^ 2) = 128 / T₀ ^ 2 := by ring
        linarith
      have h3 : 1 / 2 * (γ - 8 * (16 / T₀ ^ 2) - 8 * (τ' - 1)) ≤
          r * (γ - 8 * (16 / T₀ ^ 2) - 8 * (τ' - 1)) := mul_le_mul_of_nonneg_right hr12 h2
      have : 8 * (16 / T₀ ^ 2) = 128 / T₀ ^ 2 := by ring
      nlinarith
    have hA0 : 0 ≤ oaiA ^ omegaCore B d := by unfold oaiA; positivity
    have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    have e : θ * (((oaiA ^ omegaCore B d : ℝ) : ℂ) * Td) =
        ((oaiA ^ omegaCore B d / d : ℝ) : ℂ) * (θ * ((d : ℂ) * Td)) := by
      push_cast
      field_simp
    rw [e, Complex.re_ofReal_mul]
    calc γ / 4 * (oaiA ^ omegaCore B d / d) = oaiA ^ omegaCore B d / d * (γ / 4) := by ring
      _ ≤ oaiA ^ omegaCore B d / d * (θ * ((d : ℂ) * Td)).re :=
          mul_le_mul_of_nonneg_left hlow (by positivity)
  have hθ1 : ‖θ‖ = 1 := norm_rot hC0
  calc γ * c₀ / 4 * (oaiL0 B / B) = γ / 4 * (c₀ * oaiL0 B / B) := by ring
    _ ≤ γ / 4 * ∑ d ∈ D, oaiA ^ omegaCore B d / (d : ℝ) :=
        mul_le_mul_of_nonneg_left hDsum (by positivity)
    _ = ∑ d ∈ D, γ / 4 * (oaiA ^ omegaCore B d / (d : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ ∑ d ∈ D, (θ * (((oaiA ^ omegaCore B d : ℝ) : ℂ) *
        ∫ ω, graphTerm (fun ω => divF d ω * cutoffF (trapezoid T₀) B d ω)
          (cutoffF (trapezoid T₀) B d) (k * d) (fun ω => conj (projCoordFun ξ' hS' hA' ω))
          (projCoordFun ξ' hS' hA') ω ∂ξ')).re := Finset.sum_le_sum key
    _ = (θ * graphSumW ξ' (fun d => divF d) (trapezoid T₀) B k D
          (fun ω => conj (projCoordFun ξ' hS' hA' ω)) (projCoordFun ξ' hS' hA')).re := by
        rw [graphSumW, Finset.mul_sum, Complex.re_sum]
    _ ≤ ‖θ * graphSumW ξ' (fun d => divF d) (trapezoid T₀) B k D
          (fun ω => conj (projCoordFun ξ' hS' hA' ω)) (projCoordFun ξ' hS' hA')‖ :=
        Complex.re_le_norm _
    _ = _ := by rw [norm_mul, hθ1, one_mul]

end

end GelfondSarnak.Morphic
