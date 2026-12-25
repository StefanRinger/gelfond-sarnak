module

public import GelfondSarnak.Fourier.FejerMeasure
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-! # Concentration of the finite Fejér kernel -/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory Complex
open scoped BigOperators ComplexConjugate Interval

namespace GelfondSarnak.Fourier

/-- Paper: a:fejer. -/
theorem fourier_neg_argument (n : ℤ) (x : UnitAddCircle) :
    fourier n (-x) = conj (fourier n x) := by
  rw [fourier_apply, smul_neg]
  exact fourier_neg'

/-- Paper: a:fejer. -/
theorem fejer_kernel_neg (L : ℕ) (x : UnitAddCircle) :
    fejerKernel L (-x) = fejerKernel L x := by
  unfold fejerKernel
  simp_rw [fourier_neg_argument, ← map_sum]
  rw [RCLike.norm_conj]

/-- An exact elementary antiderivative calculation away from zero. -/
theorem interval_integral_inv_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in a..b, (x ^ (2 : ℕ))⁻¹) = a⁻¹ - b⁻¹ := by
  have hzero : (0 : ℝ) ∉ [[a, b]] := by
    rw [uIcc_of_le hab]
    intro h
    exact (not_le_of_gt ha) h.1
  have h := integral_zpow (a := a) (b := b) (n := (-2 : ℤ))
    (Or.inr ⟨by norm_num, hzero⟩)
  norm_num [zpow_neg] at h
  convert h using 1 <;> ring

/-- Paper: a:fejer. The mass on one side of the central arc. -/
theorem integral_fejer_positive_tail {L : ℕ} (hL : 0 < L)
    {δ : ℝ} (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2) :
    (∫ x in δ..(1 / 2 : ℝ), fejerKernel L (x : UnitAddCircle)) ≤
      (δ⁻¹ - 2) / (4 * (L : ℝ)) := by
  have hzero : (0 : ℝ) ∉ [[δ, (1 / 2 : ℝ)]] := by
    rw [uIcc_of_le hhalf]
    intro h
    exact (not_le_of_gt hδ) h.1
  have hint : IntervalIntegrable (fun x : ℝ => (x ^ (2 : ℕ))⁻¹)
      volume δ (1 / 2) := by
    simpa [zpow_neg] using
      (intervalIntegral.intervalIntegrable_zpow (n := (-2 : ℤ)) (Or.inr hzero) :
        IntervalIntegrable (fun x : ℝ => x ^ (-2 : ℤ)) volume δ (1 / 2))
  have hcont : Continuous fun x : ℝ => fejerKernel L (x : UnitAddCircle) :=
    (continuous_fejer_kernel L).comp (AddCircle.continuous_mk' (1 : ℝ))
  calc
    _ ≤ ∫ x in δ..(1 / 2 : ℝ), (4 * (L : ℝ))⁻¹ * (x ^ (2 : ℕ))⁻¹ := by
      apply intervalIntegral.integral_mono_on hhalf (hcont.intervalIntegrable _ _)
        (hint.const_mul _)
      intro x hx
      have hxpos : 0 < x := hδ.trans_le hx.1
      have hn : ‖(x : UnitAddCircle)‖ = x := by
        rw [(AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2
          (by simpa [abs_of_pos hxpos] using hx.2), abs_of_pos hxpos]
      have h := fejer_kernel_le_inv_sq (by omega : 1 ≤ L) (x : UnitAddCircle)
        (by rwa [hn])
      rw [hn] at h
      simpa only [one_div, mul_inv] using h
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, interval_integral_inv_sq hδ hhalf]
      norm_num
      ring

/-- The kernel outside the central closed arc, extended by zero inside it. -/
def fejerTail (L : ℕ) (δ : ℝ) (x : UnitAddCircle) : ℝ :=
  if δ < ‖x‖ then fejerKernel L x else 0

/-- Paper: a:fejer. -/
theorem integrable_fejer_tail (L : ℕ) (δ : ℝ) : Integrable (fejerTail L δ) := by
  have h := (integrable_fejer_kernel L).indicator
    (measurableSet_lt (measurable_const (a := δ)) continuous_norm.measurable
      (g := fun x : UnitAddCircle => ‖x‖))
  have heq : {x : UnitAddCircle | δ < ‖x‖}.indicator (fejerKernel L) = fejerTail L δ := by
    funext x
    by_cases hx : δ < ‖x‖ <;> simp [fejerTail, hx]
  rw [heq] at h
  exact h

private theorem norm_coe_of_half (x : ℝ) (hx : |x| ≤ 1 / 2) :
    ‖(x : UnitAddCircle)‖ = |x| :=
  (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2 (by simpa using hx)

/-- Paper: a:fejer. The exact two-sided concentration estimate. -/
theorem integral_fejer_tail_le {L : ℕ} (hL : 0 < L)
    {δ : ℝ} (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2) :
    (∫ x : UnitAddCircle, fejerTail L δ x) ≤ 1 / (2 * (L : ℝ) * δ) := by
  let f : ℝ → ℝ := fun x => fejerTail L δ (x : UnitAddCircle)
  let k : ℝ → ℝ := fun x => fejerKernel L (x : UnitAddCircle)
  have hk : Continuous k :=
    (continuous_fejer_kernel L).comp (AddCircle.continuous_mk' (1 : ℝ))
  have hmeas : MeasurableSet {x : ℝ | δ < ‖(x : UnitAddCircle)‖} :=
    measurableSet_lt measurable_const ((AddCircle.continuous_mk' (1 : ℝ)).norm.measurable)
  have hf (a b : ℝ) : IntervalIntegrable f volume a b := by
    have h := hk.intervalIntegrable (μ := volume) a b
    have heq : {x : ℝ | δ < ‖(x : UnitAddCircle)‖}.indicator k = f := by
      funext x
      by_cases hx : δ < ‖(x : UnitAddCircle)‖ <;> simp [f, k, fejerTail, hx]
    rw [← heq]
    exact ⟨h.1.indicator hmeas, h.2.indicator hmeas⟩
  have hleft : (∫ x in (-1 / 2 : ℝ)..(-δ), f x) = ∫ x in (-1 / 2 : ℝ)..(-δ), k x := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
    intro x hx
    have hxneg : x < 0 := by linarith [hx.2]
    have hnorm := norm_coe_of_half x (by rw [abs_of_neg hxneg]; linarith [hx.1])
    have hout : δ < ‖(x : UnitAddCircle)‖ := by rw [hnorm, abs_of_neg hxneg]; linarith [hx.2]
    simp only [f, k, fejerTail, if_pos hout]
  have hright : (∫ x in δ..(1 / 2 : ℝ), f x) = ∫ x in δ..(1 / 2 : ℝ), k x := by
    apply intervalIntegral.integral_congr_Ioo_of_le hhalf
    intro x hx
    have hxpos : 0 < x := hδ.trans hx.1
    have hnorm := norm_coe_of_half x (by rw [abs_of_pos hxpos]; exact hx.2.le)
    have hout : δ < ‖(x : UnitAddCircle)‖ := by rw [hnorm, abs_of_pos hxpos]; exact hx.1
    simp only [f, k, fejerTail, if_pos hout]
  have hmiddle : (∫ x in (-δ)..δ, f x) = 0 := by
    calc
      _ = ∫ _x in (-δ)..δ, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
        intro x hx
        have habs : |x| ≤ δ := abs_le.mpr ⟨hx.1.le, hx.2.le⟩
        have hnorm := norm_coe_of_half x (habs.trans hhalf)
        have hin : ¬δ < ‖(x : UnitAddCircle)‖ := by rw [hnorm]; exact not_lt.mpr habs
        simp only [f, fejerTail, if_neg hin]
      _ = 0 := by simp
  have hreflect : (∫ x in (-1 / 2 : ℝ)..(-δ), k x) = ∫ x in δ..(1 / 2 : ℝ), k x := by
    have h := intervalIntegral.integral_comp_neg k (a := (-1 / 2 : ℝ)) (b := -δ)
    have heven : (fun x => k (-x)) = k := by
      funext x
      simp only [k, AddCircle.coe_neg, fejer_kernel_neg]
    rw [heven] at h
    norm_num at h ⊢
    exact h
  have hsplit : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f x) =
      2 * ∫ x in δ..(1 / 2 : ℝ), k x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf (-1 / 2) (-δ))
      (hf (-δ) (1 / 2)),
      ← intervalIntegral.integral_add_adjacent_intervals (hf (-δ) δ) (hf δ (1 / 2)),
      hleft, hright, hmiddle, hreflect]
    ring
  have hpre := UnitAddCircle.intervalIntegral_preimage (-1 / 2) (fejerTail L δ)
  have hpre' : (∫ x : UnitAddCircle, fejerTail L δ x) =
      ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f x := by
    convert hpre.symm using 1 <;> norm_num [f]
  rw [hpre', hsplit]
  have hpos := integral_fejer_positive_tail hL hδ hhalf
  have hLreal : (0 : ℝ) < L := by exact_mod_cast hL
  calc
    _ ≤ 2 * ((δ⁻¹ - 2) / (4 * (L : ℝ))) := mul_le_mul_of_nonneg_left hpos (by norm_num)
    _ ≤ 1 / (2 * (L : ℝ) * δ) := by
      apply (le_div_iff₀ (by positivity)).mpr
      field_simp
      nlinarith

end GelfondSarnak.Fourier
