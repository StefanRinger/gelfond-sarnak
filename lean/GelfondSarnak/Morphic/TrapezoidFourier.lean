import GelfondSarnak.Morphic.FlatnessAssembly
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The Fourier representation of the trapezoid cutoff

Paper, proof of Proposition d:projected-flatness: "Fourier inversion of `φ` expresses `w_u` as
an integral of permitted periodic multiplicative functions `b_t(n) = e(t k_u(n)/√v)`, with
coefficient mass `‖φ̂‖₁` independent of `B₀, u`."

Here `φ = trapezoid T = 2Λ(x/T) − Λ(2x/T)` with the triangle `Λ(x) = max(1 − |x|, 0)`. The
triangle is the convolution `1_{[-1/2,1/2]} ⋆ 1_{[-1/2,1/2]}`, so its Fourier transform is
`(𝓕 1_{[-1/2,1/2]})²`, which is `O((1 + t²)⁻¹)` and hence integrable; Fourier inversion
(Mathlib, `Continuous.fourierInv_fourier_eq`) gives `Λ(x) = ∫ Λ̂(t) e(tx) dt`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Real
open scoped FourierTransform

/-- The box `1_{[-1/2, 1/2]}` as a complex function. -/
def boxC (x : ℝ) : ℂ := (Set.Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ => (1 : ℂ)) x

/-- The triangle `Λ(x) = max(1 − |x|, 0)` as a complex function. -/
def triC (x : ℝ) : ℂ := ((max (1 - |x|) 0 : ℝ) : ℂ)

/-- The Fourier transform `Λ̂` of the triangle. -/
def triG : ℝ → ℂ := 𝓕 triC

theorem integrable_boxC : Integrable boxC :=
  (continuous_const : Continuous fun _ : ℝ => (1 : ℂ)).integrableOn_Icc.integrable_indicator
    measurableSet_Icc

theorem boxC_mul_boxC (x t : ℝ) : boxC t * boxC (x - t) =
    (Set.Icc (max (-1 / 2) (x - 1 / 2)) (min (1 / 2) (x + 1 / 2))).indicator
      (fun _ => (1 : ℂ)) t := by
  unfold boxC
  simp only [Set.indicator_apply, Set.mem_Icc, max_le_iff, le_min_iff]
  by_cases h1 : -1 / 2 ≤ t ∧ t ≤ 1 / 2
  · by_cases h2 : -1 / 2 ≤ x - t ∧ x - t ≤ 1 / 2
    · rw [if_pos h1, if_pos h2,
        if_pos ⟨⟨h1.1, by linarith [h2.2]⟩, h1.2, by linarith [h2.1]⟩, one_mul]
    · rw [if_pos h1, if_neg h2,
        if_neg (fun h => h2 ⟨by linarith [h.2.2], by linarith [h.1.2]⟩), mul_zero]
  · rw [if_neg h1, zero_mul, if_neg (fun h => h1 ⟨h.1.1, h.2.1⟩)]

/-- `Λ = 1_{[-1/2,1/2]} ⋆ 1_{[-1/2,1/2]}`. -/
theorem conv_boxC (x : ℝ) :
    convolution boxC boxC (ContinuousLinearMap.mul ℂ ℂ) volume x = triC x := by
  rw [convolution_def]
  simp only [ContinuousLinearMap.mul_apply']
  simp_rw [boxC_mul_boxC x]
  rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc, Complex.real_smul,
    mul_one]
  unfold triC
  congr 1
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, max_eq_right (by linarith : (-1 / 2 : ℝ) ≤ x - 1 / 2),
      min_eq_left (by linarith : (1 / 2 : ℝ) ≤ x + 1 / 2)]
    congr 1; ring
  · rw [abs_of_nonpos hx, max_eq_left (by linarith : x - 1 / 2 ≤ (-1 / 2 : ℝ)),
      min_eq_right (by linarith : x + 1 / 2 ≤ (1 / 2 : ℝ))]
    congr 1; ring

theorem triC_eq_conv : triC = convolution boxC boxC (ContinuousLinearMap.mul ℂ ℂ) volume :=
  funext fun x => (conv_boxC x).symm

theorem continuous_triC : Continuous triC :=
  Complex.continuous_ofReal.comp ((continuous_const.sub continuous_abs).max continuous_const)

theorem integrable_triC : Integrable triC := by
  refine continuous_triC.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_Icc (a := -1) (b := 1)) fun x hx => ?_)
  have h : 1 < |x| := by
    by_contra h
    push_neg at h
    exact hx (Set.mem_Icc.mpr (abs_le.mp h))
  unfold triC
  rw [max_eq_right (by linarith)]
  simp

/-- The Fourier transform of the box as an interval integral. -/
theorem fourier_boxC (w : ℝ) :
    𝓕 boxC w = ∫ v in (-1 / 2 : ℝ)..(1 / 2), Complex.exp (↑(-2 * π * w * v) * Complex.I) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hpt : ∀ v : ℝ, Complex.exp (↑(-2 * π * v * w) * Complex.I) • boxC v =
      (Set.Icc (-1 / 2 : ℝ) (1 / 2)).indicator
        (fun v => Complex.exp (↑(-2 * π * w * v) * Complex.I)) v := by
    intro v
    unfold boxC
    simp only [Set.indicator_apply]
    split_ifs
    · rw [smul_eq_mul, mul_one, show -2 * π * v * w = -2 * π * w * v by ring]
    · rw [smul_zero]
  simp_rw [hpt]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)]

theorem norm_fourier_boxC_le_one (w : ℝ) : ‖𝓕 boxC w‖ ≤ 1 := by
  rw [fourier_boxC]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun v _ => ?_).trans ?_
  · rw [Complex.norm_exp_ofReal_mul_I]
  · norm_num

theorem norm_fourier_boxC_le_inv (w : ℝ) (hw : w ≠ 0) : ‖𝓕 boxC w‖ ≤ 1 / (π * |w|) := by
  rw [fourier_boxC]
  set c : ℂ := -2 * π * w * Complex.I with hc
  have hc0 : c ≠ 0 := by
    rw [hc]
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have : (w : ℂ) ≠ 0 := by exact_mod_cast hw
    simp [Complex.I_ne_zero, *]
  have heq : (fun v : ℝ => Complex.exp (↑(-2 * π * w * v) * Complex.I)) =
      fun v : ℝ => Complex.exp (c * v) := by
    funext v; rw [hc]; push_cast; ring_nf
  rw [heq, integral_exp_mul_complex hc0]
  have hnorm : ∀ s : ℝ, ‖Complex.exp (c * s)‖ = 1 := by
    intro s
    rw [show c * s = ↑(-2 * π * w * s) * Complex.I by rw [hc]; push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hcn : ‖c‖ = 2 * π * |w| := by
    rw [hc, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, norm_neg, Complex.norm_ofNat,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  have hpos : 0 < π * |w| := mul_pos Real.pi_pos (abs_pos.mpr hw)
  rw [norm_div, hcn]
  calc ‖Complex.exp (c * ↑(1 / 2 : ℝ)) - Complex.exp (c * ↑(-1 / 2 : ℝ))‖ / (2 * π * |w|)
      ≤ (1 + 1) / (2 * π * |w|) := by
        gcongr
        exact (norm_sub_le _ _).trans (by rw [hnorm, hnorm])
    _ = 1 / (π * |w|) := by field_simp; ring

theorem norm_fourier_boxC_sq_le (w : ℝ) : ‖𝓕 boxC w‖ ^ 2 ≤ 2 * (1 + w ^ 2)⁻¹ := by
  have h0 := norm_nonneg (𝓕 boxC w)
  have hw2 : 0 < 1 + w ^ 2 := by positivity
  rcases le_or_gt |w| 1 with hw | hw
  · have h1 : ‖𝓕 boxC w‖ ^ 2 ≤ 1 := pow_le_one₀ h0 (norm_fourier_boxC_le_one w)
    have h2 : w ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hw
    rw [← div_eq_mul_inv, le_div_iff₀ hw2]
    nlinarith
  · have hw0 : w ≠ 0 := fun h => by rw [h, abs_zero] at hw; linarith
    have hb := norm_fourier_boxC_le_inv w hw0
    have hpi : 1 ≤ π := by linarith [Real.two_le_pi]
    have hwpos : 0 < |w| := abs_pos.mpr hw0
    have hb' : ‖𝓕 boxC w‖ ≤ 1 / |w| :=
      hb.trans (one_div_le_one_div_of_le hwpos (le_mul_of_one_le_left hwpos.le hpi))
    have hsq : ‖𝓕 boxC w‖ ^ 2 ≤ (1 / |w|) ^ 2 := pow_le_pow_left₀ h0 hb' 2
    rw [div_pow, one_pow, sq_abs] at hsq
    refine hsq.trans ?_
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hw2]
    have : 1 < w ^ 2 := by rw [← sq_abs]; nlinarith
    nlinarith

theorem triG_eq (w : ℝ) : triG w = 𝓕 boxC w * 𝓕 boxC w := by
  unfold triG
  rw [triC_eq_conv]
  exact Real.fourier_mul_convolution_eq integrable_boxC integrable_boxC w

theorem continuous_triG : Continuous triG :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by fun_prop) integrable_triC

theorem norm_triG_le (w : ℝ) : ‖triG w‖ ≤ 2 * (1 + w ^ 2)⁻¹ := by
  rw [triG_eq, norm_mul, ← sq]
  exact norm_fourier_boxC_sq_le w

theorem integrable_triG : Integrable triG :=
  (integrable_inv_one_add_sq.const_mul 2).mono' continuous_triG.aestronglyMeasurable
    (Filter.Eventually.of_forall norm_triG_le)

/-- Fourier inversion for the triangle: `Λ(x) = ∫ Λ̂(t) e(tx) dt`. -/
theorem triC_eq_integral (x : ℝ) :
    triC x = ∫ t, triG t * Complex.exp (↑(2 * π * t * x) * Complex.I) := by
  have h := Continuous.fourierInv_fourier_eq continuous_triC integrable_triC integrable_triG
  calc triC x = 𝓕⁻ (𝓕 triC) x := by rw [h]
    _ = ∫ t, triG t * Complex.exp (↑(2 * π * t * x) * Complex.I) := by
      rw [fourierInv_eq']
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      simp only [smul_eq_mul, Real.inner_apply]
      unfold triG
      rw [mul_comm, mul_assoc (2 * π) t x]

/-- The trapezoid as a combination of two triangles. -/
theorem trapezoid_eq_tri (T x : ℝ) (hT : 0 < T) :
    (trapezoid T x : ℂ) = 2 * triC (x / T) - triC (2 * x / T) := by
  have key : ∀ y : ℝ, 0 ≤ y →
      max 0 (min 1 (2 - 2 * y)) = 2 * max (1 - y) 0 - max (1 - 2 * y) 0 := by
    intro y hy
    rcases le_total y (1 / 2) with h1 | h1
    · rw [min_eq_left (by linarith), max_eq_right (by norm_num), max_eq_left (by linarith),
        max_eq_left (by linarith)]
      ring
    · rcases le_total y 1 with h2 | h2
      · rw [min_eq_right (by linarith), max_eq_right (by linarith), max_eq_left (by linarith),
          max_eq_right (by linarith)]
        ring
      · rw [min_eq_right (by linarith), max_eq_left (by linarith), max_eq_right (by linarith),
          max_eq_right (by linarith)]
        ring
  have hy : 0 ≤ |x| / T := div_nonneg (abs_nonneg x) hT.le
  have e1 : |x / T| = |x| / T := by rw [abs_div, abs_of_pos hT]
  have e2 : |2 * x / T| = 2 * (|x| / T) := by
    rw [abs_div, abs_mul, abs_of_pos hT, abs_two]; ring
  unfold trapezoid triC
  rw [e1, e2, show 2 * |x| / T = 2 * (|x| / T) by ring, key _ hy]
  push_cast
  ring

theorem integrable_triG_mul_exp (s : ℝ) :
    Integrable fun t => triG t * Complex.exp (↑(2 * π * t * s) * Complex.I) :=
  integrable_triG.mul_bdd (c := 1) (by fun_prop)
    (Filter.Eventually.of_forall fun t => by rw [Complex.norm_exp_ofReal_mul_I])

/-- The Fourier representation of the trapezoid cutoff (coefficient mass `3‖Λ̂‖₁`). -/
theorem trapezoid_eq_integral (T x : ℝ) (hT : 0 < T) :
    (trapezoid T x : ℂ) = ∫ t, triG t * (2 * Complex.exp (↑(2 * π * t * (x / T)) * Complex.I) -
      Complex.exp (↑(2 * π * t * (2 * x / T)) * Complex.I)) := by
  rw [trapezoid_eq_tri T x hT, triC_eq_integral, triC_eq_integral, ← integral_const_mul,
    ← integral_sub ((integrable_triG_mul_exp _).const_mul 2) (integrable_triG_mul_exp _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  ring

end

end GelfondSarnak.Morphic
