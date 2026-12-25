import GelfondSarnak.PisotNumeration.Interface
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The cosine product of `c:cube`

Paper, Appendix `pisot.tex`, proof of Theorem `c:cube`: averaging a phase `e(±mθ)` against `1`
gives `|1 + e(t)|/2 = |cos(πt)|`, and `|cos(πt)|^V ≤ exp(−2‖t‖²V)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open Real

/-- `|e(t)| = 1`. -/
theorem ccube_norm_eR (t : ℝ) : ‖eR t‖ = 1 := by
  unfold eR
  rw [show (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- `|1 + e(t)| = 2|cos(πt)|`. -/
theorem ccube_norm_one_add_eR (t : ℝ) : ‖1 + eR t‖ = 2 * |Real.cos (π * t)| := by
  have h : (1 : ℂ) + eR t =
      Complex.exp (π * t * Complex.I) * (2 * (Real.cos (π * t) : ℂ)) := by
    rw [Complex.ofReal_cos, Complex.cos, eR]
    push_cast
    rw [mul_div_cancel₀ _ (two_ne_zero), mul_add, ← Complex.exp_add, ← Complex.exp_add]
    ring_nf
    rw [Complex.exp_zero]
    ring
  rw [h, norm_mul, show (π : ℂ) * t = ((π * t : ℝ) : ℂ) by push_cast; ring_nf,
    Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_real, Complex.norm_two]
  simp

/-- `|1 + e(−t)| = |1 + e(t)|`. -/
theorem ccube_norm_one_add_eR_neg (t : ℝ) : ‖1 + eR (-t)‖ = ‖1 + eR t‖ := by
  rw [ccube_norm_one_add_eR, ccube_norm_one_add_eR, mul_neg, Real.cos_neg]

/-- `|cos(πt)| ≤ exp(−2‖t‖²)`, `‖t‖` the distance to the nearest integer. -/
theorem ccube_abs_cos_le (t : ℝ) : |Real.cos (π * t)| ≤ Real.exp (-2 * distZ t ^ 2) := by
  set n : ℤ := round t
  set s : ℝ := t - n with hs
  have hds : distZ t = |s| := rfl
  have hs2 : |s| ≤ 1 / 2 := abs_sub_round t
  have hcos : |Real.cos (π * t)| = |Real.cos (π * s)| := by
    have : π * t = π * s + n * π := by rw [hs]; ring
    rw [this, Real.cos_add_int_mul_pi]
    rw [abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [hcos, hds]
  have hcs : Real.cos (π * s) = Real.cos (π * |s|) := by
    rcases abs_cases s with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1]
    · rw [h1, mul_neg, Real.cos_neg]
  rw [hcs]
  set a := |s|
  have ha0 : 0 ≤ a := abs_nonneg s
  have hcpos : 0 ≤ Real.cos (π * a) := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor <;> nlinarith [Real.pi_pos]
  rw [abs_of_nonneg hcpos]
  have hhalf : Real.cos (π * a) = 1 - 2 * Real.sin (π * a / 2) ^ 2 := by
    rw [show π * a = 2 * (π * a / 2) by ring, Real.cos_two_mul, Real.cos_sq']
    ring_nf
  have hsin : a ≤ Real.sin (π * a / 2) := by
    have h := Real.mul_le_sin (x := π * a / 2) (by positivity) (by nlinarith [Real.pi_pos])
    have : 2 / π * (π * a / 2) = a := by field_simp
    linarith
  have hsq : a ^ 2 ≤ Real.sin (π * a / 2) ^ 2 := pow_le_pow_left₀ ha0 hsin 2
  calc Real.cos (π * a) ≤ 1 - 2 * a ^ 2 := by rw [hhalf]; linarith
    _ ≤ Real.exp (-2 * a ^ 2) := by
        have := Real.add_one_le_exp (-2 * a ^ 2)
        linarith

/-- `|cos(πt)|^V ≤ exp(−2‖t‖²V)`. -/
theorem ccube_abs_cos_pow_le (t : ℝ) (V : ℕ) :
    |Real.cos (π * t)| ^ V ≤ Real.exp (-2 * distZ t ^ 2 * V) := by
  calc |Real.cos (π * t)| ^ V ≤ Real.exp (-2 * distZ t ^ 2) ^ V :=
        pow_le_pow_left₀ (abs_nonneg _) (ccube_abs_cos_le t) V
    _ = Real.exp (-2 * distZ t ^ 2 * V) := by rw [← Real.exp_nat_mul]; ring_nf

/-- The half sum `|1 + e(t)|/2` is at most `exp(−2‖t‖²)`. -/
theorem ccube_half_norm_le (t : ℝ) : ‖1 + eR t‖ / 2 ≤ Real.exp (-2 * distZ t ^ 2) := by
  rw [ccube_norm_one_add_eR]
  have := ccube_abs_cos_le t
  linarith

end GelfondSarnak.PisotNumeration
