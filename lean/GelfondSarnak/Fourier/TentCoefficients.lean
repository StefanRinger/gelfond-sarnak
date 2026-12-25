module

public import GelfondSarnak.Fourier.TentIntegrals
public import Mathlib.Analysis.PSeries

@[expose] public section

/-! # Exact nonnegative Fourier coefficients of the periodic tent -/

set_option autoImplicit false
noncomputable section
open Complex MeasureTheory

namespace GelfondSarnak.Fourier

/-- Paper: Fourier tools, b:sp-upperdraw, b:sp-lowerdraw.
The real Fourier coefficients of the tent of radius `r`. -/
def tentCoefficient (r : ℝ) (n : ℤ) : ℝ :=
  if n = 0 then r else Real.sin (Real.pi * (n : ℝ) * r) ^ 2 /
    (r * Real.pi ^ 2 * (n : ℝ) ^ 2)

/-- Paper: Fourier tools. -/
theorem tentCoefficient_zero (r : ℝ) : tentCoefficient r 0 = r := by
  simp [tentCoefficient]

/-- Paper: Fourier tools. All coefficients are nonnegative. -/
theorem tentCoefficient_nonneg {r : ℝ} (hr : 0 < r) (n : ℤ) :
    0 ≤ tentCoefficient r n := by
  unfold tentCoefficient
  split_ifs
  · exact hr.le
  · positivity

/-- Paper: Fourier tools. The coefficients have an explicit quadratic tail. -/
theorem tentCoefficient_le_inv_sq {r : ℝ} (hr : 0 < r) (n : ℤ) (hn : n ≠ 0) :
    tentCoefficient r n ≤ 1 / (r * (n : ℝ) ^ 2) := by
  have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hnsq : 0 < (n : ℝ) ^ 2 := sq_pos_of_ne_zero hnreal
  have hpi : 1 ≤ Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
  have hsin : Real.sin (Real.pi * (n : ℝ) * r) ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * (n : ℝ) * r),
      sq_nonneg (Real.cos (Real.pi * (n : ℝ) * r))]
  rw [tentCoefficient, if_neg hn]
  calc
    _ ≤ 1 / (r * Real.pi ^ 2 * (n : ℝ) ^ 2) :=
      div_le_div_of_nonneg_right hsin (by positivity)
    _ ≤ _ := one_div_le_one_div_of_le (by positivity)
      (by nlinarith [mul_le_mul_of_nonneg_left hpi (show 0 ≤ r * (n : ℝ) ^ 2 by positivity)])

/-- Paper: Fourier tools. The exponential second difference is a sine square. -/
theorem tent_exp_formula_sin {r : ℝ} (hr : 0 < r) (n : ℤ) (hn : n ≠ 0) :
    let c : ℂ := (-2 * Real.pi * (n : ℝ) : ℝ) * Complex.I
    (Complex.exp (c * r) + Complex.exp (-(c * r)) - 2) / ((r : ℂ) * c ^ 2) =
      (tentCoefficient r n : ℂ) := by
  let t : ℝ := Real.pi * (n : ℝ) * r
  let c : ℂ := (-2 * Real.pi * (n : ℝ) : ℝ) * Complex.I
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hpi' : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcr : c * r = (-2 * t : ℝ) * Complex.I := by
    dsimp [c, t]
    push_cast
    ring
  have hncr : -(c * r) = (2 * t : ℝ) * Complex.I := by
    rw [hcr]
    push_cast
    ring
  have hcsq : c ^ 2 = -(4 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2) := by
    dsimp [c]
    push_cast
    rw [mul_pow, Complex.I_sq]
    ring
  change (Complex.exp (c * r) + Complex.exp (-(c * r)) - 2) / ((r : ℂ) * c ^ 2) = _
  rw [hncr, hcr, hcsq, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
  have htcos : Real.cos (2 * t) = 1 - 2 * Real.sin t ^ 2 := by
    rw [Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq t]
  rw [show -2 * t = -(2 * t) by ring, Real.cos_neg, Real.sin_neg, htcos]
  simp only [tentCoefficient, if_neg hn]
  dsimp [t]
  push_cast
  field_simp
  ring

/-- Paper: Fourier tools. The exact coefficient formula for the actual tent. -/
theorem fourierCoeff_circleTent {r : ℝ} (hr : 0 < r) (hrhalf : r ≤ 1 / 2) (n : ℤ) :
    fourierCoeff (fun x : UnitAddCircle => (circleTent r x : ℂ)) n =
      (tentCoefficient r n : ℂ) := by
  by_cases hn : n = 0
  · subst n
    unfold fourierCoeff
    simp only [neg_zero, fourier_zero, Pi.one_apply, one_smul]
    rw [← volume_eq_haar, integral_complex_ofReal, integral_circleTent hr hrhalf,
      tentCoefficient_zero]
  · rw [fourierCoeff_circleTent_exp hr hrhalf n hn]
    exact tent_exp_formula_sin hr n hn

end GelfondSarnak.Fourier
