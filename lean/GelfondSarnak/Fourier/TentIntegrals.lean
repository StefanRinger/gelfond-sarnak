module

public import GelfondSarnak.Fourier.TentBasic
public import GelfondSarnak.Fourier.ExponentialIntegral

@[expose] public section

/-! # Exact Fourier integrals of the periodic tent -/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory Complex

namespace GelfondSarnak.Fourier

/-- Paper: Fourier tools. The two affine exponential integrals
combine into the standard second-difference formula. -/
theorem tent_exponential_halves {r : ℝ} (hr : 0 < r) (c : ℂ) (hc : c ≠ 0) :
    (∫ x in -r..0, Complex.exp (c * x) * (1 + x / r : ℝ)) +
      (∫ x in 0..r, Complex.exp (c * x) * (1 - x / r : ℝ)) =
        (Complex.exp (c * r) + Complex.exp (-(c * r)) - 2) / ((r : ℂ) * c ^ 2) := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hleft (x : ℝ) : ((1 + x / r : ℝ) : ℂ) = 1 + (1 / (r : ℂ)) * x := by
    push_cast
    ring
  have hright (x : ℝ) : ((1 - x / r : ℝ) : ℂ) = 1 + (-1 / (r : ℂ)) * x := by
    push_cast
    ring
  simp_rw [hleft, hright]
  rw [integral_exp_mul_affine (-r) 0 c 1 (1 / (r : ℂ)) hc,
    integral_exp_mul_affine 0 r c 1 (-1 / (r : ℂ)) hc]
  simp only [Complex.ofReal_zero, Complex.ofReal_neg, mul_zero, Complex.exp_zero,
    add_zero, one_mul, mul_neg]
  field_simp
  ring

/-- Paper: Fourier tools. A complex affine function has the expected
elementary definite integral. -/
theorem integral_complex_affine (a b : ℝ) (A B : ℂ) :
    (∫ x in a..b, A + B * x) = A * (b - a) + B * ((b : ℂ) ^ 2 - (a : ℂ) ^ 2) / 2 := by
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  rw [integral_id]
  simp only [smul_eq_mul, Complex.real_smul]
  push_cast
  ring

/-- Paper: Fourier tools. The tent has Haar mean exactly its radius. -/
theorem integral_circleTent {r : ℝ} (hr : 0 < r) (hrhalf : r ≤ 1 / 2) :
    (∫ x : UnitAddCircle, circleTent r x) = r := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have h := integral_circleTent_mul hr hrhalf (fun _ => (1 : ℂ)) continuous_const
  simp only [one_mul] at h
  rw [h]
  have hleft (x : ℝ) : ((1 + x / r : ℝ) : ℂ) = 1 + (1 / (r : ℂ)) * x := by
    push_cast
    ring
  have hright (x : ℝ) : ((1 - x / r : ℝ) : ℂ) = 1 + (-1 / (r : ℂ)) * x := by
    push_cast
    ring
  simp_rw [hleft, hright]
  rw [integral_complex_affine, integral_complex_affine]
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  push_cast
  field_simp
  ring

/-- Paper: Fourier tools. The exact nonzero Fourier coefficient
before simplifying the two exponentials to a real sine square. -/
theorem fourierCoeff_circleTent_exp {r : ℝ} (hr : 0 < r) (hrhalf : r ≤ 1 / 2)
    (n : ℤ) (hn : n ≠ 0) :
    let c : ℂ := (-2 * Real.pi * (n : ℝ) : ℝ) * Complex.I
    fourierCoeff (fun x : UnitAddCircle => (circleTent r x : ℂ)) n =
      (Complex.exp (c * r) + Complex.exp (-(c * r)) - 2) / ((r : ℂ) * c ^ 2) := by
  let c : ℂ := (-2 * Real.pi * (n : ℝ) : ℝ) * Complex.I
  have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hnreal)) Complex.I_ne_zero
  have hphase (x : ℝ) : fourier (-n) (x : UnitAddCircle) = Complex.exp (c * x) := by
    rw [fourier_real_argument, e_eq_exp]
    congr 1
    dsimp [c]
    push_cast
    ring
  change (∫ x : UnitAddCircle, fourier (-n) x • (circleTent r x : ℂ)
    ∂AddCircle.haarAddCircle) = _
  rw [← volume_eq_haar]
  simp only [smul_eq_mul]
  rw [integral_circleTent_mul hr hrhalf (fun x => fourier (-n) x) (fourier (-n)).continuous]
  simp_rw [hphase]
  exact tent_exponential_halves hr c hc

end GelfondSarnak.Fourier
