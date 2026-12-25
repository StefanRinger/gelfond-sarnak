module

public import GelfondSarnak.Drawing.Lower.MixedFourier
public import GelfondSarnak.Drawing.Upper.Statement

@[expose] public section

/-! # The affine root uses the original mixed tests and a genuine tent truncation -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Drawing

open Classical
open scoped BigOperators

/-- The affine-root tests include the zero discarded-slope index and every nonzero retained index.
-/
def AffineUpperTests (Q : ℕ) (v v₀ : ℝ) : Prop :=
  ∀ k l : ℤ, |k| ≤ (Q : ℤ) ^ 30 → 1 ≤ |l| → |l| ≤ (Q : ℤ) ^ 30 →
    (Q : ℝ) ^ (-(100 : ℝ)) ≤ circleNorm ((k : ℝ) * v + (l : ℝ) * v₀)

/-- Paper: b:sp-inherit. At an affine root the actual tent law retains every required Fourier mode,
including the zero mode of the discarded slope. -/
theorem upper_affine_tent_fourier {Q B : ℕ} [NeZero B]
    (hQ : 1 ≤ Q) {v v₀ rho : ℝ} (hrho : 0 < rho) (hrhoHalf : rho ≤ 1 / 2)
    (u : UnitAddCircle) (tests : AffineUpperTests Q v v₀)
    (hw : ∀ p : Fin B, 0 ≤ singleTentWeight rho v u p)
    (hpos : 0 < ∑ p : Fin B, singleTentWeight rho v u p)
    (hmean : rho ≤ weightMean (B := B) (singleTentWeight rho v u))
    (l : ℤ) (hl : l ≠ 0) (hlQ : |l| < ((Q ^ 8 : ℕ) : ℤ)) :
    ‖(normalizedLaw (singleTentWeight rho v u) hw hpos).complex
        (fun p => fourier l (slopeSample v₀ p))‖ ≤
      rho⁻¹ * (1 / (2 * (B : ℝ) * (Q : ℝ) ^ (-(100 : ℝ))) + 2 / (rho * (Q : ℝ) ^ 30)) := by
  have hQpos : 0 < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hdelta : 0 < (Q : ℝ) ^ (-(100 : ℝ)) := Real.rpow_pos_of_pos hQpos _
  apply normalized_fourier_from_approximation v v₀ u l
    (singleTentWeight rho v u) hw hpos
    (Finset.Icc (-((Q ^ 30 : ℕ) : ℤ)) ((Q ^ 30 : ℕ) : ℤ))
    (fun k => (Fourier.tentCoefficient rho k : ℂ))
    (1 / (2 * (B : ℝ) * (Q : ℝ) ^ (-(100 : ℝ)))) (2 / (rho * (Q : ℝ) ^ 30)) rho
    (by positivity) (by positivity) hrho hmean
  · simpa only [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Fourier.tentCoefficient_nonneg hrho _)] using
      Fourier.sum_tentCoefficient_le_one hrho hrhoHalf
        (Finset.Icc (-((Q ^ 30 : ℕ) : ℤ)) ((Q ^ 30 : ℕ) : ℤ))
  · intro p
    simpa only [singleTentWeight, slopeSample, Fourier.tentPolynomial, Nat.cast_pow] using
      Fourier.norm_circleTent_sub_polynomial hrho hrhoHalf (Q ^ 30)
        (one_le_pow₀ hQ) (slopeSample v p - u)
  · intro k hk
    apply uniform_character_bound hdelta
    apply tests k l
    · have hk' := Finset.mem_Icc.mp hk
      rw [abs_le]
      simpa only [Nat.cast_pow] using hk'
    · have := abs_pos.mpr hl
      omega
    · apply (by simpa only [Nat.cast_pow] using hlQ : |l| < (Q : ℤ) ^ 8).le.trans
      exact pow_le_pow_right₀ (by exact_mod_cast hQ : 1 ≤ (Q : ℤ)) (by decide : 8 ≤ 30)

/-- Paper: b:sp-inherit. An arbitrary constant term does not change any Fourier norm of an original
finite law. -/
theorem norm_affine_fourier_shift {B : ℕ} (law : FiniteLaw (Fin B))
    (v constant : ℝ) (l : ℤ) :
    ‖law.complex (fun p => fourier l ((((p.val : ℝ) * v + constant : ℝ) : UnitAddCircle)))‖ =
      ‖law.complex (fun p => fourier l (slopeSample v p))‖ := by
  simp_rw [fourier_real_eq_e, mul_add, e_add]
  rw [law.complex_mul_const, norm_mul, norm_e, mul_one]
  simp only [slopeSample, fourier_real_eq_e]

end GelfondSarnak.Drawing
