import GelfondSarnak.GRH.LinearMinorTypeI
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! # Reduced Dirichlet approximants on the linear minor arcs -/

set_option autoImplicit false

namespace GelfondSarnak.GRH

noncomputable section

/-- Paper: a:linear-minor. Rounding already forces the minor-arc scale
to be less than half the interval scale. -/
theorem linear_minor_scale_lt_half {X R alpha : ℝ} (hX : 0 ≤ X) (hR : 1 ≤ R)
    (minor : ∀ (numerator : ℤ) (modulus : ℕ), 1 ≤ modulus → (modulus : ℝ) ≤ R →
      R < |alpha - (numerator : ℝ) / (modulus : ℝ)| * X) :
    R < X / 2 := by
  have h := minor (round alpha) 1 (by omega) (by simpa using hR)
  norm_num only [Nat.cast_one, div_one] at h
  have hround := mul_le_mul_of_nonneg_right (abs_sub_round alpha) hX
  linarith

/-- Paper: a:linear-minor. Dirichlet's theorem supplies an actual reduced
fraction with denominator in the required intermediate range. The returned
object is a rational number, so coprimality is intrinsic to its numerator
and denominator. -/
theorem linear_minor_exists_approximation {X R alpha : ℝ}
    (hX : 0 < X) (hR : 1 ≤ R)
    (minor : ∀ (numerator : ℤ) (modulus : ℕ), 1 ≤ modulus → (modulus : ℝ) ≤ R →
      R < |alpha - (numerator : ℝ) / (modulus : ℝ)| * X) :
    ∃ approximation : ℚ,
      R < (approximation.den : ℝ) ∧
      (approximation.den : ℝ) ≤ 2 * X / R ∧
      |alpha - (approximation : ℝ)| ≤ 1 / (approximation.den : ℝ) ^ 2 := by
  have hRpos : 0 < R := by linarith
  have hscale := linear_minor_scale_lt_half hX.le hR minor
  have hquot : 0 < X / R := div_pos hX hRpos
  let Q : ℕ := ⌈X / R⌉₊
  have hQpos : 0 < Q := Nat.ceil_pos.mpr hquot
  obtain ⟨approximation, herror, hdenQ⟩ :=
    Real.exists_rat_abs_sub_le_and_den_le alpha hQpos
  have hdenpos : (0 : ℝ) < approximation.den := by exact_mod_cast approximation.pos
  have hdenone : (1 : ℝ) ≤ approximation.den := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr approximation.den_nz
  have hQlower : X / R ≤ (Q : ℝ) := Nat.le_ceil _
  have hQupper : (Q : ℝ) < X / R + 1 := Nat.ceil_lt_add_one hquot.le
  have hdenQreal : (approximation.den : ℝ) ≤ Q := by exact_mod_cast hdenQ
  have hQone : 1 ≤ X / R := (le_div_iff₀ hRpos).mpr (by linarith)
  have hdenupper : (approximation.den : ℝ) ≤ 2 * X / R := by
    calc
      (approximation.den : ℝ) ≤ Q := hdenQreal
      _ ≤ X / R + 1 := hQupper.le
      _ ≤ X / R + X / R := add_le_add le_rfl hQone
      _ = 2 * X / R := by ring
  have hproduct : 0 < ((Q : ℝ) + 1) * (approximation.den : ℝ) := by positivity
  have hdenlower : R < (approximation.den : ℝ) := by
    by_contra hnot
    have hsmall : (approximation.den : ℝ) ≤ R := le_of_not_gt hnot
    have hexclusion := minor approximation.num approximation.den
      (Nat.one_le_iff_ne_zero.mpr approximation.den_nz) hsmall
    have heq : (approximation : ℝ) =
        (approximation.num : ℝ) / (approximation.den : ℝ) := by
      exact Rat.cast_def _
    rw [← heq] at hexclusion
    have hdenom : X / R ≤ ((Q : ℝ) + 1) * (approximation.den : ℝ) := by
      nlinarith
    have hbound : |alpha - (approximation : ℝ)| ≤ R / X := by
      calc
        _ ≤ 1 / (((Q : ℝ) + 1) * (approximation.den : ℝ)) := herror
        _ ≤ 1 / (X / R) := one_div_le_one_div_of_le hquot hdenom
        _ = R / X := by field_simp
    have hlast := mul_le_mul_of_nonneg_right hbound hX.le
    rw [div_mul_cancel₀ _ hX.ne'] at hlast
    linarith
  refine ⟨approximation, hdenlower, hdenupper, herror.trans ?_⟩
  apply one_div_le_one_div_of_le (sq_pos_of_pos hdenpos)
  nlinarith

end

end GelfondSarnak.GRH
