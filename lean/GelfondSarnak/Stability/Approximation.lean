module

public import GelfondSarnak.Foundation.CharactersCore
public import Mathlib.NumberTheory.DiophantineApproximation.Basic

@[expose] public section

/-! # Rational approximation and the short-denominator alternative in window stability -/

noncomputable section

namespace GelfondSarnak.Stability

/-- Paper: `a:grid-stability`, the circle distance is at most the absolute real distance. -/
theorem circleNorm_le_abs (x : ℝ) : GelfondSarnak.circleNorm x ≤ |x| := by
  rw [GelfondSarnak.circleNorm_eq_abs_sub_round]
  simpa only [Int.cast_zero, sub_zero] using round_le x 0

/-- Paper: `a:grid-stability`, distance to any integer controls the circle distance. -/
theorem circleNorm_le_abs_sub_int (x : ℝ) (z : ℤ) :
    GelfondSarnak.circleNorm x ≤ |x - z| := by
  rw [GelfondSarnak.circleNorm_eq_abs_sub_round]
  exact round_le x z

/-- Paper: `a:grid-stability`, a rational point closer than one denominator step to zero is zero. -/
theorem denominator_dvd_of_circleNorm_lt {k : ℕ} (hk : 0 < k) (A : ℤ)
    (h : GelfondSarnak.circleNorm ((A : ℝ) / k) < 1 / (k : ℝ)) : (k : ℤ) ∣ A := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  let z : ℤ := round ((A : ℝ) / k)
  have heq : |(A : ℝ) - z * k| = (k : ℝ) * GelfondSarnak.circleNorm ((A : ℝ) / k) := by
    calc
      _ = |(k : ℝ) * ((A : ℝ) / k - z)| := by
        congr 1
        field_simp
      _ = |(k : ℝ)| * |(A : ℝ) / k - z| := abs_mul _ _
      _ = _ := by rw [abs_of_pos hkR, GelfondSarnak.circleNorm_eq_abs_sub_round]
  have hsmall : |(A : ℝ) - z * k| < 1 := by
    rw [heq]
    simpa only [mul_comm] using (lt_div_iff₀ hkR).1 h
  have hsmallZ : |A - z * (k : ℤ)| < (1 : ℤ) := by exact_mod_cast hsmall
  have hzero : A - z * (k : ℤ) = 0 := by
    have hz := abs_lt.1 hsmallZ
    omega
  refine ⟨z, ?_⟩
  nlinarith

/-- Paper: `a:grid-stability`, the reduced Dirichlet fraction with the paper's error bound. -/
theorem exists_reduced_approximation (v : ℝ) {R : ℕ} (hR : 0 < R) :
    ∃ r : ℚ, r.den ≤ R ∧ |v - r| ≤ 1 / ((r.den : ℝ) * R) := by
  obtain ⟨r, hr, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le v hR
  refine ⟨r, hden, hr.trans ?_⟩
  have hdenR : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have hRR : (0 : ℝ) < R := by exact_mod_cast hR
  apply one_div_le_one_div_of_le (mul_pos hdenR hRR)
  nlinarith

/-- Paper: `a:grid-stability`, a short return at the approximated slope is divisible by its
denominator. -/
theorem approximation_denominator_dvd_shift {R B : ℕ} (hR : 0 < R)
    (v : ℝ) (r : ℚ) (b : ℤ) (Δ : ℝ)
    (hb : |(b : ℝ)| ≤ B) (hreturn : GelfondSarnak.circleNorm ((b : ℝ) * v) ≤ Δ)
    (happrox : |v - r| ≤ 1 / ((r.den : ℝ) * R))
    (hsmall : Δ + (B : ℝ) / ((r.den : ℝ) * R) < 1 / (r.den : ℝ)) :
    (r.den : ℤ) ∣ b := by
  have hRR : (0 : ℝ) < R := by exact_mod_cast hR
  have hdenR : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have herror : |(b : ℝ) * (r : ℝ) - (b : ℝ) * v| ≤
      (B : ℝ) / ((r.den : ℝ) * R) := by
    rw [← mul_sub, abs_mul, abs_sub_comm]
    calc
      _ ≤ (B : ℝ) * (1 / ((r.den : ℝ) * R)) :=
        mul_le_mul hb happrox (abs_nonneg _) (Nat.cast_nonneg B)
      _ = _ := by ring
  have hcircle : GelfondSarnak.circleNorm ((b : ℝ) * (r : ℝ)) < 1 / (r.den : ℝ) := by
    have hsplit : (b : ℝ) * (r : ℝ) = (b : ℝ) * v +
        ((b : ℝ) * (r : ℝ) - (b : ℝ) * v) := by ring
    rw [hsplit]
    exact ((GelfondSarnak.circleNorm_add_le _ _).trans
      (add_le_add hreturn ((circleNorm_le_abs _).trans herror))).trans_lt hsmall
  have hnum : GelfondSarnak.circleNorm (((b * r.num : ℤ) : ℝ) / r.den) < 1 / (r.den : ℝ) := by
    convert hcircle using 1
    congr 1
    rw [Rat.cast_def]
    push_cast
    ring
  have hdiv := denominator_dvd_of_circleNorm_lt r.den_pos (b * r.num) hnum
  exact r.isCoprime_num_den.symm.dvd_of_dvd_mul_right hdiv

/-- Paper: `a:grid-stability`, the short-denominator threshold makes the preceding divisibility test
strict. -/
theorem stability_small_denominator_gap {Q B k : ℕ} (hQ : 4 ≤ Q) (hB : 0 < B)
    (hk : 0 < k) {σ : ℝ} (hσ : 1 / (Q : ℝ) ≤ σ)
    (hsmall : (k : ℝ) ≤ 1 / (2 * (σ / Q))) :
    σ / Q + (B : ℝ) / ((k : ℝ) * (B * Q ^ 3 : ℕ)) < 1 / (k : ℝ) := by
  have hQR : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hσpos : 0 < σ := (one_div_pos.2 hQR).trans_le hσ
  have hΔ : 0 < σ / (Q : ℝ) := div_pos hσpos hQR
  have hkΔ : (k : ℝ) * (σ / Q) ≤ 1 / 2 := by
    have hh := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hΔ)).1 hsmall
    nlinarith
  have hQone : (2 : ℝ) ≤ Q := by exact_mod_cast (show 2 ≤ Q by omega)
  have hQpow : (8 : ℝ) ≤ (Q : ℝ) ^ 3 := by nlinarith [sq_nonneg ((Q : ℝ) - 2)]
  have hrecip : 1 / (Q : ℝ) ^ 3 ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hQpow
  have heq : (k : ℝ) * (σ / Q + (B : ℝ) / ((k : ℝ) * (B * Q ^ 3 : ℕ))) =
      (k : ℝ) * (σ / Q) + 1 / (Q : ℝ) ^ 3 := by
    push_cast
    field_simp
  apply (lt_div_iff₀ hkR).2
  have hh : (k : ℝ) * (σ / Q + (B : ℝ) / ((k : ℝ) * (B * Q ^ 3 : ℕ))) < 1 := by
    rw [heq]
    linarith
  simpa only [mul_comm] using hh

end GelfondSarnak.Stability
