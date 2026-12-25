module

public import GelfondSarnak.Stability.ResidueCounting

@[expose] public section

/-! # The complete short-denominator branch of window stability -/

noncomputable section

namespace GelfondSarnak.Stability

open Classical Polynomial

/-- Paper: `a:grid-stability`, the explicit small-denominator algebraic estimate. -/
theorem small_denominator_algebra {Q B L K T : ℝ}
    (hQ : 2 ≤ Q) (hB : 1 ≤ B) (hK : 1 ≤ K) (hT : 0 ≤ T)
    (hKT : K * T ≤ B) (hKR : K ≤ B * Q ^ 3) (hL : B * Q ^ 6 ≤ L) :
    K * (Q * (2 * (1 / Q ^ 10 + (L + B) / (K * (B * Q ^ 3)))) + 1) * (2 * T + 1) ≤
      18 * L / Q ^ 2 := by
  have hQpos : 0 < Q := by linarith
  have hBpos : 0 < B := by linarith
  have hKpos : 0 < K := by linarith
  have hQone : 1 ≤ Q := by linarith
  have hQpow6 : 1 ≤ Q ^ 6 := one_le_pow₀ hQone
  have hBL : B ≤ L := (le_mul_of_one_le_right hBpos.le hQpow6).trans hL
  have hLpos : 0 < L := hBpos.trans_le hBL
  have hTB : T ≤ B := by nlinarith
  have hQ2_10 : Q ^ 2 ≤ Q ^ 10 := pow_le_pow_right₀ hQone (by decide)
  have hsmall : 2 * Q * (1 / Q ^ 10) ≤ 1 := by
    have hpow : 2 * Q ≤ Q ^ 10 := (by nlinarith : 2 * Q ≤ Q ^ 2).trans hQ2_10
    simpa only [one_div, ← div_eq_mul_inv] using (div_le_one (pow_pos hQpos 10)).2 hpow
  have hfirst : (K + 2 * K * T) * (1 + 2 * Q * (1 / Q ^ 10)) ≤
      2 * (B * Q ^ 3 + 2 * B) := by
    calc
      _ ≤ (B * Q ^ 3 + 2 * B) * 2 :=
        mul_le_mul (by nlinarith) (by linarith) (by positivity) (by positivity)
      _ = _ := by ring
  have hsecond : 2 * Q * (L + B) / (B * Q ^ 3) * (2 * T + 1) ≤
      12 * L / Q ^ 2 := by
    calc
      _ ≤ 2 * Q * (2 * L) / (B * Q ^ 3) * (3 * B) := by
        apply mul_le_mul
        · apply div_le_div_of_nonneg_right _ (by positivity)
          nlinarith
        · nlinarith
        · positivity
        · positivity
      _ = _ := by field_simp; ring
  have hR : B * Q ^ 3 ≤ L / Q ^ 2 := by
    apply (le_div_iff₀ (pow_pos hQpos 2)).2
    have hQ5_6 : Q ^ 5 ≤ Q ^ 6 := pow_le_pow_right₀ hQone (by decide)
    calc
      _ = B * Q ^ 5 := by ring
      _ ≤ B * Q ^ 6 := mul_le_mul_of_nonneg_left hQ5_6 hBpos.le
      _ ≤ L := hL
  have hBsmall : B ≤ L / Q ^ 2 := by
    exact (le_mul_of_one_le_right hBpos.le (one_le_pow₀ hQone)).trans hR
  have hid : K * (Q * (2 * (1 / Q ^ 10 + (L + B) / (K * (B * Q ^ 3)))) + 1) * (2 * T + 1) =
      (K + 2 * K * T) * (1 + 2 * Q * (1 / Q ^ 10)) +
        2 * Q * (L + B) / (B * Q ^ 3) * (2 * T + 1) := by
    field_simp
    ring
  rw [hid]
  calc
    _ ≤ 2 * (B * Q ^ 3 + 2 * B) + 12 * L / Q ^ 2 := add_le_add hfirst hsecond
    _ ≤ 2 * (L / Q ^ 2 + 2 * (L / Q ^ 2)) + 12 * L / Q ^ 2 := by gcongr
    _ = _ := by ring

/-- Paper: `a:grid-stability`, the small-denominator branch has the stronger `18s/Q²` error
proportion. -/
theorem small_denominator_stability {Q L B s : ℕ} (hQ : 4 ≤ Q) (hB : 0 < B)
    (hL : Q ^ 6 * B ≤ L) (hs : 1 ≤ s)
    (c v : ℝ) (g : ℝ[X]) (hgdeg : g.natDegree ≤ s) (α : ℚ)
    (hden : α.den ≤ B * Q ^ 3) (b : ℤ) (hb : |(b : ℝ)| ≤ B)
    (hdiv : (α.den : ℤ) ∣ b)
    (happrox : |v - α| ≤ 1 / ((α.den : ℝ) * (B * Q ^ 3 : ℕ)))
    (hg : ∀ y ∈ Set.Icc (-(B : ℝ)) ((L : ℝ) + B), |g.eval y| ≤ 1 / (Q : ℝ) ^ 10) :
    ((polynomialWindowChanges Q (perturbedAffine c v g) b (Finset.Ico 0 (L : ℤ))).card : ℝ) ≤
      18 * (s : ℝ) * L / (Q : ℝ) ^ 2 := by
  obtain ⟨β, hβ⟩ := hdiv
  have hstep : (α.den : ℤ) * β = b := hβ.symm
  have hQpos : 0 < Q := by omega
  have hR : 0 < B * Q ^ 3 := Nat.mul_pos hB (pow_pos hQpos _)
  have hcount := small_denominator_change_count hQpos hR hs c v g hgdeg α b β hstep hb
    (1 / (Q : ℝ) ^ 10) (by positivity) happrox hg
  have hKT : (α.den : ℝ) * |(β : ℝ)| ≤ B := by
    have hstepR : (α.den : ℝ) * β = (b : ℝ) := by exact_mod_cast hstep
    have heq : (α.den : ℝ) * |(β : ℝ)| = |(b : ℝ)| := by
      rw [← hstepR]
      simp only [abs_mul, abs_of_nonneg (Nat.cast_nonneg α.den : (0 : ℝ) ≤ α.den)]
    exact heq ▸ hb
  have hLR : (B : ℝ) * (Q : ℝ) ^ 6 ≤ L := by
    exact_mod_cast (show B * Q ^ 6 ≤ L by simpa only [Nat.mul_comm] using hL)
  have halg := small_denominator_algebra (L := (L : ℝ))
    (show (2 : ℝ) ≤ Q by exact_mod_cast (show 2 ≤ Q by omega))
    (show (1 : ℝ) ≤ B by exact_mod_cast hB)
    (show (1 : ℝ) ≤ α.den by exact_mod_cast α.den_pos) (abs_nonneg (β : ℝ)) hKT
    (by exact_mod_cast hden) hLR
  have hmul := mul_le_mul_of_nonneg_left halg (Nat.cast_nonneg s : (0 : ℝ) ≤ s)
  exact hcount.trans (by convert hmul using 1 <;> push_cast <;> ring)

end GelfondSarnak.Stability
