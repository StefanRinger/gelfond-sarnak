module

public import GelfondSarnak.Local.HigherReturns
public import GelfondSarnak.Parameters.PowerBudgets

@[expose] public section

/-! # Uniform power margins for the affine Taylor induction -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Local

open Classical Parameters Filter

/-- Paper: `b:sp-aff`, every finite coefficient and binomial constant is absorbed by the original
strict exponent margins. -/
theorem eventually_affine_edge_budget (s : ℕ) (b : ℝ) {gamma parentGamma nu : ℝ}
    (hgamma : 0 < gamma) (hparent : 0 < parentGamma)
    (hshrink : gamma ≤ parentGamma / 1000000)
    (hnu : 3 * (s : ℝ) * nu ≤ parentGamma / 100) :
    ∀ᶠ N : ℝ in atTop,
      b * N ^ (-(89 / 100 : ℝ) * gamma) +
        (((s : ℝ) + 1) * (4 : ℝ) ^ s) * N ^ (3 * s * nu - parentGamma / 2) ≤ N ^ (-gamma / 2) := by
  have hfirst : -(89 / 100 : ℝ) * gamma < -gamma / 2 := by linarith
  have hsecond : 3 * (s : ℝ) * nu - parentGamma / 2 < -gamma / 2 := by linarith
  filter_upwards [eventually_const_mul_rpow_le (2 * b) hfirst,
    eventually_const_mul_rpow_le (2 * (((s : ℝ) + 1) * (4 : ℝ) ^ s)) hsecond] with N h₁ h₂
  nlinarith

/-- Paper: `b:sp-aff`, the prescribed small epsilon pays the complete real-interval remainder and
the required `Q^-10`. -/
theorem eventually_affine_interval_budget {s : ℕ} (hs : 1 ≤ s) {gamma epsilon : ℝ}
    (hgamma : 0 < gamma) (hepsilon : 0 < epsilon)
    (hsmall : epsilon * (100000 * (s : ℝ) ^ 2) ≤ gamma) :
    ∀ᶠ N : ℝ in atTop, ∀ Q Y : ℝ, 1 ≤ Q → 1 ≤ Y →
      Q ≤ N ^ epsilon → Y ≤ N ^ (gamma / (100000 * (s : ℝ) ^ 2)) →
      ((s : ℝ) + 1) * (3 * Y) ^ s * N ^ (-gamma / 2) ≤ (Q ^ 10)⁻¹ := by
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hden : 0 < 100000 * (s : ℝ) ^ 2 := by positivity
  have hsmall' : epsilon ≤ gamma / (100000 * (s : ℝ) ^ 2) := (le_div_iff₀ hden).2 hsmall
  have hdecay : gamma / (100000 * (s : ℝ) ^ 2) * s - gamma / 2 < -(10 * epsilon) := by
    have hbound : gamma / (100000 * (s : ℝ) ^ 2) * (s : ℝ) ≤ gamma / 100000 := by
      rw [div_mul_eq_mul_div]
      apply (div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 100000)).2
      nlinarith [mul_nonneg hgamma.le (show 0 ≤ (s : ℝ) ^ 2 - s by nlinarith)]
    have heps : epsilon ≤ gamma / 100000 := hsmall'.trans (div_le_div_of_nonneg_left hgamma.le (by norm_num) (by nlinarith))
    linarith
  filter_upwards [eventually_const_mul_rpow_le (((s : ℝ) + 1) * (3 : ℝ) ^ s) hdecay,
    eventually_gt_atTop (1 : ℝ)] with N hbudget hN
  intro Q Y hQ hY hQupper hYupper
  have hNpos : 0 < N := zero_lt_one.trans hN
  have hpoly : ((s : ℝ) + 1) * (3 * Y) ^ s * N ^ (-gamma / 2) ≤
      (((s : ℝ) + 1) * (3 : ℝ) ^ s) *
        N ^ (gamma / (100000 * (s : ℝ) ^ 2) * s - gamma / 2) := by
    calc
      _ ≤ ((s : ℝ) + 1) * (3 * N ^ (gamma / (100000 * (s : ℝ) ^ 2))) ^ s * N ^ (-gamma / 2) := by gcongr
      _ = _ := by
        rw [mul_pow, rpow_nat_power hNpos.le]
        calc
          _ = (((s : ℝ) + 1) * (3 : ℝ) ^ s) *
              (N ^ (gamma / (100000 * (s : ℝ) ^ 2) * s) * N ^ (-gamma / 2)) := by ring
          _ = _ := by rw [← Real.rpow_add hNpos]; congr 2; ring
  apply hpoly.trans (hbudget.trans _)
  have hQpow := pow_le_pow_left₀ (zero_le_one.trans hQ) hQupper 10
  have hinv := one_div_le_one_div_of_le (by positivity : 0 < Q ^ 10) hQpow
  simpa only [one_div, rpow_nat_power hNpos.le, ← Real.rpow_neg hNpos.le, Nat.cast_ofNat, mul_comm epsilon] using hinv

end GelfondSarnak.Local
