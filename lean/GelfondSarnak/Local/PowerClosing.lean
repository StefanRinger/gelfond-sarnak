module

public import GelfondSarnak.Local.DefectGain
public import GelfondSarnak.Probability.Moments

@[expose] public section

/-! # The uniform power budget at the end of local elimination -/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Local

/-- Paper: lower elimination in b:local-window.
The smoothing density loss is absorbed by the carry exponent. -/
theorem noise_carry_power_budget {Q ξ ζ C : ℝ} (hQ : 1 ≤ Q) (hC : 0 ≤ C)
    (a : ℕ) (hbudget : ((a : ℝ) + 1) * ξ ≤ ζ) :
    (24 / Q ^ (-ξ)) ^ a * (C * Q ^ (-ζ)) ≤ (24 ^ a * C) * Q ^ (-ξ) := by
  have hQpos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  have hid : (24 / Q ^ (-ξ)) ^ a * (C * Q ^ (-ζ)) =
      (24 ^ a * C) * Q ^ ((a : ℝ) * ξ - ζ) := by
    rw [Real.rpow_neg hQpos.le, div_inv_eq_mul, mul_pow,
      ← Real.rpow_mul_natCast hQpos.le, ← mul_assoc]
    calc
      _ = (24 ^ a * C) * (Q ^ (ξ * (a : ℝ)) * Q ^ (-ζ)) := by ring
      _ = _ := by rw [← Real.rpow_add hQpos]; congr 2; ring
  rw [hid]
  apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ (by nlinarith))
  positivity

/-- Paper: randombound and b:local-window.
The exponential carry prefactor is bounded independently of digit weights. -/
theorem carry_exponential_le (a s : ℕ) {q : ℕ} (hq : 2 ≤ q) (w : ℕ → ℝ) :
    Real.exp (3 * carryRate a s q w / 8) ≤ Real.exp (3 / 4 : ℝ) := by
  have hden : (1 : ℝ) ≤ ((carryRadix a s q ^ (a + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (pow_pos (carryRadix_pos a s hq) (a + 1))
  have hr : carryRate a s q w ≤ 2 := by
    unfold carryRate
    apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hden)).2
    have := carryDefect_le_two q w
    nlinarith
  exact Real.exp_le_exp.mpr (by linarith)

/-- Paper: final roots in b:local-window.
Root extraction uses a constant independent of the saving exponent. -/
theorem power_bound_root {x Q ξ C : ℝ} (hQ : 0 < Q) (hC : 0 ≤ C)
    {n : ℕ} (hn : 0 < n) (h : x ^ n ≤ C * Q ^ (-ξ)) :
    x ≤ max 1 C * Q ^ (-ξ / (n : ℝ)) := by
  have hmax : (0 : ℝ) ≤ max 1 C := le_trans zero_le_one (le_max_left _ _)
  have hCpow : C ≤ (max 1 C) ^ n :=
    (le_max_right 1 C).trans (le_self_pow₀ (le_max_left 1 C) (by omega))
  apply le_of_pow_le_pow_left₀ (by omega : n ≠ 0) (mul_nonneg hmax (Real.rpow_nonneg hQ.le _))
  calc
    x ^ n ≤ C * Q ^ (-ξ) := h
    _ ≤ (max 1 C) ^ n * Q ^ (-ξ) :=
      mul_le_mul_of_nonneg_right hCpow (Real.rpow_nonneg hQ.le _)
    _ = (max 1 C * Q ^ (-ξ / (n : ℝ))) ^ n := by
      rw [mul_pow, ← Real.rpow_mul_natCast hQ.le]
      congr 2
      field_simp

/-- Paper: final Jensen step in b:local-window.
The original probability expectation inherits the power saving. -/
theorem finite_moment_power_bound {ι : Type*} [Fintype ι] (p : FiniteLaw ι)
    (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) {Q ξ C : ℝ} (hQ : 0 < Q) (hC : 0 ≤ C)
    (k : ℕ) (h : p.real (fun i => f i ^ (2 ^ k)) ≤ C * Q ^ (-ξ)) :
    p.real f ≤ max 1 C * Q ^ (-ξ / (2 ^ k : ℕ)) := by
  exact power_bound_root hQ hC (pow_pos (by decide) k) ((p.real_twoPow_le f hf k).trans h)

/-- Paper: final uniformity step of b:local-window. A lower bound for the gain gives a fixed
linear defect exponent. -/
theorem weaken_gain_to_defect {Q ξ c D C : ℝ} (hQ : 1 ≤ Q) (hC : 0 ≤ C)
    (hgain : c * D ≤ ξ) : C * Q ^ (-ξ) ≤ C * Q ^ (-c * D) := by
  apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ (by nlinarith)) hC

end GelfondSarnak.Local
