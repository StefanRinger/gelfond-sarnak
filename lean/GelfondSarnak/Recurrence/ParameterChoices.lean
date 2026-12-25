module

public import GelfondSarnak.Recurrence.PowerScales

@[expose] public section

/-! # Uniform eventual parameter choices for simultaneous recurrence -/

set_option autoImplicit false

noncomputable section

open Filter

namespace GelfondSarnak.Recurrence

/-- Paper: a:weyl-inverse. The exact power of the Fourier mean threshold. -/
theorem return_threshold_power (m p : ℕ) {U : ℝ} (hU : 0 < U) :
    ((1 / (4 * U)) ^ m / 2) ^ p =
      1 / ((2 : ℝ) ^ p * (4 : ℝ) ^ (m * p) * U ^ (m * p)) := by
  simp only [div_pow, one_pow, mul_pow, ← pow_mul]
  ring

/-- Paper: a:weyl-inverse. The chosen Weyl scale forces a short relation
for all sufficiently large natural scales, uniformly in the coefficients. -/
theorem eventual_return_weyl_error (m k S : ℕ) (hk : 2 ≤ k)
    (hS : 2 * returnWeylExponent m k ≤ S) :
    ∀ᶠ U : ℕ in atTop,
      (k - 1 : ℕ) / ((U ^ returnWeylExponent m k : ℕ) : ℝ) +
          vdError (k - 1) (U ^ returnWeylExponent m k) (U ^ S) +
          1 / (2 * ((U ^ S : ℕ) : ℝ) *
            ((U : ℝ) ^ returnWeylExponent m k / (U : ℝ) ^ S)) <
        ((1 / (4 * (U : ℝ))) ^ m / 2) ^ (2 ^ (k - 1)) := by
  let p := 2 ^ (k - 1)
  let C : ℝ := (k - 1 : ℕ) + 6 * ((2 : ℝ) ^ (k - 1) - 1) + 1
  have hexp : m * p < returnWeylExponent m k :=
    lt_trans (Nat.lt_succ_self _) (returnWeylExponent_margin m k (by omega))
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_nat_mul_pow_lt (C * (2 : ℝ) ^ p * (4 : ℝ) ^ (m * p)) hexp]
    with U hU hpow
  have hUr : (0 : ℝ) < U := by exact_mod_cast (by omega : 0 < U)
  apply (return_weyl_error_le hU hS).trans_lt
  rw [return_threshold_power m p hUr]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  simpa only [one_mul, mul_assoc, C, p] using hpow

/-- Paper: a:weyl-inverse. The prescribed coefficient exponent leaves
room for the factorial and the finite Fourier cutoff. -/
theorem relation_size_exponent_lt (m k : ℕ) (hk : 1 ≤ k) :
    (k - 1) * returnWeylExponent m k + 3 * m + 3 < returnRelationExponent m k := by
  have hsub : (k - 1) * returnWeylExponent m k + returnWeylExponent m k =
      k * returnWeylExponent m k := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hk]
  have hpos := returnWeylExponent_pos m k
  unfold returnRelationExponent
  omega

/-- Paper: a:weyl-inverse. The common integer relation coefficients are
bounded by the prescribed power for all sufficiently large natural scales. -/
theorem eventual_return_relation_size (m k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ U : ℕ in atTop,
      k.factorial * (U ^ returnWeylExponent m k) ^ (k - 1) * U ^ (3 * m + 3) ≤
        U ^ returnRelationExponent m k := by
  filter_upwards [eventually_nat_mul_pow_lt (k.factorial : ℝ)
    (relation_size_exponent_lt m k hk)] with U hU
  have hreal : (k.factorial : ℝ) * ((U : ℝ) ^ returnWeylExponent m k) ^ (k - 1) *
      (U : ℝ) ^ (3 * m + 3) ≤ (U : ℝ) ^ returnRelationExponent m k := by
    simpa only [← pow_mul, ← pow_add, Nat.mul_comm (returnWeylExponent m k) (k - 1),
      mul_assoc, Nat.add_assoc] using hU.le
  exact_mod_cast hreal

end GelfondSarnak.Recurrence
