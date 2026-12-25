module

public import GelfondSarnak.Recurrence.Parameters
public import GelfondSarnak.Differencing.Iteration

@[expose] public section

/-! # Explicit comparisons of the return power scales -/

set_option autoImplicit false

noncomputable section

open Filter

namespace GelfondSarnak.Recurrence

/-- Paper: a:weyl-inverse. A fixed coefficient is eventually dominated
by a strictly larger natural power, uniformly in all phase coefficients. -/
theorem eventually_nat_mul_pow_lt (C : ℝ) {a b : ℕ} (hab : a < b) :
    ∀ᶠ U : ℕ in atTop, C * (U : ℝ) ^ a < (U : ℝ) ^ b := by
  obtain ⟨N, hN⟩ := exists_nat_gt C
  filter_upwards [eventually_ge_atTop (max N 1)] with U hU
  have hUN : N ≤ U := (le_max_left N 1).trans hU
  have hUone : (1 : ℝ) ≤ U := by exact_mod_cast (le_max_right N 1).trans hU
  have hUC : C < U := hN.trans_le (by exact_mod_cast hUN)
  calc
    C * (U : ℝ) ^ a < (U : ℝ) * (U : ℝ) ^ a :=
      mul_lt_mul_of_pos_right hUC (pow_pos (by linarith) a)
    _ = (U : ℝ) ^ (a + 1) := (pow_succ' _ _).symm
    _ ≤ (U : ℝ) ^ b := pow_le_pow_right₀ hUone hab

/-- Paper: a:weyl-inverse. The finite positive Fourier cutoff has a
smaller tail than half the constant coefficient. -/
theorem eventual_return_cutoff (m : ℕ) :
    ∀ᶠ U : ℕ in atTop, 2 ≤ U ∧
      1 / (4 * ((U ^ (3 * m + 3) : ℕ) : ℝ) * (1 / (4 * U))) <
        (1 / (4 * (U : ℝ))) ^ m / 2 := by
  have hexp : m + 1 < 3 * m + 3 := by omega
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    eventually_nat_mul_pow_lt (2 * (4 : ℝ) ^ m) hexp] with U hU hpow
  refine ⟨hU, ?_⟩
  have hUr : (0 : ℝ) < U := by exact_mod_cast (by omega : 0 < U)
  rw [Nat.cast_pow]
  have hpow' : 2 * (4 : ℝ) ^ m * ((U : ℝ) ^ m * U) < (U : ℝ) ^ (3 * m + 3) := by
    simpa only [pow_succ, mul_assoc] using hpow
  apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  rw [one_div_pow, mul_pow]
  apply (lt_div_iff₀ (by positivity : 0 < (4 : ℝ) ^ m * (U : ℝ) ^ m)).mpr
  have heq :
      (1 / (4 * (U : ℝ) ^ (3 * m + 3) * (1 / (4 * U))) * 2) *
        ((4 : ℝ) ^ m * (U : ℝ) ^ m) =
      (2 * (4 : ℝ) ^ m * ((U : ℝ) ^ m * U)) / (U : ℝ) ^ (3 * m + 3) := by
    field_simp
  rw [heq]
  exact (div_lt_one (by positivity)).mpr hpow'

/-- Paper: a:weyl-inverse. All three Weyl errors have order `U⁻ʰ`
when the interval exponent is at least twice the differencing exponent. -/
theorem return_weyl_error_le {k U h S : ℕ} (hU : 1 ≤ U) (hS : 2 * h ≤ S) :
    (k - 1 : ℕ) / ((U ^ h : ℕ) : ℝ) + vdError (k - 1) (U ^ h) (U ^ S) +
        1 / (2 * ((U ^ S : ℕ) : ℝ) * ((U : ℝ) ^ h / (U : ℝ) ^ S)) ≤
      ((k - 1 : ℕ) + 6 * ((2 : ℝ) ^ (k - 1) - 1) + 1) / (U : ℝ) ^ h := by
  have hUr : (1 : ℝ) ≤ U := by exact_mod_cast hU
  have hUpos : (0 : ℝ) < U := by linarith
  have hpow : ((U : ℝ) ^ h) ^ 2 ≤ (U : ℝ) ^ S := by
    rw [← pow_mul, Nat.mul_comm h 2]
    exact pow_le_pow_right₀ hUr hS
  have hratio : (U : ℝ) ^ h / (U : ℝ) ^ S ≤ 1 / (U : ℝ) ^ h := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    simpa only [one_mul, pow_two] using hpow
  have hexact : 1 / (2 * (U : ℝ) ^ S * ((U : ℝ) ^ h / (U : ℝ) ^ S)) =
      1 / (2 * (U : ℝ) ^ h) := by field_simp
  simp only [Nat.cast_pow, vdError]
  rw [hexact]
  have hcoeff : (0 : ℝ) ≤ 6 * ((2 : ℝ) ^ (k - 1) - 1) := by
    have hp : (1 : ℝ) ≤ 2 ^ (k - 1) := one_le_pow₀ (by norm_num)
    nlinarith
  have hbound := mul_le_mul_of_nonneg_left hratio hcoeff
  have hhalf : 1 / (2 * (U : ℝ) ^ h) ≤ 1 / (U : ℝ) ^ h := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [pow_pos hUpos h]
  calc
    _ ≤ (k - 1 : ℕ) / (U : ℝ) ^ h +
        (6 * ((2 : ℝ) ^ (k - 1) - 1)) / (U : ℝ) ^ h + 1 / (U : ℝ) ^ h := by
      convert add_le_add (add_le_add (le_refl ((k - 1 : ℕ) / (U : ℝ) ^ h)) hbound) hhalf using 1 <;>
        ring
    _ = _ := by ring

end GelfondSarnak.Recurrence
