import GelfondSarnak.Targets.Common
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Algebra.BigOperators.Module

/-! Elementary prime bounds, prime-power removal, and summation by parts. -/

set_option autoImplicit false

open scoped BigOperators

namespace GelfondSarnak
namespace Arithmetic

noncomputable section

/-- The prime count used here agrees with Mathlib's. -/
theorem primeCount_eq_primeCounting (N : ℕ) : Targets.primeCount N = Nat.primeCounting N := by
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Icc_one]
  rfl

private theorem log_succ_increment_le (x : ℝ) (hx : 0 ≤ x) :
    Real.log (x + 2) ≤ Real.log (x + 1) + 1 / (x + 1) := by
  have hdiv : 0 < (x + 2) / (x + 1) := div_pos (by linarith) (by linarith)
  have h := Real.log_le_sub_one_of_pos hdiv
  rw [Real.log_div (by linarith : x + 2 ≠ 0) (by linarith : x + 1 ≠ 0)] at h
  have hratio : (x + 2) / (x + 1) - 1 = 1 / (x + 1) := by field_simp; ring
  rw [hratio] at h
  linarith

private theorem log_nat_succ_le (N : ℕ) (hN : 3 ≤ N) :
    Real.log ((N : ℝ) + 1) ≤ (2 / 3 : ℝ) * (N : ℝ) * Real.log 2 := by
  induction N, hN using Nat.le_induction with
  | base =>
    norm_num only [Nat.cast_ofNat]
    have hfour : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    norm_num [hfour]
  | succ N hN ih =>
    have hNreal : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hinv : 1 / ((N : ℝ) + 1) ≤ (1 / 4 : ℝ) := by
      apply one_div_le_one_div_of_le (by norm_num)
      linarith
    have hlogtwo : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at h ⊢
      exact h
    have hinc := log_succ_increment_le (N : ℝ) (Nat.cast_nonneg N)
    push_cast
    convert le_trans hinc (show Real.log ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) ≤
      (2 / 3 : ℝ) * ((N : ℝ) + 1) * Real.log 2 by nlinarith) using 1 <;> congr 1 <;> ring

/-- Paper: a:glob-prime-bounds. A completely explicit Chebyshev lower bound. -/
theorem primeCount_lower (N : ℕ) (hN : 3 ≤ N) :
    (Real.log 2 / 3) * (N : ℝ) / Real.log (N : ℝ) ≤ (Targets.primeCount N : ℝ) := by
  rw [primeCount_eq_primeCounting]
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  apply le_trans _ (Chebyshev.pi_ge N)
  apply div_le_div_of_nonneg_right _ hlog.le
  have h := log_nat_succ_le N hN
  nlinarith

/-- Paper: a:glob-prime-bounds. A completely explicit Chebyshev upper bound. -/
theorem primeCount_upper (N : ℕ) (hN : 3 ≤ N) :
    (Targets.primeCount N : ℝ) ≤ (2 * Real.log 4 + 2) * (N : ℝ) / Real.log (N : ℝ) := by
  rw [primeCount_eq_primeCounting]
  have hNreal : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos hNreal
  have hupper := Chebyshev.pi_le_log4_mul_div hNreal
  rw [Nat.floor_natCast, Real.log_sqrt (Nat.cast_nonneg N)] at hupper
  have hlogroot : Real.log (N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
    have h := Real.log_le_rpow_div (Nat.cast_nonneg N) (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at h
    linarith
  have hroot : Real.sqrt (N : ℝ) ≤ 2 * (N : ℝ) / Real.log (N : ℝ) := by
    apply (le_div_iff₀ hlog).mpr
    have hmul := mul_le_mul_of_nonneg_left hlogroot (Real.sqrt_nonneg (N : ℝ))
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg N)]
  calc
    _ ≤ Real.log 4 * (N : ℝ) / (Real.log (N : ℝ) / 2) + Real.sqrt (N : ℝ) := hupper
    _ ≤ Real.log 4 * (N : ℝ) / (Real.log (N : ℝ) / 2) +
        2 * (N : ℝ) / Real.log (N : ℝ) := add_le_add (le_refl _) hroot
    _ = _ := by field_simp

/-- Paper: a:glob-prime-bounds. The two elementary prime-counting bounds
hold from `N = 3`, with no prime number theorem or GRH input. -/
theorem elementaryPrimeBounds : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ N : ℕ, 3 ≤ N → c * (N : ℝ) / Real.log (N : ℝ) ≤ (Targets.primeCount N : ℝ) ∧
      (Targets.primeCount N : ℝ) ≤ C * (N : ℝ) / Real.log (N : ℝ) := by
  refine ⟨Real.log 2 / 3, 2 * Real.log 4 + 2, by positivity, by positivity, ?_⟩
  intro N hN
  exact ⟨primeCount_lower N hN, primeCount_upper N hN⟩

/-- The weighted von Mangoldt sum over positive integers. -/
def mangoldtSum (f : ℕ → ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * f n

/-- The weighted logarithmic prime sum over the same range. -/
def primeLogSum (f : ℕ → ℂ) (N : ℕ) : ℂ :=
  ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (Real.log (p : ℝ) : ℂ) * f p

/-- Exact separation of prime and higher-prime-power contributions. -/
theorem mangoldtSum_sub_primeLogSum (f : ℕ → ℂ) (N : ℕ) :
    mangoldtSum f N - primeLogSum f N =
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n),
        (ArithmeticFunction.vonMangoldt n : ℂ) * f n := by
  classical
  unfold mangoldtSum primeLogSum
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : Nat.Prime n
  · simp [hn, ArithmeticFunction.vonMangoldt_apply_prime hn]
  · simp [hn]

/-- Paper: a:weight-transfer, master:B.
Removing all higher prime powers costs at most `2 * sqrt N * log N` for
every function of modulus at most one, uniformly in any encoded cutoff. -/
theorem higherPrimePowers_error (f : ℕ → ℂ) (N : ℕ) (hN : 1 ≤ N)
    (bounded : ∀ n : ℕ, ‖f n‖ ≤ 1) :
    ‖mangoldtSum f N - primeLogSum f N‖ ≤
      2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
  classical
  have hinterval : Finset.Ioc 0 N = Finset.Icc 1 N := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  rw [mangoldtSum_sub_primeLogSum]
  calc
    _ ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n),
        ‖(ArithmeticFunction.vonMangoldt n : ℂ) * f n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n),
        ArithmeticFunction.vonMangoldt n := by
      apply Finset.sum_le_sum
      intro n _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (bounded n)
    _ = Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ) := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, hinterval]
    _ ≤ _ := Chebyshev.psi_sub_theta_le (by exact_mod_cast hN)

/-- Paper: a:weight-transfer, finite partial summation.
The exact identity allows every subinterval estimate to be retained. -/
theorem finite_partial_summation (weight : ℕ → ℝ) (f : ℕ → ℂ) (N : ℕ) :
    (∑ n ∈ Finset.range N, weight n • f n) =
      weight (N - 1) • (∑ n ∈ Finset.range N, f n) -
        ∑ n ∈ Finset.range (N - 1), (weight (n + 1) - weight n) •
          (∑ j ∈ Finset.range (n + 1), f j) :=
  Finset.sum_range_by_parts weight f N

/-- Paper: a:weight-transfer, analytic partial summation.
This is the standard Abel identity, with all differentiability and
integrability requirements explicit. -/
theorem integral_partial_summation (coefficients : ℕ → ℂ) (weight : ℝ → ℂ)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    (differentiable : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ weight t)
    (integrable : MeasureTheory.IntegrableOn (deriv weight) (Set.Icc a b)) :
    (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, weight k * coefficients k) =
      weight b * (∑ k ∈ Finset.Icc 0 ⌊b⌋₊, coefficients k) -
        weight a * (∑ k ∈ Finset.Icc 0 ⌊a⌋₊, coefficients k) -
        ∫ t in Set.Ioc a b, deriv weight t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, coefficients k :=
  sum_mul_eq_sub_sub_integral_mul coefficients ha hab differentiable integrable

end
end Arithmetic
end GelfondSarnak
