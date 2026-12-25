/- Adapted from `LambertDigits`: LargeHeightPeriodic.lean. Commit
c71cbfc0124c4b0a50bb669d94f092af56ac11f6; Apache-2.0. See THIRD_PARTY.md. -/
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr

/-!
# Bounded periodic partial sums after subtracting the mean

The formulation treats principal and nonprincipal characters together.
It is the elementary input to analytic continuation by partial summation.
-/

set_option autoImplicit false

noncomputable section
open Finset
open scoped BigOperators

namespace GelfondSarnak.GRH

def periodsMean (q : ℕ) (f : ℕ → ℂ) : ℂ :=
  (∑ n ∈ Finset.range q, f n) / (q : ℂ)

/-- Paper: a:grh-progression, an analytic or arithmetic proof component. -/
theorem sum_range_periodic_mul {q : ℕ} {f : ℕ → ℂ}
    (hf : Function.Periodic f q) (m : ℕ) :
    (∑ n ∈ Finset.range (m * q), f n) = (m : ℂ) * ∑ n ∈ Finset.range q, f n := by
  induction m with
  | zero => simp
  | succ m hm =>
    rw [Nat.succ_mul, Finset.sum_range_add, hm]
    have hp : (∑ n ∈ Finset.range q, f (m * q + n)) = ∑ n ∈ Finset.range q, f n := by
      apply Finset.sum_congr rfl
      intro n hn
      simpa only [Nat.add_comm, Nat.cast_id] using hf.nat_mul m n
    rw [hp]
    push_cast
    ring

/-- Paper: a:grh-progression, an analytic or arithmetic proof component. -/
theorem sum_range_periodic_div_mod {q : ℕ} {f : ℕ → ℂ}
    (hf : Function.Periodic f q) (n : ℕ) :
    (∑ k ∈ Finset.range n, f k) =
      ((n / q : ℕ) : ℂ) * (∑ k ∈ Finset.range q, f k) +
        ∑ k ∈ Finset.range (n % q), f k := by
  calc
    _ = ∑ k ∈ Finset.range ((n / q) * q + n % q), f k := by
      rw [Nat.mul_comm (n / q) q, Nat.div_add_mod]
    _ = _ := by
      rw [Finset.sum_range_add, sum_range_periodic_mul hf]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      simpa only [Nat.add_comm, Nat.cast_id] using hf.nat_mul (n / q) k

/-- Paper: a:grh-progression, an analytic or arithmetic proof component. -/
theorem norm_sum_range_le_card {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (n : ℕ) :
    ‖∑ k ∈ Finset.range n, f k‖ ≤ (n : ℝ) := by
  calc
    _ ≤ ∑ k ∈ Finset.range n, ‖f k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun k _ => hf k
    _ = _ := by simp

/-- Paper: a:grh-progression, an analytic or arithmetic proof component. -/
theorem norm_periods_mean_le_one {q : ℕ} (hq : 1 ≤ q) {f : ℕ → ℂ}
    (hf : ∀ n, ‖f n‖ ≤ 1) : ‖periodsMean q f‖ ≤ 1 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (Nat.zero_lt_of_lt hq)
  rw [periodsMean, norm_div, Complex.norm_natCast, div_le_one hq0]
  exact norm_sum_range_le_card hf q

/-- Paper: a:grh-progression, an analytic or arithmetic proof component. -/
theorem periodic_sum_sub_mean_eq_remainder {q : ℕ} (hq : 1 ≤ q)
    {f : ℕ → ℂ} (hf : Function.Periodic f q) (n : ℕ) :
    (∑ k ∈ Finset.range n, f k) - (n : ℂ) * periodsMean q f =
      (∑ k ∈ Finset.range (n % q), f k) - ((n % q : ℕ) : ℂ) * periodsMean q f := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hq)
  have hn : (n : ℂ) = ((n / q : ℕ) : ℂ) * q + ((n % q : ℕ) : ℂ) := by
    exact_mod_cast (show n = n / q * q + n % q by
      simpa only [Nat.mul_comm] using (Nat.div_add_mod n q).symm)
  rw [sum_range_periodic_div_mod hf, hn, periodsMean]
  field_simp [hq0]
  <;> ring

/-- Paper: a:grh-progression, an analytic or arithmetic proof component. -/
theorem norm_periodic_sum_sub_mean_le {q : ℕ} (hq : 1 ≤ q)
    {f : ℕ → ℂ} (hf : Function.Periodic f q) (hbound : ∀ n, ‖f n‖ ≤ 1) (n : ℕ) :
    ‖(∑ k ∈ Finset.range n, f k) - (n : ℂ) * periodsMean q f‖ ≤ 2 * (q : ℝ) := by
  rw [periodic_sum_sub_mean_eq_remainder hq hf]
  have hr : ((n % q : ℕ) : ℝ) ≤ q := by
    exact_mod_cast (Nat.mod_lt n (Nat.zero_lt_of_lt hq)).le
  calc
    _ ≤ ‖∑ k ∈ Finset.range (n % q), f k‖ +
        ‖((n % q : ℕ) : ℂ) * periodsMean q f‖ := norm_sub_le _ _
    _ ≤ ((n % q : ℕ) : ℝ) + ((n % q : ℕ) : ℝ) := by
      apply add_le_add (norm_sum_range_le_card hbound _)
      rw [norm_mul, Complex.norm_natCast]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (norm_periods_mean_le_one hq hbound)
    _ ≤ _ := by linarith

/-- Paper: a:grh-progression.
The real floor discrepancy costs at most one additional unit. -/
theorem norm_periodic_real_sum_sub_mean_le {q : ℕ} (hq : 1 ≤ q)
    {f : ℕ → ℂ} (hf : Function.Periodic f q) (hbound : ∀ n, ‖f n‖ ≤ 1)
    {x : ℝ} (hx : 0 ≤ x) :
    ‖(∑ k ∈ Finset.range ⌊x⌋₊, f k) - (x : ℂ) * periodsMean q f‖ ≤
      2 * (q : ℝ) + 1 := by
  have hfloor : ‖((⌊x⌋₊ : ℝ) : ℂ) - (x : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le hx))]
    have h := Nat.lt_floor_add_one x
    linarith
  calc
    _ = ‖((∑ k ∈ Finset.range ⌊x⌋₊, f k) - (⌊x⌋₊ : ℂ) * periodsMean q f) +
        (((⌊x⌋₊ : ℝ) : ℂ) - (x : ℂ)) * periodsMean q f‖ := by
      push_cast
      congr 1
      ring
    _ ≤ ‖(∑ k ∈ Finset.range ⌊x⌋₊, f k) - (⌊x⌋₊ : ℂ) * periodsMean q f‖ +
        ‖(((⌊x⌋₊ : ℝ) : ℂ) - (x : ℂ)) * periodsMean q f‖ := norm_add_le _ _
    _ ≤ _ := by
      apply add_le_add (norm_periodic_sum_sub_mean_le hq hf hbound _)
      rw [norm_mul]
      exact (mul_le_mul hfloor (norm_periods_mean_le_one hq hbound)
        (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)


end GelfondSarnak.GRH
