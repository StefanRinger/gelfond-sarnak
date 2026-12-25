module

public import GelfondSarnak.Local.TaylorCoefficients
public import GelfondSarnak.Local.FormalEvaluation
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

/-! # Exact propagation of high-order returns across a tree edge -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Local

open Classical Polynomial Parameters
open scoped BigOperators

/-- Paper: `b:sp-aff`, a shifted coefficient is the exact finite binomial expansion through the
original degree bound. -/
theorem taylor_coeff_sum (P : ℝ[X]) {s : ℕ} (hP : P.natDegree ≤ s) (R : ℝ) (i : ℕ) :
    (taylor R P).coeff i =
      ∑ j ∈ Finset.range (s - i + 1), ((j + i).choose i : ℝ) * P.coeff (j + i) * R ^ j := by
  rw [taylor_coeff, eval_eq_sum_range' (show (hasseDeriv i P).natDegree < s - i + 1 by
    have hh := (natDegree_hasseDeriv_le P i).trans (Nat.sub_le_sub_right hP i)
    omega)]
  simp only [hasseDeriv_coeff]

/-- The polynomial at a child, before extracting any integer coefficients. -/
def childTaylor (P : ℝ[X]) (R : ℤ) (l : ℕ) : ℝ[X] := (taylor (R : ℝ) P).comp (C (l : ℝ) * X)

/-- Paper: `b:sp-aff`, one child translation is exactly the original translated and scaled
polynomial. -/
theorem childTaylor_scaledTaylor (P : ℝ[X]) (z D M : ℝ) (R : ℤ) (l : ℕ) :
    childTaylor (scaledTaylor P z D M) R l = scaledTaylor P (z + D * (R : ℝ)) (D * (l : ℝ)) M := by
  apply Polynomial.funext
  intro y
  simp only [childTaylor, eval_comp, eval_mul, eval_C, eval_X, taylor_eval, scaledTaylor_eval]
  congr 1
  ring

/-- Paper: `b:sp-aff`, the current-order term is separated exactly from all inherited higher orders.
-/
theorem childTaylor_coeff_split (P : ℝ[X]) {s : ℕ} (hP : P.natDegree ≤ s)
    (R : ℤ) (l i : ℕ) :
    (childTaylor P R l).coeff i = P.coeff i * (l : ℝ) ^ i +
      ∑ j ∈ Finset.range (s - i),
        (((j + 1 + i).choose i : ℝ) * P.coeff (j + 1 + i) * (R : ℝ) ^ (j + 1)) * (l : ℝ) ^ i := by
  rw [childTaylor, comp_C_mul_X_coeff, taylor_coeff_sum P hP, Finset.sum_range_succ']
  simp only [Nat.zero_add, Nat.choose_self, Nat.cast_one, one_mul, pow_zero, mul_one, add_mul, Finset.sum_mul]
  rw [add_comm]

/-- Paper: `b:sp-aff`, a new current-order return and inherited higher returns propagate together
with an explicit finite binomial loss. -/
theorem childTaylor_return_bound (P : ℝ[X]) {s i : ℕ} (hP : P.natDegree ≤ s) (hi : i ≤ s)
    (R : ℤ) (l : ℕ) {L U delta0 deltaHigh : ℝ}
    (hL : 1 ≤ L) (hU : 1 ≤ U) (hl : (l : ℝ) ≤ L) (hR : |(R : ℝ)| ≤ U)
    (hdelta : 0 ≤ deltaHigh)
    (hcurrent : circleNorm (P.coeff i * (l : ℝ) ^ i) ≤ delta0)
    (hhigher : ∀ r, i < r → r ≤ s → circleNorm (P.coeff r) ≤ deltaHigh) :
    circleNorm ((childTaylor P R l).coeff i) ≤
      delta0 + (s : ℝ) * (2 : ℝ) ^ s * L ^ s * U ^ s * deltaHigh := by
  rw [childTaylor_coeff_split P hP]
  apply (circleNorm_add_le _ _).trans
  apply add_le_add hcurrent
  apply (circleNorm_sum_le (Finset.range (s - i)) _).trans
  calc
    _ ≤ ∑ _j ∈ Finset.range (s - i), (2 : ℝ) ^ s * L ^ s * U ^ s * deltaHigh := by
      apply Finset.sum_le_sum
      intro j hj
      have hjs : j + 1 + i ≤ s := by have := Finset.mem_range.1 hj; omega
      have hjpos : i < j + 1 + i := by omega
      let n : ℤ := ((j + 1 + i).choose i : ℤ) * R ^ (j + 1) * (l : ℤ) ^ i
      have hchoose : (((j + 1 + i).choose i : ℕ) : ℝ) ≤ (2 : ℝ) ^ s := by
        exact_mod_cast (Nat.choose_le_two_pow (j + 1 + i) i).trans (Nat.pow_le_pow_right (by omega : 1 ≤ 2) hjs)
      have hRpow : |(R : ℝ)| ^ (j + 1) ≤ U ^ s :=
        (pow_le_pow_left₀ (abs_nonneg _) hR _).trans (pow_le_pow_right₀ hU (by omega))
      have hlpow : (l : ℝ) ^ i ≤ L ^ s :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hl _).trans (pow_le_pow_right₀ hL hi)
      have hn : |(n : ℝ)| ≤ (2 : ℝ) ^ s * L ^ s * U ^ s := by
        dsimp only [n]
        push_cast
        rw [abs_mul, abs_mul, abs_pow, abs_pow,
          abs_of_nonneg (Nat.cast_nonneg ((j + 1 + i).choose i) : (0 : ℝ) ≤ (j + 1 + i).choose i),
          abs_of_nonneg (Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
        have hh := mul_le_mul (mul_le_mul hchoose hRpow (by positivity) (by positivity)) hlpow (by positivity) (by positivity)
        simpa only [mul_assoc, mul_comm, mul_left_comm] using hh
      have hnorm := (circleNorm_int_mul_le n (P.coeff (j + 1 + i))).trans
        (mul_le_mul hn (hhigher _ hjpos hjs) (circleNorm_nonneg _) (by positivity))
      convert hnorm using 1
      congr 1
      dsimp only [n]
      push_cast
      ring
    _ = ((s - i : ℕ) : ℝ) * ((2 : ℝ) ^ s * L ^ s * U ^ s * deltaHigh) := by simp
    _ ≤ _ := by
      have hc : ((s - i : ℕ) : ℝ) ≤ s := by exact_mod_cast Nat.sub_le s i
      have hh := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (2 : ℝ) ^ s * L ^ s * U ^ s * deltaHigh)
      simpa only [mul_assoc] using hh

end GelfondSarnak.Local
