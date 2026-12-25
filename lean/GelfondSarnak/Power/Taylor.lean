import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Taylor
import GelfondSarnak.Power.DegreeGaps

/-! # Actual derivatives and Taylor remainders for nonintegral real powers -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PowerTransfer

open scoped BigOperators
open Set

/-- Paper: b:sp-analytic, b:sp-pbox. The falling coefficient of the actual power derivative. -/
def fallingCoefficient (c : ℝ) (k : ℕ) : ℝ := (descPochhammer ℝ k).eval c

/-- Paper: b:sp-pbox. The generalized real binomial coefficient. -/
def powerBinomial (c : ℝ) (k : ℕ) : ℝ := fallingCoefficient c k / k.factorial

/-- Paper: b:sp-pbox. The true Taylor polynomial in the local shift. -/
def powerTaylor (c : ℝ) (s : ℕ) (x z : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (s + 1), powerBinomial c j * x ^ (c - j) * z ^ j

/-- Paper: b:sp-analytic. The exact iterated derivative is taken from the real power function
itself. -/
theorem iteratedDeriv_power (c x : ℝ) (k : ℕ) :
    iteratedDeriv k (fun y : ℝ => y ^ c) x = fallingCoefficient c k * x ^ (c - k) := by
  rw [iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const]
  rfl

/-- Paper: b:sp-analytic. Every fixed-order falling coefficient is nonzero for a nonintegral
exponent. -/
theorem fallingCoefficient_ne_zero {c : ℝ} (hc : c ∉ Set.range (Int.cast : ℤ → ℝ)) (k : ℕ) :
    fallingCoefficient c k ≠ 0 := by
  unfold fallingCoefficient
  rw [descPochhammer_eval_eq_prod_range]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  apply sub_ne_zero.mpr
  intro heq
  apply hc
  refine ⟨(j : ℤ), ?_⟩
  simpa only [Int.cast_natCast] using heq.symm

/-- Paper: b:sp-analytic. The derivative cannot vanish anywhere on the positive half-line. -/
theorem iteratedDeriv_power_ne_zero {c x : ℝ}
    (hc : c ∉ Set.range (Int.cast : ℤ → ℝ)) (hx : 0 < x) (k : ℕ) :
    iteratedDeriv k (fun y : ℝ => y ^ c) x ≠ 0 := by
  rw [iteratedDeriv_power]
  exact mul_ne_zero (fallingCoefficient_ne_zero hc k) (Real.rpow_pos_of_pos hx _).ne'

/-- Paper: b:sp-analytic. Every derivative has the same sign at all positive arguments. -/
theorem iteratedDeriv_power_same_sign {c x y : ℝ}
    (hc : c ∉ Set.range (Int.cast : ℤ → ℝ)) (hx : 0 < x) (hy : 0 < y) (k : ℕ) :
    0 < iteratedDeriv k (fun z : ℝ => z ^ c) x * iteratedDeriv k (fun z : ℝ => z ^ c) y := by
  rw [iteratedDeriv_power, iteratedDeriv_power]
  have hsq := sq_pos_of_ne_zero (fallingCoefficient_ne_zero hc k)
  have hp := mul_pos (Real.rpow_pos_of_pos hx (c - k)) (Real.rpow_pos_of_pos hy (c - k))
  nlinarith [mul_pos hsq hp]

/-- Paper: b:sp-pbox. The Taylor model has the exact original constant value. -/
theorem powerTaylor_zero (c : ℝ) (s : ℕ) (x : ℝ) : powerTaylor c s x 0 = x ^ c := by
  unfold powerTaylor
  rw [Finset.sum_eq_single 0]
  · simp [powerBinomial, fallingCoefficient]
  · intro j hj hj0
    rw [zero_pow hj0, mul_zero]
  · intro hn
    exact False.elim (hn (Finset.mem_range.mpr (Nat.zero_lt_succ s)))

/-- Paper: b:sp-pbox. The explicit local polynomial is exactly Mathlib's Taylor evaluation on its
original interval. -/
theorem powerTaylor_eq_taylorWithin {c x z : ℝ} (s : ℕ) (hx : 0 < x)
    (hz : z ≠ 0) :
    powerTaylor c s x z = taylorWithinEval (fun y : ℝ => y ^ c) s (uIcc x (x + z)) x (x + z) := by
  rw [taylor_within_apply]
  unfold powerTaylor
  apply Finset.sum_congr rfl
  intro j hj
  have hne : x ≠ x + z := by intro h; apply hz; linarith
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
    (Real.contDiffAt_rpow_const_of_ne hx.ne') left_mem_uIcc, iteratedDeriv_power]
  simp only [add_sub_cancel_left, smul_eq_mul, powerBinomial]
  ring

/-- Paper: b:sp-pbox. Lagrange's remainder for the genuine power and the explicitly defined Taylor
coefficients. -/
theorem powerTaylor_lagrange {c x z : ℝ} (s : ℕ) (hx : 0 < x) (hxz : 0 < x + z)
    (hz : z ≠ 0) :
    ∃ y ∈ uIoo x (x + z), (x + z) ^ c - powerTaylor c s x z =
      fallingCoefficient c (s + 1) * y ^ (c - (s + 1 : ℕ)) * z ^ (s + 1) / (s + 1).factorial := by
  have hpositive : ∀ y ∈ uIcc x (x + z), 0 < y := by
    intro y hy
    exact (lt_min hx hxz).trans_le hy.1
  have hcont : ContDiffOn ℝ (s + 1) (fun y : ℝ => y ^ c) (uIcc x (x + z)) := by
    intro y hy
    exact (Real.contDiffAt_rpow_const_of_ne (hpositive y hy).ne').contDiffWithinAt
  have hne : x ≠ x + z := by intro h; apply hz; linarith
  obtain ⟨y, hy, heq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne hcont
  refine ⟨y, hy, ?_⟩
  rw [← powerTaylor_eq_taylorWithin s hx hz, iteratedDeriv_power] at heq
  simpa only [add_sub_cancel_left] using heq

/-- Paper: b:sp-analytic. A power on a fixed multiplicative box is bounded by the larger endpoint
power. -/
theorem rpow_in_box_bound {Y x : ℝ} (hY : 0 < Y) (hxlow : Y / 2 ≤ x) (hxhigh : x ≤ 4 * Y)
    (a : ℝ) :
    x ^ a ≤ max ((1 / 2 : ℝ) ^ a) ((4 : ℝ) ^ a) * Y ^ a := by
  by_cases ha : 0 ≤ a
  · have h := Real.rpow_le_rpow (by linarith : 0 ≤ x) hxhigh ha
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hY.le] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hY.le a))
  · have h := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < Y / 2) hxlow (le_of_not_ge ha)
    have heq : Y / 2 = (1 / 2 : ℝ) * Y := by ring
    rw [heq, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hY.le] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hY.le a))

/-- Paper: b:sp-pbox. An explicit fixed Taylor-remainder constant. -/
def taylorRemainderConstant (c : ℝ) (s : ℕ) : ℝ :=
  |fallingCoefficient c (s + 1)| *
    max ((1 / 2 : ℝ) ^ (c - (s + 1 : ℕ))) ((4 : ℝ) ^ (c - (s + 1 : ℕ))) / (s + 1).factorial

/-- Paper: b:sp-pbox. The actual Taylor remainder is bounded uniformly across the whole dyadic box
and both signs of the local shift. -/
theorem powerTaylor_remainder_bound {c Y x z : ℝ} (s : ℕ) (hY : 0 < Y)
    (hxlow : Y ≤ x) (hxhigh : x ≤ 3 * Y) (hzsize : |z| ≤ Y / 2) :
    |(x + z) ^ c - powerTaylor c s x z| ≤
      taylorRemainderConstant c s * Y ^ (c - (s + 1 : ℕ)) * |z| ^ (s + 1) := by
  have hx : 0 < x := hY.trans_le hxlow
  have hzlo : -Y / 2 ≤ z := by have := (abs_le.mp hzsize).1; linarith
  have hzhi : z ≤ Y / 2 := (abs_le.mp hzsize).2
  have hxz : 0 < x + z := by linarith
  by_cases hz : z = 0
  · subst z
    simp only [add_zero, powerTaylor_zero, sub_self, abs_zero, zero_pow (Nat.succ_ne_zero s), mul_zero]
    exact le_rfl
  obtain ⟨y, hy, heq⟩ := powerTaylor_lagrange s hx hxz hz
  have hybounds : Y / 2 ≤ y ∧ y ≤ 4 * Y := by
    have hy' : y ∈ uIcc x (x + z) := ⟨hy.1.le, hy.2.le⟩
    have hlow : Y / 2 ≤ min x (x + z) := le_min (by linarith) (by linarith)
    have hhigh : max x (x + z) ≤ 4 * Y := max_le (by linarith) (by linarith)
    exact ⟨hlow.trans hy'.1, hy'.2.trans hhigh⟩
  have hypos : 0 < y := (by positivity : 0 < Y / 2).trans_le hybounds.1
  have hpow := rpow_in_box_bound hY hybounds.1 hybounds.2 (c - (s + 1 : ℕ))
  rw [heq, abs_div, abs_mul, abs_mul, abs_pow,
    abs_of_nonneg (Real.rpow_nonneg hypos.le _), Nat.abs_cast]
  have hfac : (0 : ℝ) < (s + 1).factorial := by exact_mod_cast Nat.factorial_pos (s + 1)
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow (abs_nonneg (fallingCoefficient c (s + 1))))
    (pow_nonneg (abs_nonneg z) (s + 1))
  have h' := div_le_div_of_nonneg_right h hfac.le
  convert h' using 1 <;> unfold taylorRemainderConstant <;> ring

end GelfondSarnak.PowerTransfer
