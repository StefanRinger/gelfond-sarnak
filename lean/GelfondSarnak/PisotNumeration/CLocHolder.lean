import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field

/-!
# Hölder over the bounded data mass and fixed roots

Elementary inequalities for the paper, c:pisot-local (proof): "Hölder over the bounded data mass
and the fixed number of copies gives the assertion."
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

/-- `(∑ m X)^p ≤ (∑ m)^{p−1} ∑ m X^p` for nonnegative weights and values. -/
theorem cloc_holder {ι : Type} [Fintype ι] (m X : ι → ℝ) (hm : ∀ i, 0 ≤ m i)
    (hX : ∀ i, 0 ≤ X i) (p : ℕ) (hp : 1 ≤ p) :
    (∑ i, m i * X i) ^ p ≤ (∑ i, m i) ^ (p - 1) * ∑ i, m i * X i ^ p := by
  set M := ∑ i, m i
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ => hm i
  rcases hM0.lt_or_eq with hM | hM
  · have hw : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ m i / M := fun i _ => div_nonneg (hm i) hM.le
    have hw' : ∑ i, m i / M = 1 := by rw [← Finset.sum_div, div_self hM.ne']
    have h := Real.pow_arith_mean_le_arith_mean_pow Finset.univ (fun i => m i / M) X hw hw'
      (fun i _ => hX i) p
    have e1 : ∑ i, m i / M * X i = M⁻¹ * ∑ i, m i * X i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; field_simp
    have e2 : ∑ i, m i / M * X i ^ p = M⁻¹ * ∑ i, m i * X i ^ p := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; field_simp
    rw [e1, e2, mul_pow] at h
    have hMp : M ^ p = M ^ (p - 1) * M := by
      rw [← pow_succ]; congr 1; omega
    have hMp0 : 0 < M ^ p := pow_pos hM p
    calc (∑ i, m i * X i) ^ p = M ^ p * ((M⁻¹) ^ p * (∑ i, m i * X i) ^ p) := by
          rw [inv_pow, ← mul_assoc, mul_inv_cancel₀ hMp0.ne', one_mul]
      _ ≤ M ^ p * (M⁻¹ * ∑ i, m i * X i ^ p) := mul_le_mul_of_nonneg_left h hMp0.le
      _ = M ^ (p - 1) * ∑ i, m i * X i ^ p := by
          rw [hMp, mul_assoc, ← mul_assoc M, mul_inv_cancel₀ hM.ne', one_mul]
  · have hz : ∀ i, m i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hm i)).1 hM.symm i (Finset.mem_univ _)
    simp only [hz, zero_mul, Finset.sum_const_zero, mul_zero]
    exact le_of_eq (zero_pow (by omega))

/-- Taking a fixed root: `y^p ≤ K Q^{-a}` gives `y ≤ K^{1/p} Q^{-a/p}`. -/
theorem cloc_root {y K Q a : ℝ} (hy : 0 ≤ y) (hK : 0 ≤ K) (hQ : 0 < Q) {p : ℕ} (hp : 1 ≤ p)
    (h : y ^ p ≤ K * Q ^ (-a)) : y ≤ K ^ (1 / (p : ℝ)) * Q ^ (-(a / p)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have h1 : y = (y ^ p) ^ (1 / (p : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy, mul_one_div_cancel hp0.ne', Real.rpow_one]
  rw [h1]
  calc (y ^ p) ^ (1 / (p : ℝ)) ≤ (K * Q ^ (-a)) ^ (1 / (p : ℝ)) :=
        Real.rpow_le_rpow (pow_nonneg hy p) h (by positivity)
    _ = K ^ (1 / (p : ℝ)) * Q ^ (-(a / p)) := by
        rw [Real.mul_rpow hK (Real.rpow_nonneg hQ.le _), ← Real.rpow_mul hQ.le]
        congr 2
        ring

/-- Absorbing a constant: `a ≤ Q`, `Q ≥ 1`, `e ≥ 1` give `a Q^{-(x+e)} ≤ Q^{-x}`. -/
theorem cloc_absorb {a Q : ℝ} (hQ : 1 ≤ Q) (ha : a ≤ Q) (x e : ℝ) (he : 1 ≤ e) :
    a * Q ^ (-(x + e)) ≤ Q ^ (-x) := by
  have hQ0 : 0 < Q := by linarith
  have e1 : Q ^ (-(x + e)) = Q ^ (-x) * Q ^ (-e) := by
    rw [← Real.rpow_add hQ0]; ring_nf
  rw [e1, ← mul_assoc, mul_comm a, mul_assoc]
  refine mul_le_of_le_one_right (Real.rpow_nonneg hQ0.le _) ?_
  have h2 : Q ^ (-e) ≤ Q ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ (by linarith)
  rw [Real.rpow_neg_one] at h2
  by_cases ha0 : a ≤ 0
  · nlinarith [Real.rpow_nonneg hQ0.le (-e)]
  · push Not at ha0
    calc a * Q ^ (-e) ≤ a * Q⁻¹ := mul_le_mul_of_nonneg_left h2 ha0.le
      _ ≤ Q * Q⁻¹ := mul_le_mul_of_nonneg_right ha (inv_nonneg.2 hQ0.le)
      _ = 1 := mul_inv_cancel₀ hQ0.ne'

/-- `Q^{-b} ≤ Q^{-a}` for `a ≤ b`, `Q ≥ 1`. -/
theorem cloc_rpow_anti {Q a b : ℝ} (hQ : 1 ≤ Q) (hab : a ≤ b) : Q ^ (-b) ≤ Q ^ (-a) :=
  Real.rpow_le_rpow_of_exponent_le hQ (by linarith)

/-- `X^{2^{A'}} ≤ X^{2^A}` for `0 ≤ X ≤ 1`, `A ≤ A'`. -/
theorem cloc_pow_two_mono {X : ℝ} (h0 : 0 ≤ X) (h1 : X ≤ 1) {A A' : ℕ} (h : A ≤ A') :
    X ^ (2 ^ A') ≤ X ^ (2 ^ A) :=
  pow_le_pow_of_le_one h0 h1 (Nat.pow_le_pow_right (by norm_num) h)

end GelfondSarnak.PisotNumeration
