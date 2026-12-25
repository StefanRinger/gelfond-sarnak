module

public import GelfondSarnak.Parameters.WeylBudgets

@[expose] public section

/-! # Exact integer frequencies created by the nonzero Weyl differences -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Parameters

open Classical Filter Targets
open scoped BigOperators

/-- The positive integer multiplier produced by the top Weyl derivative. -/
def differenceFactor (degree : ℕ) (differences : Fin (degree - 1) → ℕ) : ℕ :=
  degree.factorial * ∏ j, differences j

/-- Paper: `b:sp-inherit`, the differencing multiplier is positive whenever each sampled difference
is nonzero. -/
theorem differenceFactor_pos (s : ℕ) (h : Fin (s - 1) → ℕ) (hh : ∀ j, 1 ≤ h j) :
    0 < differenceFactor s h :=
  Nat.mul_pos (Nat.factorial_pos s) (Finset.prod_pos (fun j _ => hh j))

/-- Paper: `b:sp-inherit`, the exact integer differencing multiplier has the elementary product
bound. -/
theorem differenceFactor_le (s B : ℕ) (h : Fin (s - 1) → ℕ) (hh : ∀ j, h j ≤ B) :
    differenceFactor s h ≤ s.factorial * B ^ (s - 1) := by
  apply Nat.mul_le_mul_left
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    Finset.prod_le_prod' (fun j (_ : j ∈ (Finset.univ : Finset (Fin (s - 1)))) => hh j)

/-- Paper: `b:sp-root`, the second Fourier index stays nonzero after every nonzero differencing
product. -/
theorem differenceFrequency_ne_zero (s : ℕ) (h : Fin (s - 1) → ℕ) (hh : ∀ j, 1 ≤ h j)
    {l t : ℤ} (hl : l ≠ 0) (ht : t ≠ 0) :
    (differenceFactor s h : ℤ) * l * t ≠ 0 := by
  have hf : (differenceFactor s h : ℤ) ≠ 0 := by exact_mod_cast (differenceFactor_pos s h hh).ne'
  exact mul_ne_zero (mul_ne_zero hf hl) ht

/-- Paper: `b:sp-root`, the original mixed root test equals the leading coefficient produced by
differencing. -/
theorem differenceFrequency_identity (s : ℕ) (h : Fin (s - 1) → ℕ) (alpha beta : ℝ) (i l t : ℤ) :
    (s.factorial : ℝ) * ((l : ℝ) * (t : ℝ) * beta + (i : ℝ) * alpha) * ∏ j, (h j : ℝ) =
      (((differenceFactor s h : ℤ) * i : ℤ) : ℝ) * alpha +
        (((differenceFactor s h : ℤ) * l * t : ℤ) : ℝ) * beta := by
  simp only [differenceFactor, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_prod, Int.cast_prod]
  ring

/-- Paper: `b:sp-inherit`, all actual integer indices lie inside the required power range after a
fixed exponent margin. -/
theorem eventually_differenceFrequency_bound (s : ℕ) {nu lambda a b limit : ℝ}
    (hmargin : nu * lambda * (s - 1 : ℕ) + a + b < limit) :
    ∀ᶠ N : ℝ in atTop, ∀ h : Fin (s - 1) → ℕ,
      (∀ j, h j ≤ ⌊N ^ (nu * lambda)⌋₊) → ∀ l t : ℤ,
      |(l : ℝ)| ≤ N ^ a → |(t : ℝ)| ≤ N ^ b →
        |(((differenceFactor s h : ℤ) * l * t : ℤ) : ℝ)| ≤ N ^ limit := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_const_mul_rpow_le (s.factorial : ℝ) hmargin] with N hN hbudget
  intro h hh l t hl ht
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hfactor : (differenceFactor s h : ℝ) ≤
      (s.factorial : ℝ) * N ^ (nu * lambda * (s - 1 : ℕ)) := by
    have hn : (differenceFactor s h : ℝ) ≤ (s.factorial : ℝ) * (⌊N ^ (nu * lambda)⌋₊ : ℝ) ^ (s - 1) := by
      exact_mod_cast differenceFactor_le s ⌊N ^ (nu * lambda)⌋₊ h hh
    apply hn.trans
    rw [← rpow_nat_power hNpos.le]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.rpow_nonneg hNpos.le _)) _)
      (Nat.cast_nonneg _)
  rw [Int.cast_mul, Int.cast_mul, abs_mul, abs_mul, Int.cast_natCast,
    abs_of_nonneg (Nat.cast_nonneg _)]
  calc
    _ ≤ ((s.factorial : ℝ) * N ^ (nu * lambda * (s - 1 : ℕ))) * N ^ a * N ^ b := by
      apply mul_le_mul _ ht (abs_nonneg _) (by positivity)
      exact mul_le_mul hfactor hl (abs_nonneg _) (by positivity)
    _ = (s.factorial : ℝ) * N ^ (nu * lambda * (s - 1 : ℕ) + a + b) := by
      rw [Real.rpow_add hNpos, Real.rpow_add hNpos]
      ring
    _ ≤ N ^ limit := hbudget

/-- Paper: `b:window-tree`, `κ` is no larger than the differencing exponent. -/
theorem kappa_le_lambdaStar {shape : LocalShape} (fixed : LocalFixed shape) : fixed.kappa ≤ fixed.lambdaStar := by
  exact div_le_self (lambdaStar_pos fixed).le (one_le_pow₀ (by norm_num))

/-- Paper: `b:window-tree`, multiplying the differencing exponent by the degree gives exactly
`υ/100`. -/
theorem lambdaStar_mul_degree {shape : LocalShape} (fixed : LocalFixed shape) :
    fixed.lambdaStar * (shape.degree : ℝ) = fixed.testPower / 100 := by
  have hs : (shape.degree : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt shape.degree_pos)
  unfold LocalFixed.lambdaStar
  field_simp

/-- Paper: `b:sp-inherit`, the nonroot Fourier indices fit the parent's `J^(1/10)` test range. -/
theorem nonroot_frequency_margin {shape : LocalShape} (fixed : LocalFixed shape)
    {nu tau : ℝ} (hnu : 0 < nu) (htau : tau ≤ fixed.kappa * nu / 1000000) :
    nu * fixed.lambdaStar * (shape.degree - 1 : ℕ) + fixed.kappa * nu / 100 + tau / 10 < nu / 10 := by
  have hdiff : (shape.degree - 1 : ℕ) ≤ shape.degree := Nat.sub_le _ _
  have hdiffR : ((shape.degree - 1 : ℕ) : ℝ) ≤ shape.degree := by exact_mod_cast hdiff
  have hmain := mul_le_mul_of_nonneg_left hdiffR ((mul_pos hnu (lambdaStar_pos fixed)).le)
  have heq : nu * fixed.lambdaStar * (shape.degree : ℝ) = nu * (fixed.testPower / 100) := by
    rw [mul_assoc, lambdaStar_mul_degree fixed]
  rw [heq] at hmain
  have hk := mul_le_mul_of_nonneg_right (kappa_le_one fixed) hnu.le
  have hv := mul_le_mul_of_nonneg_left fixed.testPower_le hnu.le
  nlinarith

/-- Paper: `b:sp-root`, the truncated root mode and the nonzero inherited test fit the original
`N^υ` range. -/
theorem root_frequency_margin {shape : LocalShape} (fixed : LocalFixed shape)
    {tau : ℝ} (htau : tau ≤ fixed.kappa / 1000000) :
    fixed.lambdaStar * (shape.degree - 1 : ℕ) + fixed.kappa / 20 + tau / 10 < fixed.testPower := by
  have hdiffR : ((shape.degree - 1 : ℕ) : ℝ) ≤ shape.degree := by exact_mod_cast Nat.sub_le shape.degree 1
  have hmain := mul_le_mul_of_nonneg_left hdiffR (lambdaStar_pos fixed).le
  rw [lambdaStar_mul_degree fixed] at hmain
  have hs : (1 : ℝ) ≤ shape.degree := by exact_mod_cast shape.degree_pos
  have hLam : fixed.lambdaStar ≤ fixed.testPower / 100 := by
    have hh := mul_le_mul_of_nonneg_left hs (lambdaStar_pos fixed).le
    simpa only [mul_one, lambdaStar_mul_degree fixed] using hh
  have hk := (kappa_le_lambdaStar fixed).trans hLam
  linarith [fixed.testPower_pos]

end GelfondSarnak.Parameters
