import GelfondSarnak.Arithmetic.PartialSummation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Finite complex Abel summation and the exact monomial-phase variation. -/

set_option autoImplicit false

open scoped BigOperators

namespace GelfondSarnak.GRH

noncomputable section

/-- Paper: a:polynomial-twist. Complex finite partial summation charges
the actual variation of the multiplier and the actual prefix bound. -/
theorem complex_weighted_sum_le_variation (weight coefficients : ℕ → ℂ) (N : ℕ)
    {bound : ℝ} (hbound : 0 ≤ bound)
    (hprefix : Arithmetic.PrefixSumBound coefficients N bound) :
    ‖∑ n ∈ Finset.range N, weight n * coefficients n‖ ≤
      bound * (‖weight (N - 1)‖ +
        ∑ n ∈ Finset.range (N - 1), ‖weight (n + 1) - weight n‖) := by
  have hab := Finset.sum_range_by_parts weight coefficients N
  simp only [smul_eq_mul] at hab
  rw [hab]
  calc
    _ ≤ ‖weight (N - 1) * ∑ n ∈ Finset.range N, coefficients n‖ +
        ‖∑ n ∈ Finset.range (N - 1), (weight (n + 1) - weight n) *
          ∑ j ∈ Finset.range (n + 1), coefficients j‖ := norm_sub_le _ _
    _ ≤ ‖weight (N - 1)‖ * bound +
        ∑ n ∈ Finset.range (N - 1), ‖weight (n + 1) - weight n‖ * bound := by
      apply add_le_add
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hprefix N le_rfl) (norm_nonneg _)
      · apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro n hn
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hprefix (n + 1) (by
          have := Finset.mem_range.mp hn
          omega)) (norm_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- Paper: a:polynomial-twist. The additive character has its exact
global Lipschitz constant `2 pi`. -/
theorem norm_character_sub_le (x y : ℝ) :
    ‖e x - e y‖ ≤ 2 * Real.pi * |x - y| := by
  have heq : e x - e y = (e (x - y) - 1) * e y := by
    rw [e_sub]
    field_simp [e_ne_zero y]
  rw [heq, norm_mul, norm_e, mul_one, e_eq_exp]
  have harg : ((2 * Real.pi * (x - y) : ℝ) : ℂ) * Complex.I =
      Complex.I * ((2 * Real.pi * (x - y) : ℝ) : ℂ) := by ring
  rw [harg, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  have hangle : (2 * Real.pi * (x - y)) / 2 = Real.pi * (x - y) := by ring
  rw [hangle, abs_mul]
  have hsine := Real.abs_sin_le_abs (x := Real.pi * (x - y))
  rw [abs_mul, abs_of_pos Real.pi_pos] at hsine
  norm_num
  linarith

/-- Paper: a:polynomial-twist. Variation of a slowly varying monomial
phase telescopes on the discrete interval, also for degree zero. -/
theorem monomial_phase_variation_le (delta : ℝ) (degree N : ℕ) :
    (∑ n ∈ Finset.range (N - 1),
      ‖e (delta * ((n + 1 : ℕ) : ℝ) ^ degree) - e (delta * (n : ℝ) ^ degree)‖) ≤
      2 * Real.pi * |delta| * (N : ℝ) ^ degree := by
  have hfactor : 0 ≤ 2 * Real.pi * |delta| := by positivity
  calc
    _ ≤ ∑ n ∈ Finset.range (N - 1),
        (2 * Real.pi * |delta|) *
          (((n + 1 : ℕ) : ℝ) ^ degree - (n : ℝ) ^ degree) := by
      apply Finset.sum_le_sum
      intro n hn
      have hmono : (n : ℝ) ^ degree ≤ ((n + 1 : ℕ) : ℝ) ^ degree :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_succ n) degree
      have h := norm_character_sub_le (delta * ((n + 1 : ℕ) : ℝ) ^ degree)
        (delta * (n : ℝ) ^ degree)
      rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr hmono)] at h
      exact h.trans_eq (by ring)
    _ = (2 * Real.pi * |delta|) *
        ((((N - 1 : ℕ) : ℝ) ^ degree) - (0 : ℝ) ^ degree) := by
      rw [← Finset.mul_sum]
      congr 1
      simpa using Finset.sum_range_sub (fun n : ℕ => (n : ℝ) ^ degree) (N - 1)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hfactor
      have hmono : ((N - 1 : ℕ) : ℝ) ^ degree ≤ (N : ℝ) ^ degree :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le N 1) degree
      have hzero : (0 : ℝ) ≤ (0 : ℝ) ^ degree := pow_nonneg (by norm_num) _
      linarith

/-- Paper: a:polynomial-twist. The major-arc remainder costs `1 + 2 pi |delta| N^degree`. -/
theorem monomial_phase_sum_le (coefficients : ℕ → ℂ) (N degree : ℕ) (delta : ℝ)
    {bound : ℝ} (hbound : 0 ≤ bound)
    (hprefix : Arithmetic.PrefixSumBound coefficients N bound) :
    ‖∑ n ∈ Finset.range N, coefficients n * e (delta * (n : ℝ) ^ degree)‖ ≤
      bound * (1 + 2 * Real.pi * |delta| * (N : ℝ) ^ degree) := by
  have h := complex_weighted_sum_le_variation
    (fun n => e (delta * (n : ℝ) ^ degree)) coefficients N hbound hprefix
  simp only [norm_e] at h
  apply (show ‖∑ n ∈ Finset.range N, coefficients n * e (delta * (n : ℝ) ^ degree)‖ ≤
      bound * (1 + ∑ n ∈ Finset.range (N - 1),
        ‖e (delta * ((n + 1 : ℕ) : ℝ) ^ degree) - e (delta * (n : ℝ) ^ degree)‖) by
    simpa only [mul_comm] using h).trans
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (monomial_phase_variation_le delta degree N)) hbound

end

end GelfondSarnak.GRH
