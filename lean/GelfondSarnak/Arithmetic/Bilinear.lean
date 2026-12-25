module

public import GelfondSarnak.Targets.Common
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-! Bilinear estimates that retain the coefficient squared norm. -/

set_option autoImplicit false

open scoped BigOperators ComplexConjugate

namespace GelfondSarnak
namespace Arithmetic

noncomputable section

open Classical

variable {α β : Type*} (rows : Finset α) (columns : Finset β)
  (kernel : α → β → ℂ) (rowWeight : α → ℂ) (columnWeight : β → ℂ)

/-- The row-pair correlation over the actual common column cutoff. -/
def rowCorrelation (first second : α) : ℂ :=
  ∑ n ∈ columns, kernel first n * conj (kernel second n)

/-- The column expansion of the unweighted row energy. -/
theorem rowEnergy_eq_correlations :
    (∑ n ∈ columns, ‖∑ m ∈ rows, rowWeight m * kernel m n‖ ^ 2) =
      (∑ first ∈ rows, ∑ second ∈ rows,
        rowWeight first * conj (rowWeight second) *
          rowCorrelation columns kernel first second).re := by
  have hnorm (z : ℂ) : ‖z‖ ^ 2 = (z * conj z).re := by
    simpa [Complex.mul_re, Complex.normSq_apply] using (Complex.normSq_eq_norm_sq z).symm
  simp_rw [hnorm]
  rw [← Complex.re_sum]
  congr 1
  conv_rhs => rw [Finset.sum_comm]
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro first _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro second _
  unfold rowCorrelation
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  simp only [map_mul]
  ring

/-- Paper: a:l2-bilinear.
Bounded row coefficients cost no extra divisor or supremum factor. -/
theorem rowEnergy_le_correlationNorm
    (row_bounded : ∀ m ∈ rows, ‖rowWeight m‖ ≤ 1) :
    (∑ n ∈ columns, ‖∑ m ∈ rows, rowWeight m * kernel m n‖ ^ 2) ≤
      ∑ first ∈ rows, ∑ second ∈ rows, ‖rowCorrelation columns kernel first second‖ := by
  rw [rowEnergy_eq_correlations]
  calc
    _ ≤ ‖∑ first ∈ rows, ∑ second ∈ rows,
        rowWeight first * conj (rowWeight second) *
          rowCorrelation columns kernel first second‖ := Complex.re_le_norm _
    _ ≤ ∑ first ∈ rows, ∑ second ∈ rows,
        ‖rowWeight first * conj (rowWeight second) *
          rowCorrelation columns kernel first second‖ := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro first _
      exact norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro first hfirst
      apply Finset.sum_le_sum
      intro second hsecond
      rw [norm_mul, norm_mul, Complex.norm_conj]
      have hrow : ‖rowWeight first‖ * ‖rowWeight second‖ ≤ 1 := by
        simpa using mul_le_mul (row_bounded first hfirst) (row_bounded second hsecond)
          (norm_nonneg _) zero_le_one
      exact mul_le_of_le_one_left (norm_nonneg _) hrow

/-- Paper: a:l2-bilinear.
A common correlation budget enters through its square root, while the column
coefficients occur only through their actual squared norm. -/
theorem bilinear_bound_of_correlations (budget : ℝ) (budget_nonneg : 0 ≤ budget)
    (row_bounded : ∀ m ∈ rows, ‖rowWeight m‖ ≤ 1)
    (correlation_bound :
      (∑ first ∈ rows, ∑ second ∈ rows, ‖rowCorrelation columns kernel first second‖) ≤ budget) :
    ‖∑ m ∈ rows, ∑ n ∈ columns, rowWeight m * columnWeight n * kernel m n‖ ≤
      Real.sqrt budget * Real.sqrt (∑ n ∈ columns, ‖columnWeight n‖ ^ 2) := by
  have henergy := (rowEnergy_le_correlationNorm rows columns kernel rowWeight row_bounded).trans
    correlation_bound
  have hreorder : (∑ m ∈ rows, ∑ n ∈ columns, rowWeight m * columnWeight n * kernel m n) =
      ∑ n ∈ columns, columnWeight n * ∑ m ∈ rows, rowWeight m * kernel m n := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    ring
  rw [hreorder]
  calc
    _ ≤ ∑ n ∈ columns, ‖columnWeight n * ∑ m ∈ rows, rowWeight m * kernel m n‖ := norm_sum_le _ _
    _ = ∑ n ∈ columns, ‖columnWeight n‖ * ‖∑ m ∈ rows, rowWeight m * kernel m n‖ := by
      simp only [norm_mul]
    _ ≤ Real.sqrt (∑ n ∈ columns, ‖columnWeight n‖ ^ 2) *
        Real.sqrt (∑ n ∈ columns, ‖∑ m ∈ rows, rowWeight m * kernel m n‖ ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt columns _ _
    _ ≤ Real.sqrt (∑ n ∈ columns, ‖columnWeight n‖ ^ 2) * Real.sqrt budget :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt henergy) (Real.sqrt_nonneg _)
    _ = _ := mul_comm _ _

/-- A product cutoff is encoded before taking the row correlations. -/
def productCutoffKernel (f : ℕ → ℂ) (cutoff : Set ℕ) (m n : ℕ) : ℂ := by
  classical
  exact if m * n ∈ cutoff then f (m * n) else 0

/-- The actual intersection of the two product cutoffs survives expansion. -/
theorem productCutoff_correlation (f : ℕ → ℂ) (cutoff : Set ℕ)
    (columns : Finset ℕ) (first second : ℕ) :
    rowCorrelation columns (productCutoffKernel f cutoff) first second =
      ∑ n ∈ columns.filter (fun n => first * n ∈ cutoff ∧ second * n ∈ cutoff),
        f (first * n) * conj (f (second * n)) := by
  classical
  unfold rowCorrelation
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hfirst : first * n ∈ cutoff <;>
    by_cases hsecond : second * n ∈ cutoff <;>
    simp [productCutoffKernel, hfirst, hsecond]

/-- Paper: a:l2-bilinear.
The paper's complete numerical normalization of the retained squared norm. -/
theorem bilinear_l2_normalization (C M Y E : ℝ)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hY : 0 ≤ Y) (hE : 0 ≤ E)
    (row_bounded : ∀ m ∈ rows, ‖rowWeight m‖ ≤ 1)
    (correlation_bound :
      (∑ first ∈ rows, ∑ second ∈ rows, ‖rowCorrelation columns kernel first second‖) ≤
        C * M ^ 2 * Y * E ^ 2) :
    ‖∑ m ∈ rows, ∑ n ∈ columns, rowWeight m * columnWeight n * kernel m n‖ ≤
      Real.sqrt C * M * Real.sqrt Y * E *
        Real.sqrt (∑ n ∈ columns, ‖columnWeight n‖ ^ 2) := by
  have h := bilinear_bound_of_correlations rows columns kernel rowWeight columnWeight
    (C * M ^ 2 * Y * E ^ 2) (by positivity) row_bounded correlation_bound
  have hsqrt : Real.sqrt (C * M ^ 2 * Y * E ^ 2) = Real.sqrt C * M * Real.sqrt Y * E := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ C * M ^ 2 * Y),
      Real.sqrt_mul (by positivity : 0 ≤ C * M ^ 2), Real.sqrt_mul hC,
      Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_of_nonneg hM, abs_of_nonneg hE]
  simpa only [hsqrt] using h

end
end Arithmetic
end GelfondSarnak
