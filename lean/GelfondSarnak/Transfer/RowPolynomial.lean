module

public import GelfondSarnak.Transfer.RowAlgebra

@[expose] public section

/-! Exact polynomial phases of the independent-row tent coordinates. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer
noncomputable section
open Classical Polynomial

/-- The actual mode polynomial includes every target and the optional linear twist. -/
def RowCoordinates.phasePolynomial {ι κ : Type*} [Fintype ι]
    (data : RowCoordinates ι κ) (frequency : ι → ℤ)
    (value : κ → ℝ) (target : ι → ℝ) (twist : ℝ) : ℝ[X] :=
  (∑ i, monomial (data.order i) ((frequency i : ℝ) * (data.multiplier i : ℝ) * value (data.row i))) -
    C (∑ i, (frequency i : ℝ) * target i) + monomial 1 twist

/-- Real evaluation is exactly the original sum of the weighted row coordinates. -/
theorem RowCoordinates.phasePolynomial_eval {ι κ : Type*} [Fintype ι]
    (data : RowCoordinates ι κ) (frequency : ι → ℤ)
    (value : κ → ℝ) (target : ι → ℝ) (twist u : ℝ) :
    (data.phasePolynomial frequency value target twist).eval u =
      (∑ i, (frequency i : ℝ) *
        ((data.multiplier i : ℝ) * value (data.row i) * u ^ data.order i - target i)) + twist * u := by
  simp [RowCoordinates.phasePolynomial, Polynomial.eval_finset_sum,
    Finset.sum_sub_distrib, mul_sub, mul_assoc]

/-- The row combination is the exact coefficient after grouping by row labels. -/
theorem RowCoordinates.rowCombination_value {ι κ : Type*} [Fintype ι] [Fintype κ]
    (data : RowCoordinates ι κ) (frequency : ι → ℤ) (degree : ℕ) (value : κ → ℝ) :
    (∑ a, (data.rowCombination frequency degree a : ℝ) * value a) =
      ∑ i, if data.order i = degree then
        (frequency i : ℝ) * (data.multiplier i : ℝ) * value (data.row i) else 0 := by
  simp only [RowCoordinates.rowCombination, Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : data.order i = degree
  · simp [hi, Int.cast_mul, Int.cast_natCast]
  · simp [hi]

/-- Paper: b:sp-adm.
At every positive degree, the coefficient is the original integer row
combination, with the linear twist included exactly at degree one. -/
theorem RowCoordinates.phasePolynomial_coeff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (data : RowCoordinates ι κ) (frequency : ι → ℤ)
    (value : κ → ℝ) (target : ι → ℝ) (twist : ℝ) {degree : ℕ} (hdegree : 1 ≤ degree) :
    (data.phasePolynomial frequency value target twist).coeff degree =
      (∑ a, (data.rowCombination frequency degree a : ℝ) * value a) +
        (if degree = 1 then twist else 0) := by
  rw [data.rowCombination_value]
  simp only [RowCoordinates.phasePolynomial, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_C]
  have hd : degree ≠ 0 := by omega
  simp [hd, eq_comm]

/-- Only occupied coordinates contribute to the polynomial degree. -/
theorem RowCoordinates.phasePolynomial_natDegree {ι κ : Type*} [Fintype ι]
    (data : RowCoordinates ι κ) (frequency : ι → ℤ)
    (value : κ → ℝ) (target : ι → ℝ) (twist : ℝ) {degree : ℕ} (hdegree : 1 ≤ degree)
    (hactive : ∀ i, frequency i ≠ 0 → data.order i ≤ degree) :
    (data.phasePolynomial frequency value target twist).natDegree ≤ degree := by
  unfold RowCoordinates.phasePolynomial
  apply Polynomial.natDegree_add_le_of_degree_le
  · apply (Polynomial.natDegree_sub_le _ _).trans
    apply max_le
    · apply Polynomial.natDegree_sum_le_of_forall_le Finset.univ
      intro i _
      by_cases hi : frequency i = 0
      · simp [hi]
      · exact (Polynomial.natDegree_monomial_le _).trans (hactive i hi)
    · simpa only [Polynomial.natDegree_C] using Nat.zero_le degree
  · exact (Polynomial.natDegree_monomial_le _).trans hdegree

/-- The original Fourier product and optional linear twist give exactly this
polynomial phase, retaining every original target in its constant term. -/
theorem RowCoordinates.productCirclePhase_eq {ι κ : Type*} [Fintype ι]
    (data : RowCoordinates ι κ) (frequency : ι → ℤ)
    (value : κ → ℝ) (target : ι → ℝ) (twist u : ℝ) :
    productCirclePhase frequency (fun i =>
      (((data.multiplier i : ℝ) * value (data.row i) * u ^ data.order i - target i : ℝ) : UnitAddCircle)) *
      e (twist * u) = e ((data.phasePolynomial frequency value target twist).eval u) := by
  rw [productCirclePhase_real, ← e_add, data.phasePolynomial_eval]

end
end GelfondSarnak.Transfer
