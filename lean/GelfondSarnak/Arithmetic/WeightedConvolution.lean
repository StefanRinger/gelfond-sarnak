import GelfondSarnak.Arithmetic.Convolution

/-! Weighted finite rearrangements of Dirichlet convolutions. -/

set_option autoImplicit false

open scoped BigOperators

namespace GelfondSarnak
namespace Arithmetic

noncomputable section

/-- A weighted convolution sum unfolds into factor pairs, with the original
product cutoff retained exactly. -/
theorem weighted_convolution_sum (u v : ArithmeticFunction ℂ) (f : ℕ → ℂ) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (u * v) n * f n) =
      ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N,
        if a * b ≤ N then u a * v b * f (a * b) else 0 := by
  classical
  simp only [ArithmeticFunction.mul_apply, Finset.sum_mul]
  have hreplace : ∀ n ∈ Finset.Icc 1 N,
      (∑ pair ∈ n.divisorsAntidiagonal, u pair.1 * v pair.2 * f n) =
      ∑ pair ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
        if pair.1 * pair.2 = n then u pair.1 * v pair.2 * f n else 0 := by
    intro n hn
    rw [Nat.divisorsAntidiagonal_eq_prod_filter_of_le
      (by have := (Finset.mem_Icc.mp hn).1; omega) (Finset.mem_Icc.mp hn).2]
    rw [Finset.sum_filter]
    congr 1
  rw [Finset.sum_congr rfl hreplace, Finset.sum_comm, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  have hpositive : 1 ≤ a * b := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by have := (Finset.mem_Icc.mp ha).1; omega)
      (by have := (Finset.mem_Icc.mp hb).1; omega))
  simp [Finset.sum_ite_eq, hpositive]

/-- The factor-pair sum can carry a separate arbitrary product mask. -/
theorem weighted_convolution_sum_mask (u v : ArithmeticFunction ℂ) (f : ℕ → ℂ)
    (N : ℕ) (mask : ℕ → Prop) [DecidablePred mask] :
    (∑ n ∈ (Finset.Icc 1 N).filter mask, (u * v) n * f n) =
      ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N,
        if a * b ≤ N ∧ mask (a * b) then u a * v b * f (a * b) else 0 := by
  classical
  have h := weighted_convolution_sum u v (fun n => if mask n then f n else 0) N
  rw [Finset.sum_filter]
  simpa only [mul_ite, mul_zero, ite_and] using h

/-- A mask supported in the positive summation range absorbs the auxiliary
factor-box product condition. -/
theorem weighted_convolution_sum_supported (u v : ArithmeticFunction ℂ) (f : ℕ → ℂ)
    (N : ℕ) (mask : ℕ → Prop) [DecidablePred mask]
    (supported : ∀ n : ℕ, mask n → n ≤ N) :
    (∑ n ∈ (Finset.Icc 1 N).filter mask, (u * v) n * f n) =
      ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N,
        u a * v b * (if mask (a * b) then f (a * b) else 0) := by
  rw [weighted_convolution_sum_mask]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases hab : mask (a * b)
  · simp [hab, supported _ hab]
  · simp [hab]

end
end Arithmetic
end GelfondSarnak
