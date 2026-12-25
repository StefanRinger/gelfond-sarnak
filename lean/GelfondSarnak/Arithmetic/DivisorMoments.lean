import GelfondSarnak.Arithmetic.DivisorRefinement
import Mathlib.NumberTheory.Harmonic.Bounds

/-! Harmonic and squared moments of the multiple-divisor functions. -/

set_option autoImplicit false

open scoped BigOperators

namespace GelfondSarnak
namespace Arithmetic

noncomputable section

/-- The arithmetic function `n ↦ 1 / n`, with value zero at zero. -/
def reciprocalNatural : ArithmeticFunction ℝ where
  toFun n := (n : ℝ)⁻¹
  map_zero' := by simp

@[simp] theorem reciprocalNatural_apply (n : ℕ) : reciprocalNatural n = (n : ℝ)⁻¹ := rfl

/-- The harmonic multiple-divisor weight. -/
def reciprocalDivisorFunction (r : ℕ) : ArithmeticFunction ℝ where
  toFun n := (divisorCount r n : ℝ) / (n : ℝ)
  map_zero' := by simp

@[simp] theorem reciprocalDivisorFunction_apply (r n : ℕ) :
    reciprocalDivisorFunction r n = (divisorCount r n : ℝ) / (n : ℝ) := rfl

theorem reciprocalDivisorFunction_nonneg (r n : ℕ) : 0 ≤ reciprocalDivisorFunction r n := by
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Division by the input is compatible with Dirichlet convolution. -/
theorem reciprocalDivisorFunction_succ (r : ℕ) :
    reciprocalDivisorFunction (r + 1) = reciprocalNatural * reciprocalDivisorFunction r := by
  ext n
  have hrecursion := congrArg (fun f : ArithmeticFunction ℕ => f n) (divisorFunction_succ r)
  simp only [divisorFunction_apply, ArithmeticFunction.mul_apply] at hrecursion
  simp only [reciprocalDivisorFunction_apply, hrecursion, Nat.cast_sum, Finset.sum_div,
    ArithmeticFunction.mul_apply, reciprocalNatural_apply]
  apply Finset.sum_congr rfl
  intro pair hpair
  rw [ArithmeticFunction.zeta_apply_ne (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hpair)]
  simp only [one_mul]
  rw [← (Nat.mem_divisorsAntidiagonal.mp hpair).1, Nat.cast_mul]
  simp only [div_eq_mul_inv, mul_inv]
  ring

@[simp] theorem reciprocalDivisorFunction_zero : reciprocalDivisorFunction 0 = 1 := by
  ext n
  have h := congrArg (fun f : ArithmeticFunction ℕ => f n) divisorFunction_zero
  simp only [divisorFunction_apply, ArithmeticFunction.one_apply] at h
  simp only [reciprocalDivisorFunction_apply, h, ArithmeticFunction.one_apply]
  by_cases hn : n = 1 <;> simp [hn]

/-- A real-valued harmonic sum on the exact positive summation interval. -/
def harmonicSum (N : ℕ) : ℝ := ∑ n ∈ Finset.Ioc 0 N, (n : ℝ)⁻¹

@[simp] theorem harmonicSum_nonneg (N : ℕ) : 0 ≤ harmonicSum N := by
  unfold harmonicSum
  positivity

theorem harmonicSum_mono : Monotone harmonicSum := by
  intro N M hNM
  unfold harmonicSum
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Ioc_subset_Ioc (le_refl _) hNM) (by intro n _ _; positivity)

theorem harmonicSum_eq_harmonic (N : ℕ) : harmonicSum N = (harmonic N : ℝ) := by
  have hinterval : Finset.Ioc 0 N = Finset.Icc 1 N := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  simp only [harmonicSum, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
    Rat.cast_natCast, hinterval]

/-- The elementary logarithmic harmonic-sum bound. -/
theorem harmonicSum_le_log (N : ℕ) : harmonicSum N ≤ 1 + Real.log (N : ℝ) := by
  rw [harmonicSum_eq_harmonic]
  exact harmonic_le_one_add_log N

/-- Paper: a:glob-divisor-moments.
The harmonic moment is bounded by the corresponding power of the harmonic sum. -/
theorem reciprocalDivisor_sum_le (r N : ℕ) :
    (∑ n ∈ Finset.Ioc 0 N, (divisorCount r n : ℝ) / (n : ℝ)) ≤ harmonicSum N ^ r := by
  change (∑ n ∈ Finset.Ioc 0 N, reciprocalDivisorFunction r n) ≤ _
  induction r with
  | zero =>
    simp only [reciprocalDivisorFunction_zero, ArithmeticFunction.one_apply, pow_zero]
    by_cases hN : N = 0
    · simp [hN]
    · have hmem : 1 ∈ Finset.Ioc 0 N := by simp; omega
      simp [Finset.sum_ite_eq, hmem]
  | succ r ih =>
    rw [reciprocalDivisorFunction_succ, mul_comm reciprocalNatural,
      ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
    change (∑ n ∈ Finset.Ioc 0 N, reciprocalDivisorFunction r n * harmonicSum (N / n)) ≤ _
    calc
      _ ≤ ∑ n ∈ Finset.Ioc 0 N, reciprocalDivisorFunction r n * harmonicSum N := by
        apply Finset.sum_le_sum
        intro n _
        exact mul_le_mul_of_nonneg_left (harmonicSum_mono (Nat.div_le_self N n))
          (reciprocalDivisorFunction_nonneg r n)
      _ = (∑ n ∈ Finset.Ioc 0 N, reciprocalDivisorFunction r n) * harmonicSum N :=
        (Finset.sum_mul _ _ _).symm
      _ ≤ harmonicSum N ^ r * harmonicSum N :=
        mul_le_mul_of_nonneg_right ih (harmonicSum_nonneg N)
      _ = harmonicSum N ^ (r + 1) := (pow_succ _ _).symm

/-- Paper: a:glob-divisor-moments.
The unweighted first moment loses exactly one harmonic factor. -/
theorem divisorCount_sum_le (r N : ℕ) :
    (∑ n ∈ Finset.Ioc 0 N, (divisorCount (r + 1) n : ℝ)) ≤
      (N : ℝ) * harmonicSum N ^ r := by
  have hsum : (∑ n ∈ Finset.Ioc 0 N, divisorCount (r + 1) n) =
      ∑ n ∈ Finset.Ioc 0 N, divisorCount r n * (N / n) := by
    have h := ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum (divisorFunction r) N
    simp only [ArithmeticFunction.natCoe_nat, mul_comm (divisorFunction r),
      ← divisorFunction_succ, divisorFunction_apply, Nat.cast_id] at h
    exact h
  rw [← Nat.cast_sum, hsum, Nat.cast_sum]
  simp only [Nat.cast_mul]
  calc
    _ ≤ ∑ n ∈ Finset.Ioc 0 N, (divisorCount r n : ℝ) * ((N : ℝ) / (n : ℝ)) := by
      apply Finset.sum_le_sum
      intro n _
      exact mul_le_mul_of_nonneg_left Nat.cast_div_le (Nat.cast_nonneg _)
    _ = (N : ℝ) * ∑ n ∈ Finset.Ioc 0 N, (divisorCount r n : ℝ) / (n : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (reciprocalDivisor_sum_le r N) (Nat.cast_nonneg N)

/-- Paper: a:glob-divisor-moments. The harmonic divisor moment. -/
theorem divisor_harmonic_moment (r : ℕ) (Z : ℝ) (hZ : 2 ≤ Z) :
    (∑ n ∈ Finset.Icc 1 ⌊Z⌋₊, (divisorCount r n : ℝ) / (n : ℝ)) ≤
      (1 + Real.log Z) ^ r := by
  have hinterval : Finset.Icc 1 ⌊Z⌋₊ = Finset.Ioc 0 ⌊Z⌋₊ := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  rw [hinterval]
  apply (reciprocalDivisor_sum_le r ⌊Z⌋₊).trans
  apply pow_le_pow_left₀ (harmonicSum_nonneg _)
  rw [harmonicSum_eq_harmonic]
  exact harmonic_floor_le_one_add_log Z (by linarith)

/-- Paper: a:glob-divisor-moments. The squared divisor moment, with its
exact exponent `r^2 - 1`; the pointwise combinatorial inequality was proved
by an injective common refinement of ordered factorizations. -/
theorem divisor_square_moment (r : ℕ) (hr : 1 ≤ r) (Z : ℝ) (hZ : 2 ≤ Z) :
    (∑ n ∈ Finset.Icc 1 ⌊Z⌋₊, (divisorCount r n : ℝ) ^ 2) ≤
      Z * (1 + Real.log Z) ^ (r ^ 2 - 1) := by
  have hrpositive : 0 < r ^ 2 := pow_pos (by omega : 0 < r) 2
  have hpow : r ^ 2 = (r ^ 2 - 1) + 1 := by omega
  have hinterval : Finset.Icc 1 ⌊Z⌋₊ = Finset.Ioc 0 ⌊Z⌋₊ := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊Z⌋₊, (divisorCount (r ^ 2) n : ℝ) := by
      apply Finset.sum_le_sum
      intro n _
      exact_mod_cast divisorCount_sq_le r n
    _ = ∑ n ∈ Finset.Ioc 0 ⌊Z⌋₊, (divisorCount ((r ^ 2 - 1) + 1) n : ℝ) := by
      rw [hinterval, ← hpow]
    _ ≤ (⌊Z⌋₊ : ℝ) * harmonicSum ⌊Z⌋₊ ^ (r ^ 2 - 1) := divisorCount_sum_le _ _
    _ ≤ Z * (1 + Real.log Z) ^ (r ^ 2 - 1) := by
      apply mul_le_mul (Nat.floor_le (by linarith)) _
        (pow_nonneg (harmonicSum_nonneg _) _) (by linarith)
      apply pow_le_pow_left₀ (harmonicSum_nonneg _)
      rw [harmonicSum_eq_harmonic]
      exact harmonic_floor_le_one_add_log Z (by linarith)

end
end Arithmetic
end GelfondSarnak
