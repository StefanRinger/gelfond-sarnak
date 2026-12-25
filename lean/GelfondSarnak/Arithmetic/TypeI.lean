import GelfondSarnak.Arithmetic.TransferInterface
import GelfondSarnak.Arithmetic.PartialSummation
import GelfondSarnak.Arithmetic.ConvolutionBounds
import GelfondSarnak.Arithmetic.WeightedConvolution

/-! Type-I transfer for divisor coefficients and logarithmic inner weights. -/

set_option autoImplicit false

open scoped BigOperators

namespace GelfondSarnak
namespace Arithmetic

noncomputable section

/-- The order-connected interval representation retains every product cutoff
when converting an inner prefix into a subinterval. -/
theorem typeISum_prefix_eq {X : ℝ} (f : ℕ → ℂ) (interval : SummationInterval X)
    (hX : 1 ≤ X) (m k : ℕ) (hm : 1 ≤ m) :
    (∑ n ∈ Finset.range k, if m * n ∈ interval.indices then f (m * n) else 0) =
      typeISum f (interval.below (m * k)) m := by
  classical
  unfold typeISum
  simp only [SummationInterval.below, Finset.mem_filter]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨hnk, hmem⟩
    have hproduct := Finset.mem_Icc.mp (interval.mem_factor_range hX hmem)
    have hnpositive : 1 ≤ n := by
      by_contra hn
      have hnzero : n = 0 := by omega
      simp [hnzero] at hproduct
    have hnle : n ≤ m * n := Nat.le_mul_of_pos_left n (by omega)
    exact ⟨⟨hnpositive, hnle.trans hproduct.2⟩,
      hmem, Nat.mul_lt_mul_of_pos_left hnk (by omega)⟩
  · rintro ⟨_, hmem, hproduct⟩
    exact ⟨(Nat.mul_lt_mul_left (by omega : 0 < m)).mp hproduct, hmem⟩

/-- All inner prefixes satisfy exactly the original Type-I estimate. -/
theorem typeI_prefix_bound {X U E C : ℝ} {f : ℕ → ℂ}
    (estimate : TypeIEstimate X U E C f) (hX : 1 ≤ X)
    (interval : SummationInterval X) (m N : ℕ) (hm : 1 ≤ m) (hmU : (m : ℝ) ≤ U ^ 2) :
    PrefixSumBound (fun n => if m * n ∈ interval.indices then f (m * n) else 0)
      N (C * (X / (m : ℝ)) * E) := by
  intro k _
  rw [typeISum_prefix_eq f interval hX m k hm]
  exact estimate (interval.below (m * k)) m hm hmU

/-- The Type-I sum with the logarithm of the inner variable. -/
def typeILogSum {X : ℝ} (f : ℕ → ℂ) (interval : SummationInterval X) (m : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊,
    if m * n ∈ interval.indices then (Real.log (n : ℝ) : ℂ) * f (m * n) else 0

/-- Paper: a:weight-transfer.
The logarithmic inner weight is inserted using the same uniform interval input. -/
theorem typeILogSum_bound {X U E C : ℝ} {f : ℕ → ℂ}
    (estimate : TypeIEstimate X U E C f) (hX : 1 ≤ X) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (interval : SummationInterval X) (m : ℕ) (hm : 1 ≤ m) (hmU : (m : ℝ) ≤ U ^ 2) :
    ‖typeILogSum f interval m‖ ≤ 2 * (C * (X / (m : ℝ)) * E) * Real.log (2 * X) := by
  classical
  let N := ⌊2 * X⌋₊
  have hNpos : 1 ≤ N := by
    apply Nat.le_floor
    norm_num
    linarith
  have hNle : (N : ℝ) ≤ 2 * X := Nat.floor_le (by linarith)
  have hbound : 0 ≤ C * (X / (m : ℝ)) * E := by positivity
  have hprefix := typeI_prefix_bound estimate hX interval m (N + 1) hm hmU
  have hlog := weighted_sum_le_of_monotone (fun n => Real.log (n : ℝ))
    (fun n => if m * n ∈ interval.indices then f (m * n) else 0) (N + 1)
    (C * (X / (m : ℝ)) * E) (Real.log (2 * X)) hbound hprefix log_nat_monotone
    (by simp) (by
      simp only [Nat.add_sub_cancel]
      exact Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) hNle)
  have hrange : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp)] at hlog
  simpa [Real.log_zero, Complex.real_smul, mul_ite, typeILogSum, N] using hlog

/-- The finite interval lies wholly inside the auxiliary factor range. -/
theorem interval_convolution_sum {X : ℝ} (hX : 1 ≤ X) (interval : SummationInterval X)
    (u v : ArithmeticFunction ℂ) (f : ℕ → ℂ) :
    (∑ n ∈ interval.indices, (u * v) n * f n) =
      ∑ a ∈ Finset.Icc 1 ⌊2 * X⌋₊, ∑ b ∈ Finset.Icc 1 ⌊2 * X⌋₊,
        u a * v b * (if a * b ∈ interval.indices then f (a * b) else 0) := by
  have hfilter : (Finset.Icc 1 ⌊2 * X⌋₊).filter (fun n => n ∈ interval.indices) =
      interval.indices := by
    ext n
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact interval.mem_factor_range hX
  have h := weighted_convolution_sum_supported u v f ⌊2 * X⌋₊
    (fun n => n ∈ interval.indices) (fun n hn => (Finset.mem_Icc.mp
      (interval.mem_factor_range hX hn)).2)
  rwa [hfilter] at h

/-- Convolution with the constant one reduces to the Type-I inner sums. -/
theorem interval_convolution_zeta_sum {X : ℝ} (hX : 1 ≤ X) (interval : SummationInterval X)
    (coefficient : ArithmeticFunction ℂ) (f : ℕ → ℂ) :
    (∑ n ∈ interval.indices, (coefficient * (ArithmeticFunction.zeta : ArithmeticFunction ℂ)) n * f n) =
      ∑ m ∈ Finset.Icc 1 ⌊2 * X⌋₊, coefficient m * typeISum f interval m := by
  rw [interval_convolution_sum hX]
  apply Finset.sum_congr rfl
  intro m _
  unfold typeISum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hnzero : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
  simp [ArithmeticFunction.zeta_apply_ne hnzero]

/-- Paper: a:weight-transfer.
The complete Type-I contribution of any divisor-bounded, low-support coefficient. -/
theorem typeI_divisorCoefficient_bound {X U E C : ℝ} {f : ℕ → ℂ}
    (estimate : TypeIEstimate X U E C f) (hX : 1 ≤ X) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (interval : SummationInterval X) (coefficient : ArithmeticFunction ℂ) (H : ℝ) (hH : 0 ≤ H)
    (supported : ∀ n : ℕ, U ^ 2 < (n : ℝ) → coefficient n = 0)
    (bounded : ∀ n : ℕ, ‖coefficient n‖ ≤ (divisorCount 2 n : ℝ) * H) :
    ‖∑ n ∈ interval.indices, (coefficient * (ArithmeticFunction.zeta : ArithmeticFunction ℂ)) n * f n‖ ≤
      C * X * E * H * (1 + Real.log (2 * X)) ^ 2 := by
  rw [interval_convolution_zeta_sum hX]
  have hnonnegative : 0 ≤ C * X * E * H := by positivity
  calc
    _ ≤ ∑ m ∈ Finset.Icc 1 ⌊2 * X⌋₊, ‖coefficient m * typeISum f interval m‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.Icc 1 ⌊2 * X⌋₊,
        C * X * E * H * ((divisorCount 2 m : ℝ) / (m : ℝ)) := by
      apply Finset.sum_le_sum
      intro m hm
      by_cases hmU : (m : ℝ) ≤ U ^ 2
      · rw [norm_mul]
        calc
          _ ≤ ((divisorCount 2 m : ℝ) * H) * (C * (X / (m : ℝ)) * E) :=
            mul_le_mul (bounded m) (estimate interval m (Finset.mem_Icc.mp hm).1 hmU)
              (norm_nonneg _) (by positivity)
          _ = _ := by ring
      · rw [supported m (lt_of_not_ge hmU), zero_mul, norm_zero]
        positivity
    _ = (C * X * E * H) *
        ∑ m ∈ Finset.Icc 1 ⌊2 * X⌋₊, (divisorCount 2 m : ℝ) / (m : ℝ) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (divisor_harmonic_moment 2 (2 * X) (by linarith)) hnonnegative

end
end Arithmetic
end GelfondSarnak
