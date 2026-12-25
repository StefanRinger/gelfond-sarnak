module

public import GelfondSarnak.Transfer.IntervalWeights

@[expose] public section

/-! Inserting a positive weight mean with the original exceptional set. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer
noncomputable section
open Classical

/-- Paper: b:sp-trans.
A known error of the original weight mean controls insertion of the weight
before any translated or conditional law is introduced. -/
theorem weighted_mean_insertion {ι : Type*} [Fintype ι] (p : FiniteLaw ι)
    (A : ℤ) (L : ℕ) (W : ℤ → ι → ℝ) (G : ℤ → ℂ) (error : ℤ → ℝ)
    (hG : ∀ n, ‖G n‖ ≤ 1) (hmean : ∀ n, |p.real (W n) - 1| ≤ error n) :
    ‖intervalSum A L G - intervalSum A L
      (fun n => p.complex (fun i => (W n i : ℂ) * G n))‖ ≤
        ∑ n ∈ Finset.range L, error (A + n) := by
  simp only [intervalSum, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro n _
  rw [p.complex_mul_const, complex_of_real]
  have heq : G (A + n) - (p.real (W (A + n)) : ℂ) * G (A + n) =
      ((1 - p.real (W (A + n)) : ℝ) : ℂ) * G (A + n) := by push_cast; ring
  rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  exact (mul_le_mul_of_nonneg_left (hG _) (abs_nonneg _)).trans (by simpa using hmean (A + n))

/-- Paper: b:sp-trans.
The original exceptional set contributes its exact cardinality times the
trivial weight majorant; it is not resampled under a later measure. -/
theorem weight_mean_error_on_interval {ι : Type*} [Fintype ι] (p : FiniteLaw ι)
    (A : ℤ) (L : ℕ) (W : ℤ → ι → ℝ) (bad : Finset ℕ) {M η : ℝ}
    (hη : 0 ≤ η) (hW : ∀ n i, 0 ≤ W n i) (hWbound : ∀ n i, W n i ≤ M)
    (hmean : ∀ n ∈ Finset.range L, n ∉ bad → |p.real (W (A + n)) - 1| ≤ η) :
    (∑ n ∈ Finset.range L, |p.real (W (A + n)) - 1|) ≤
      (L : ℝ) * η + ((Finset.range L ∩ bad).card : ℝ) * (M + 1) := by
  have hM : 0 ≤ M := by
    have h := p.real_nonneg (hW A)
    exact h.trans (p.real_le_const M (hWbound A))
  have hterm (n : ℕ) (hn : n ∈ Finset.range L) :
      |p.real (W (A + n)) - 1| ≤ η + (if n ∈ bad then M + 1 else 0) := by
    by_cases hbad : n ∈ bad
    · have hnonneg : 0 ≤ p.real (W (A + n)) := p.real_nonneg (hW _)
      have hbound := p.real_le_const M (hWbound (A + n))
      rw [if_pos hbad]
      have hle : |p.real (W (A + n)) - 1| ≤ M + 1 := by
        rw [abs_le]
        constructor <;> linarith
      linarith
    · simpa only [if_neg hbad, add_zero] using hmean n hn hbad
  calc
    _ ≤ ∑ n ∈ Finset.range L, (η + (if n ∈ bad then M + 1 else 0)) := Finset.sum_le_sum hterm
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      congr 2

/-- Paper: b:sp-trans.
The same original good/bad split controls the companion weight used in the
pointwise movement estimate. -/
theorem companion_weight_mean_on_interval {ι : Type*} [Fintype ι] (p : FiniteLaw ι)
    (A : ℤ) (L : ℕ) (W₂ : ℤ → ι → ℝ) (bad : Finset ℕ) {M η : ℝ}
    (hη : 0 ≤ η) (hWbound : ∀ n i, W₂ n i ≤ M)
    (hmean : ∀ n ∈ Finset.range L, n ∉ bad → p.real (W₂ (A + n)) ≤ 1 + η) :
    (∑ n ∈ Finset.range L, p.real (W₂ (A + n))) ≤
      (L : ℝ) * (1 + η) + ((Finset.range L ∩ bad).card : ℝ) * M := by
  have hterm (n : ℕ) (hn : n ∈ Finset.range L) :
      p.real (W₂ (A + n)) ≤ 1 + η + (if n ∈ bad then M else 0) := by
    by_cases hbad : n ∈ bad
    · rw [if_pos hbad]
      have hbound := p.real_le_const M (hWbound (A + n))
      linarith
    · simpa only [if_neg hbad, add_zero] using hmean n hn hbad
  calc
    _ ≤ ∑ n ∈ Finset.range L, (1 + η + (if n ∈ bad then M else 0)) := Finset.sum_le_sum hterm
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      congr 2

end
end GelfondSarnak.Transfer
