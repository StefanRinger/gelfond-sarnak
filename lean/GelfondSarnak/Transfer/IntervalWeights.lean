module

public import GelfondSarnak.Differencing.Interval

@[expose] public section

/-! Weighted interval sums preserve exact endpoints under signed translations. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer
noncomputable section
open Classical

/-- The interval sum retains an arbitrary absolute majorant. -/
theorem norm_intervalSum_le_const (A : ℤ) (L : ℕ) (V : ℤ → ℂ) {M : ℝ}
    (hV : ∀ y, ‖V y‖ ≤ M) : ‖intervalSum A L V‖ ≤ (L : ℝ) * M := by
  calc
    _ ≤ ∑ n ∈ Finset.range L, ‖V (A + n)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.range L, M := Finset.sum_le_sum (fun n _ => hV _)
    _ = _ := by simp

/-- Paper: b:sp-trans. Positive translations pay for both actual endpoint strips. -/
theorem norm_intervalSum_shift_nat_le_const (A : ℤ) (L p : ℕ) (V : ℤ → ℂ) {M : ℝ}
    (hV : ∀ y, ‖V y‖ ≤ M) :
    ‖intervalSum (A + p) L V - intervalSum A L V‖ ≤ 2 * p * M := by
  rw [intervalSum_shift_balance]
  calc
    _ ≤ ‖intervalSum (A + L) p V‖ + ‖intervalSum A p V‖ := norm_sub_le _ _
    _ ≤ (p : ℝ) * M + p * M :=
      add_le_add (norm_intervalSum_le_const _ _ _ hV) (norm_intervalSum_le_const _ _ _ hV)
    _ = _ := by ring

/-- Paper: b:sp-trans. Signed translations have the same exact endpoint cost. -/
theorem norm_intervalSum_shift_le_const (A : ℤ) (L : ℕ) (b : ℤ) (V : ℤ → ℂ) {M : ℝ}
    (hV : ∀ y, ‖V y‖ ≤ M) :
    ‖intervalSum (A + b) L V - intervalSum A L V‖ ≤ 2 * b.natAbs * M := by
  obtain ⟨p, rfl | rfl⟩ := Int.eq_nat_or_neg b
  · simpa using norm_intervalSum_shift_nat_le_const A L p V hV
  · have h := norm_intervalSum_shift_nat_le_const (A - p) L p V hV
    rw [norm_sub_rev] at h
    simpa [sub_eq_add_neg] using h

/-- Shifting a summand is exactly the same as shifting the original finite interval. -/
theorem intervalSum_shift (A : ℤ) (L : ℕ) (b : ℤ) (V : ℤ → ℂ) :
    intervalSum A L (fun y => V (y + b)) = intervalSum (A + b) L V := by
  unfold intervalSum
  apply Finset.sum_congr rfl
  intro n _
  dsimp only
  congr 1
  ring

/-- Original finite-law integration commutes with the exact interval sum. -/
theorem intervalSum_complex {ι : Type*} [Fintype ι] (p : FiniteLaw ι)
    (A : ℤ) (L : ℕ) (V : ι → ℤ → ℂ) :
    intervalSum A L (fun y => p.complex (fun i => V i y)) =
      p.complex (fun i => intervalSum A L (V i)) := by
  simp only [intervalSum, FiniteLaw.complex, Finset.mul_sum]
  exact Finset.sum_comm

/-- A real finite expectation has the expected complex embedding. -/
theorem complex_of_real {ι : Type*} [Fintype ι] (p : FiniteLaw ι) (f : ι → ℝ) :
    p.complex (fun i => (f i : ℂ)) = (p.real f : ℂ) := by
  simp only [FiniteLaw.complex, FiniteLaw.real, Complex.ofReal_sum, Complex.ofReal_mul]

/-- Paper: b:sp-trans.
For each original draw the movement error is measured against the original
companion weight, after the exact interval-translation endpoint error. -/
theorem weighted_interval_shift (A : ℤ) (L : ℕ) (b : ℤ)
    (W W₂ : ℤ → ℝ) (G : ℤ → ℂ) {M R ε : ℝ}
    (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hW : ∀ n, 0 ≤ W n) (hWbound : ∀ n, W n ≤ M)
    (hG : ∀ n, ‖G n‖ ≤ 1) (hb : (b.natAbs : ℝ) ≤ R)
    (hmove : ∀ n, |W (n + b) - W n| ≤ ε * W₂ n) :
    ‖intervalSum A L (fun n => (W n : ℂ) * G n) -
      intervalSum A L (fun n => (W n : ℂ) * G (n + b))‖ ≤
      2 * R * M + ε * ∑ n ∈ Finset.range L, W₂ (A + n) := by
  let F : ℤ → ℂ := fun n => (W n : ℂ) * G n
  have hF (n : ℤ) : ‖F n‖ ≤ M := by
    change ‖(W n : ℂ) * G n‖ ≤ M
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hW n)]
    exact (mul_le_mul_of_nonneg_left (hG n) (hW n)).trans (by simpa using hWbound n)
  have hboundary : ‖intervalSum A L F - intervalSum (A + b) L F‖ ≤ 2 * R * M := by
    rw [norm_sub_rev]
    exact (norm_intervalSum_shift_le_const A L b F hF).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) hM)
  have hmovements : ‖intervalSum (A + b) L F -
      intervalSum A L (fun n => (W n : ℂ) * G (n + b))‖ ≤
      ε * ∑ n ∈ Finset.range L, W₂ (A + n) := by
    rw [← intervalSum_shift A L b F]
    simp only [intervalSum, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ n ∈ Finset.range L,
          ‖F (A + n + b) - (W (A + n) : ℂ) * G (A + n + b)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range L, ε * W₂ (A + n) := by
        apply Finset.sum_le_sum
        intro n _
        simp only [F, ← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (hG _) (abs_nonneg _)).trans (by simpa using hmove (A + n))
      _ = _ := (Finset.mul_sum _ _ _).symm
  calc
    _ = ‖(intervalSum A L F - intervalSum (A + b) L F) +
        (intervalSum (A + b) L F - intervalSum A L (fun n => (W n : ℂ) * G (n + b)))‖ := by
      congr 1
      dsimp [F]
      ring
    _ ≤ ‖intervalSum A L F - intervalSum (A + b) L F‖ +
        ‖intervalSum (A + b) L F - intervalSum A L (fun n => (W n : ℂ) * G (n + b))‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hboundary hmovements


end
end GelfondSarnak.Transfer
