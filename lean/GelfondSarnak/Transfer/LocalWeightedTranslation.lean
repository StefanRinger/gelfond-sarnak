module

public import GelfondSarnak.Transfer.WeightedTranslation

@[expose] public section

/-! Weighted translation needs movement only at the tested original integers. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer
noncomputable section
open Classical

/-- Paper: b:sp-trans.
For each original draw the movement error is measured against the original
companion weight, after the exact interval-translation endpoint error. -/
theorem weighted_interval_shift_local (A : ℤ) (L : ℕ) (b : ℤ)
    (W W₂ : ℤ → ℝ) (G : ℤ → ℂ) {M R ε : ℝ}
    (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hW : ∀ n, 0 ≤ W n) (hWbound : ∀ n, W n ≤ M)
    (hG : ∀ n, ‖G n‖ ≤ 1) (hb : (b.natAbs : ℝ) ≤ R)
    (hmove : ∀ n ∈ Finset.range L, |W (A + n + b) - W (A + n)| ≤ ε * W₂ (A + n)) :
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
        intro n hn
        simp only [F, ← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (hG _) (abs_nonneg _)).trans (by simpa using hmove n hn)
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


/-- Paper: b:sp-trans.
Averaging the exact translated interval estimate uses the original drawing
law throughout; shifts may depend on all coordinates of that original draw. -/
theorem weighted_shift_average_local {ι : Type*} [Fintype ι] (p : FiniteLaw ι)
    (A : ℤ) (L : ℕ) (W W₂ : ℤ → ι → ℝ) (G : ℤ → ℂ) (shift : ι → ℤ)
    {M R ε : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hW : ∀ n i, 0 ≤ W n i) (hWbound : ∀ n i, W n i ≤ M)
    (hG : ∀ n, ‖G n‖ ≤ 1) (hshift : ∀ i, ((shift i).natAbs : ℝ) ≤ R)
    (hmove : ∀ n ∈ Finset.range L, ∀ i, |W (A + n + shift i) i - W (A + n) i| ≤ ε * W₂ (A + n) i) :
    ‖intervalSum A L (fun n => p.complex (fun i => (W n i : ℂ) * G n)) -
      intervalSum A L (fun n => p.complex (fun i => (W n i : ℂ) * G (n + shift i)))‖ ≤
      2 * R * M + ε * ∑ n ∈ Finset.range L, p.real (W₂ (A + n)) := by
  rw [intervalSum_complex, intervalSum_complex, ← p.complex_sub]
  apply (p.norm_complex_le _).trans
  calc
    _ ≤ p.real (fun i => 2 * R * M + ε * ∑ n ∈ Finset.range L, W₂ (A + n) i) := by
      apply p.real_mono
      intro i
      exact weighted_interval_shift_local A L (shift i) (fun n => W n i) (fun n => W₂ n i) G
        hM hε (fun n => hW n i) (fun n => hWbound n i) hG (hshift i) (fun n hn => hmove n hn i)
    _ = _ := by
      rw [p.real_add, p.real_const, p.real_const_mul]
      congr 2
      simp only [FiniteLaw.real, Finset.mul_sum]
      exact Finset.sum_comm

/-- Paper: b:sp-trans.
The insertion, exact endpoint, and pointwise movement errors are separate
and explicit before applying any exceptional-set estimate. -/
theorem weighted_translation_error_local {ι : Type*} [Fintype ι] (p : FiniteLaw ι)
    (A : ℤ) (L : ℕ) (W W₂ : ℤ → ι → ℝ) (G : ℤ → ℂ) (shift : ι → ℤ)
    {M R ε : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hW : ∀ n i, 0 ≤ W n i) (hWbound : ∀ n i, W n i ≤ M)
    (hG : ∀ n, ‖G n‖ ≤ 1) (hshift : ∀ i, ((shift i).natAbs : ℝ) ≤ R)
    (hmove : ∀ n ∈ Finset.range L, ∀ i, |W (A + n + shift i) i - W (A + n) i| ≤ ε * W₂ (A + n) i) :
    ‖intervalSum A L G -
      intervalSum A L (fun n => p.complex (fun i => (W n i : ℂ) * G (n + shift i)))‖ ≤
      (∑ n ∈ Finset.range L, |p.real (W (A + n)) - 1|) + 2 * R * M +
        ε * ∑ n ∈ Finset.range L, p.real (W₂ (A + n)) := by
  let middle := intervalSum A L (fun n => p.complex (fun i => (W n i : ℂ) * G n))
  have hinsert := weighted_mean_insertion p A L W G (fun n => |p.real (W n) - 1|) hG
    (fun n => le_rfl)
  have hmoveSum := weighted_shift_average_local p A L W W₂ G shift hM hε hW hWbound hG hshift hmove
  calc
    _ = ‖(intervalSum A L G - middle) +
        (middle - intervalSum A L (fun n => p.complex (fun i => (W n i : ℂ) * G (n + shift i))))‖ := by
      congr 1
      ring
    _ ≤ ‖intervalSum A L G - middle‖ +
        ‖middle - intervalSum A L (fun n => p.complex (fun i => (W n i : ℂ) * G (n + shift i)))‖ :=
      norm_add_le _ _
    _ ≤ _ := by
      have h := add_le_add hinsert hmoveSum
      simpa only [add_assoc] using h

/-- Paper: b:sp-trans.
The full common weight calculation keeps the original exceptional set,
the true enlarged weight mean, and both endpoint strips. All constants
are explicit and independent of the complex test function. -/
theorem weighted_translation_with_exceptions_local {ι : Type*} [Fintype ι] (p : FiniteLaw ι)
    (A : ℤ) (L : ℕ) (W W₂ : ℤ → ι → ℝ) (G : ℤ → ℂ) (shift : ι → ℤ)
    (bad : Finset ℕ) {M R ε η : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hW : ∀ n i, 0 ≤ W n i) (hWbound : ∀ n i, W n i ≤ M)
    (hW₂bound : ∀ n i, W₂ n i ≤ M)
    (hG : ∀ n, ‖G n‖ ≤ 1) (hshift : ∀ i, ((shift i).natAbs : ℝ) ≤ R)
    (hmove : ∀ n ∈ Finset.range L, ∀ i, |W (A + n + shift i) i - W (A + n) i| ≤ ε * W₂ (A + n) i)
    (hmean : ∀ n ∈ Finset.range L, n ∉ bad → |p.real (W (A + n)) - 1| ≤ η)
    (hmean₂ : ∀ n ∈ Finset.range L, n ∉ bad → p.real (W₂ (A + n)) ≤ 1 + η) :
    ‖intervalSum A L G -
      intervalSum A L (fun n => p.complex (fun i => (W n i : ℂ) * G (n + shift i)))‖ ≤
      (L : ℝ) * η + ((Finset.range L ∩ bad).card : ℝ) * (M + 1) + 2 * R * M +
        ε * ((L : ℝ) * (1 + η) + ((Finset.range L ∩ bad).card : ℝ) * M) := by
  apply (weighted_translation_error_local p A L W W₂ G shift hM hε hW hWbound hG hshift hmove).trans
  apply add_le_add
  · exact add_le_add (weight_mean_error_on_interval p A L W bad hη hW hWbound hmean) le_rfl
  · exact mul_le_mul_of_nonneg_left
      (companion_weight_mean_on_interval p A L W₂ bad hη hW₂bound hmean₂) hε


end
end GelfondSarnak.Transfer
