module

public import GelfondSarnak.Transfer.WeightMeans
public import GelfondSarnak.Transfer.TentProductMove

@[expose] public section

/-! The common finite weighted translation identity with explicit error terms. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer
noncomputable section
open Classical

/-- Paper: b:sp-trans.
Averaging the exact translated interval estimate uses the original drawing
law throughout; shifts may depend on all coordinates of that original draw. -/
theorem weighted_shift_average {ι : Type*} [Fintype ι] (p : FiniteLaw ι)
    (A : ℤ) (L : ℕ) (W W₂ : ℤ → ι → ℝ) (G : ℤ → ℂ) (shift : ι → ℤ)
    {M R ε : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hW : ∀ n i, 0 ≤ W n i) (hWbound : ∀ n i, W n i ≤ M)
    (hG : ∀ n, ‖G n‖ ≤ 1) (hshift : ∀ i, ((shift i).natAbs : ℝ) ≤ R)
    (hmove : ∀ n i, |W (n + shift i) i - W n i| ≤ ε * W₂ n i) :
    ‖intervalSum A L (fun n => p.complex (fun i => (W n i : ℂ) * G n)) -
      intervalSum A L (fun n => p.complex (fun i => (W n i : ℂ) * G (n + shift i)))‖ ≤
      2 * R * M + ε * ∑ n ∈ Finset.range L, p.real (W₂ (A + n)) := by
  rw [intervalSum_complex, intervalSum_complex, ← p.complex_sub]
  apply (p.norm_complex_le _).trans
  calc
    _ ≤ p.real (fun i => 2 * R * M + ε * ∑ n ∈ Finset.range L, W₂ (A + n) i) := by
      apply p.real_mono
      intro i
      exact weighted_interval_shift A L (shift i) (fun n => W n i) (fun n => W₂ n i) G
        hM hε (fun n => hW n i) (fun n => hWbound n i) hG (hshift i) (fun n => hmove n i)
    _ = _ := by
      rw [p.real_add, p.real_const, p.real_const_mul]
      congr 2
      simp only [FiniteLaw.real, Finset.mul_sum]
      exact Finset.sum_comm

/-- Paper: b:sp-trans.
The insertion, exact endpoint, and pointwise movement errors are separate
and explicit before applying any exceptional-set estimate. -/
theorem weighted_translation_error {ι : Type*} [Fintype ι] (p : FiniteLaw ι)
    (A : ℤ) (L : ℕ) (W W₂ : ℤ → ι → ℝ) (G : ℤ → ℂ) (shift : ι → ℤ)
    {M R ε : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hW : ∀ n i, 0 ≤ W n i) (hWbound : ∀ n i, W n i ≤ M)
    (hG : ∀ n, ‖G n‖ ≤ 1) (hshift : ∀ i, ((shift i).natAbs : ℝ) ≤ R)
    (hmove : ∀ n i, |W (n + shift i) i - W n i| ≤ ε * W₂ n i) :
    ‖intervalSum A L G -
      intervalSum A L (fun n => p.complex (fun i => (W n i : ℂ) * G (n + shift i)))‖ ≤
      (∑ n ∈ Finset.range L, |p.real (W (A + n)) - 1|) + 2 * R * M +
        ε * ∑ n ∈ Finset.range L, p.real (W₂ (A + n)) := by
  let middle := intervalSum A L (fun n => p.complex (fun i => (W n i : ℂ) * G n))
  have hinsert := weighted_mean_insertion p A L W G (fun n => |p.real (W n) - 1|) hG
    (fun n => le_rfl)
  have hmoveSum := weighted_shift_average p A L W W₂ G shift hM hε hW hWbound hG hshift hmove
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
theorem weighted_translation_with_exceptions {ι : Type*} [Fintype ι] (p : FiniteLaw ι)
    (A : ℤ) (L : ℕ) (W W₂ : ℤ → ι → ℝ) (G : ℤ → ℂ) (shift : ι → ℤ)
    (bad : Finset ℕ) {M R ε η : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hW : ∀ n i, 0 ≤ W n i) (hWbound : ∀ n i, W n i ≤ M)
    (hW₂bound : ∀ n i, W₂ n i ≤ M)
    (hG : ∀ n, ‖G n‖ ≤ 1) (hshift : ∀ i, ((shift i).natAbs : ℝ) ≤ R)
    (hmove : ∀ n i, |W (n + shift i) i - W n i| ≤ ε * W₂ n i)
    (hmean : ∀ n ∈ Finset.range L, n ∉ bad → |p.real (W (A + n)) - 1| ≤ η)
    (hmean₂ : ∀ n ∈ Finset.range L, n ∉ bad → p.real (W₂ (A + n)) ≤ 1 + η) :
    ‖intervalSum A L G -
      intervalSum A L (fun n => p.complex (fun i => (W n i : ℂ) * G (n + shift i)))‖ ≤
      (L : ℝ) * η + ((Finset.range L ∩ bad).card : ℝ) * (M + 1) + 2 * R * M +
        ε * ((L : ℝ) * (1 + η) + ((Finset.range L ∩ bad).card : ℝ) * M) := by
  apply (weighted_translation_error p A L W W₂ G shift hM hε hW hWbound hG hshift hmove).trans
  apply add_le_add
  · exact add_le_add (weight_mean_error_on_interval p A L W bad hη hW hWbound hmean) le_rfl
  · exact mul_le_mul_of_nonneg_left
      (companion_weight_mean_on_interval p A L W₂ bad hη hW₂bound hmean₂) hε

/-- Paper: b:sp-trans. Normalization is by the dyadic inner scale `Y`,
not by the possibly much shorter tested interval. -/
theorem normalized_weighted_translation {ι : Type*} [Fintype ι] (p : FiniteLaw ι)
    (A : ℤ) (L : ℕ) (W : ℤ → ι → ℝ) (G : ℤ → ℂ) (shift : ι → ℤ)
    {Y E : ℝ} (hY : 0 < Y)
    (herror : ‖intervalSum A L G -
      intervalSum A L (fun n => p.complex (fun i => (W n i : ℂ) * G (n + shift i)))‖ ≤ E) :
    ‖(Y : ℂ)⁻¹ * intervalSum A L G - (Y : ℂ)⁻¹ *
      intervalSum A L (fun n => p.complex (fun i => (W n i : ℂ) * G (n + shift i)))‖ ≤ E / Y := by
  rw [← mul_sub, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY]
  calc
    _ ≤ Y⁻¹ * E := mul_le_mul_of_nonneg_left herror (by positivity)
    _ = _ := by ring

end
end GelfondSarnak.Transfer
