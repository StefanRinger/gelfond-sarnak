module

public import GelfondSarnak.Probability.Kernels

@[expose] public section

/-! # Convex moments and restrictions of the original finite laws -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GelfondSarnak.FiniteLaw

variable {α : Type*} [Fintype α]

/-- Paper: b:sp-iteration. Repeated quadratic Jensen without changing the law. -/
theorem real_twoPow_le (p : FiniteLaw α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) (k : ℕ) :
    p.real f ^ (2 ^ k) ≤ p.real (fun a => f a ^ (2 ^ k)) := by
  induction k with
  | zero => simp only [pow_zero, pow_one, le_refl]
  | succ k ih =>
    simp only [pow_succ, pow_mul]
    apply (pow_le_pow_left₀ (pow_nonneg (p.real_nonneg hf) _) ih 2).trans
    exact p.real_sq_le _

/-- Paper: b:sp-iteration. Complex averages obey the same moment inequality. -/
theorem norm_complex_twoPow_le (p : FiniteLaw α) (f : α → ℂ) (k : ℕ) :
    ‖p.complex f‖ ^ (2 ^ k) ≤ p.real (fun a => ‖f a‖ ^ (2 ^ k)) :=
  (pow_le_pow_left₀ (norm_nonneg _) (p.norm_complex_le f) _).trans
    (p.real_twoPow_le _ (fun _ => norm_nonneg _) k)

/-- Paper: conditioning order in b:local-window.
Restricting to a good event only decreases a nonnegative original marginal. -/
theorem real_restrict_le (p : FiniteLaw α) (E : Set α) [DecidablePred (· ∈ E)]
    (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    p.real (fun a => if a ∈ E then f a else 0) ≤ p.real f := by
  apply p.real_mono
  intro a
  split_ifs
  · rfl
  · exact hf a

/-- Paper: conditioning order in b:local-window.
An arc bound remains an upper bound after restriction, without conditioning
or dividing by the good-event mass. -/
theorem real_restricted_indicator_le (p : FiniteLaw α) (E A : Set α)
    [DecidablePred (· ∈ E)] [DecidablePred (· ∈ A)] (B : ℝ)
    (hA : p.real (fun a => if a ∈ A then 1 else 0) ≤ B) :
    p.real (fun a => if a ∈ E ∧ a ∈ A then 1 else 0) ≤ B := by
  apply le_trans _ hA
  apply p.real_mono
  intro a
  split_ifs <;> simp_all

/-- Paper: b:local-window. A uniform conditional bound integrates against
an arbitrary bounded nonnegative data measure. -/
theorem weighted_kernel_bound (mass : α → ℝ) (hmass : ∀ a, 0 ≤ mass a)
    (M B : ℝ) (hM : ∑ a, mass a ≤ M) (hB : 0 ≤ B)
    (f : α → ℝ) (hf : ∀ a, f a ≤ B) :
    (∑ a, mass a * f a) ≤ M * B := by
  calc
    _ ≤ ∑ a, mass a * B := Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hf a) (hmass a))
    _ = (∑ a, mass a) * B := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hM hB

end GelfondSarnak.FiniteLaw
