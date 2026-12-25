module

public import GelfondSarnak.Foundation.Defect

@[expose] public section

/-!
# The two-point contraction formula

This module identifies the cosine definition of the carry defect with the
maximum norm loss of an isolated pair of digit transitions.
-/

noncomputable section

open scoped NNReal ComplexConjugate

namespace GelfondSarnak

theorem re_e (x : ℝ) : (e x).re = Real.cos (2 * Real.pi * x) := by
  rw [e_eq_exp]
  simp [Complex.exp_re]

theorem norm_one_add_e_sq (x : ℝ) :
    ‖1 + e x‖ ^ 2 = 4 * (Real.cos (Real.pi * x)) ^ 2 := by
  calc
    ‖1 + e x‖ ^ 2 = 2 + 2 * (e x).re := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add]
      simp [Complex.normSq_eq_norm_sq]
      norm_num
    _ = 2 + 2 * Real.cos (2 * Real.pi * x) := by rw [re_e]
    _ = 4 * (Real.cos (Real.pi * x)) ^ 2 := by
      rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.cos_two_mul]
      ring

/-- Paper: `b:mb-defect`, exact norm of a pair of unit phases. -/
theorem norm_one_add_e (x : ℝ) :
    ‖1 + e x‖ = 2 * Real.cos (Real.pi * circleNorm x) := by
  have hcos : Real.cos (Real.pi * circleNorm x) =
      Real.cos (Real.pi * (x - (round x : ℝ))) := by
    rw [circleNorm_eq_abs_sub_round]
    calc
      Real.cos (Real.pi * |x - (round x : ℝ)|) =
          Real.cos |Real.pi * (x - (round x : ℝ))| := by
        rw [abs_mul, abs_of_nonneg Real.pi_pos.le]
      _ = Real.cos (Real.pi * (x - (round x : ℝ))) := Real.cos_abs _
  have hnonneg : 0 ≤ Real.cos (Real.pi * circleNorm x) := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor <;> nlinarith [Real.pi_pos, circleNorm_nonneg x, circleNorm_le_half x]
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) hnonneg)).1
  calc
    ‖1 + e x‖ ^ 2 = 4 * (Real.cos (Real.pi * (x - (round x : ℝ)))) ^ 2 := by
      simpa only [e_sub_int] using norm_one_add_e_sq (x - (round x : ℝ))
    _ = (2 * Real.cos (Real.pi * circleNorm x)) ^ 2 := by rw [hcos]; ring

/-- Paper: `b:mb-defect`, a carry increment attains the finite maximum. -/
theorem digitDefect_attained {q : ℕ} (hq : 2 ≤ q) (w : ℕ → ℝ) :
    ∃ v : ℕ, 1 ≤ v ∧ v < q ∧ circleNorm (defectIncrement q w v) = digitDefect q w := by
  have hne : (Finset.Ico 1 q).Nonempty := ⟨1, Finset.mem_Ico.2 ⟨le_rfl, by omega⟩⟩
  obtain ⟨v, hv, heq⟩ := Finset.exists_mem_eq_sup (Finset.Ico 1 q) hne
    (fun v => ‖(defectIncrement q w v : AddCircle (1 : ℝ))‖₊)
  refine ⟨v, (Finset.mem_Ico.1 hv).1, (Finset.mem_Ico.1 hv).2, ?_⟩
  have hreal := congrArg (fun z : ℝ≥0 => (z : ℝ)) heq
  change digitDefect q w = circleNorm (defectIncrement q w v) at hreal
  exact hreal.symm

/-- Paper: `b:mb-defect`, every pair loss is at most the carry defect. -/
theorem pairLoss_le_carryDefect {q v : ℕ} (w : ℕ → ℝ) (hv₀ : 1 ≤ v) (hv : v < q) :
    2 - ‖1 + e (defectIncrement q w v)‖ ≤ carryDefect q w := by
  rw [norm_one_add_e]
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le (circleNorm_nonneg (defectIncrement q w v)))
    (show Real.pi * digitDefect q w ≤ Real.pi by
      nlinarith [Real.pi_pos, digitDefect_le_half q w])
    (mul_le_mul_of_nonneg_left (circleNorm_defectIncrement_le w hv₀ hv) Real.pi_pos.le)
  unfold carryDefect
  linarith

/-- Paper: `b:mb-defect`, an isolated pair realizes the exact carry loss. -/
theorem carryDefect_attained_as_pairLoss {q : ℕ} (hq : 2 ≤ q) (w : ℕ → ℝ) :
    ∃ v : ℕ, 1 ≤ v ∧ v < q ∧
      2 - ‖1 + e (defectIncrement q w v)‖ = carryDefect q w := by
  obtain ⟨v, hv₀, hv, heq⟩ := digitDefect_attained hq w
  refine ⟨v, hv₀, hv, ?_⟩
  rw [norm_one_add_e, heq]
  rfl

/-- Paper: `b:mb-defect`, equality with the maximum complex two-point norm loss. -/
theorem carryDefect_eq_max_pairLoss {q : ℕ} (hq : 2 ≤ q) (w : ℕ → ℝ) :
    carryDefect q w = (Finset.Ico 1 q).sup'
      ⟨1, Finset.mem_Ico.2 ⟨le_rfl, by omega⟩⟩
      (fun v => 2 - ‖1 + e (defectIncrement q w v)‖) := by
  apply le_antisymm
  · obtain ⟨v, hv₀, hv, heq⟩ := carryDefect_attained_as_pairLoss hq w
    rw [← heq]
    exact Finset.le_sup' (fun t : ℕ => (2 : ℝ) - ‖1 + e (defectIncrement q w t)‖)
      (Finset.mem_Ico.2 ⟨hv₀, hv⟩)
  · apply Finset.sup'_le _ _
    intro v hv
    exact pairLoss_le_carryDefect w (Finset.mem_Ico.1 hv).1 (Finset.mem_Ico.1 hv).2

end GelfondSarnak
