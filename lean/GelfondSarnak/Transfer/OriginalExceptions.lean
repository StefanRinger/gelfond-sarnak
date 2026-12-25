module

public import GelfondSarnak.Transfer.CommonWeightTranslation

@[expose] public section

/-! Deleting failures is charged to their unchanged original indices and sampling law. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer
noncomputable section
open Classical

/-- The actual weighted expectation is bounded by the original weight height. -/
theorem weighted_expectation_bound {ν : Type*} [Fintype ν] (p : FiniteLaw ν)
    (W : ν → ℝ) (V : ν → ℂ) {M : ℝ}
    (hW : ∀ i, 0 ≤ W i) (hWbound : ∀ i, W i ≤ M) (hV : ∀ i, ‖V i‖ ≤ 1) :
    ‖p.complex (fun i => (W i : ℂ) * V i)‖ ≤ M := by
  apply p.norm_complex_le_const
  intro i
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hW i)]
  exact (mul_le_mul_of_nonneg_left (hV i) (hW i)).trans (by simpa using hWbound i)

/-- Paper: b:sp-trans.
Deleting the original bad indices costs their original cardinality times
the original weight height. -/
theorem original_exception_deletion {ν : Type*} [Fintype ν] (p : FiniteLaw ν)
    (A : ℤ) (L : ℕ) (W : ℤ → ν → ℝ) (V : ℤ → ν → ℂ) (bad : Finset ℕ) {M : ℝ}
    (hW : ∀ n i, 0 ≤ W n i) (hWbound : ∀ n i, W n i ≤ M) (hV : ∀ n i, ‖V n i‖ ≤ 1) :
    ‖intervalSum A L (fun n => p.complex (fun i => (W n i : ℂ) * V n i)) -
      ∑ n ∈ Finset.range L, if n ∈ bad then 0 else
        p.complex (fun i => (W (A + n) i : ℂ) * V (A + n) i)‖ ≤
        ((Finset.range L ∩ bad).card : ℝ) * M := by
  unfold intervalSum
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ‖∑ n ∈ Finset.range L, if n ∈ bad then
        p.complex (fun i => (W (A + n) i : ℂ) * V (A + n) i) else 0‖ := by
      congr 1
      apply Finset.sum_congr rfl
      intro n _
      split_ifs <;> simp
    _ ≤ ∑ n ∈ Finset.range L, if n ∈ bad then M else 0 := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro n _
      split_ifs
      · exact weighted_expectation_bound p _ _ (hW _) (hWbound _) (hV _)
      · simp
    _ = _ := by
      rw [← Finset.sum_filter]
      have he : (Finset.range L).filter (fun n => n ∈ bad) = Finset.range L ∩ bad := by
        ext n
        simp
      rw [he]
      simp

/-- Paper: b:sp-trans.
At the paper's height and exceptional count, deleting failures costs exactly
at most the original constant times `N^(-9 G₀)` after dyadic normalization. -/
theorem normalized_original_exception_deletion {ν : Type*} [Fintype ν] (p : FiniteLaw ν)
    (A : ℤ) (L : ℕ) (W : ℤ → ν → ℝ) (V : ℤ → ν → ℂ) (bad : Finset ℕ)
    {Y N C : ℝ} (hY : 0 < Y) (hN : 0 < N) (G : ℕ)
    (hW : ∀ n i, 0 ≤ W n i) (hWbound : ∀ n i, W n i ≤ N ^ (G : ℝ))
    (hV : ∀ n i, ‖V n i‖ ≤ 1)
    (hbad : ((Finset.range L ∩ bad).card : ℝ) ≤ C * Y * N ^ (-(10 * (G : ℝ)))) :
    ‖(Y : ℂ)⁻¹ * intervalSum A L (fun n => p.complex (fun i => (W n i : ℂ) * V n i)) -
      (Y : ℂ)⁻¹ * ∑ n ∈ Finset.range L, if n ∈ bad then 0 else
        p.complex (fun i => (W (A + n) i : ℂ) * V (A + n) i)‖ ≤
        C * N ^ (-(9 * (G : ℝ))) := by
  rw [← mul_sub, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY]
  calc
    _ ≤ Y⁻¹ * (((Finset.range L ∩ bad).card : ℝ) * N ^ (G : ℝ)) :=
      mul_le_mul_of_nonneg_left (original_exception_deletion p A L W V bad hW hWbound hV) (by positivity)
    _ ≤ Y⁻¹ * ((C * Y * N ^ (-(10 * (G : ℝ)))) * N ^ (G : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hbad (Real.rpow_nonneg hN.le _)) (by positivity)
    _ = C * N ^ (-(9 * (G : ℝ))) := by
      have he : N ^ (-(10 * (G : ℝ))) * N ^ (G : ℝ) = N ^ (-(9 * (G : ℝ))) := by
        rw [← Real.rpow_add hN]; congr 1; ring
      calc
        _ = C * (N ^ (-(10 * (G : ℝ))) * N ^ (G : ℝ)) := by field_simp [hY.ne']
        _ = _ := by rw [he]

end
end GelfondSarnak.Transfer
