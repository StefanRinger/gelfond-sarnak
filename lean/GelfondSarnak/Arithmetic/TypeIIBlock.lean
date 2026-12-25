import GelfondSarnak.Arithmetic.TransferInterface
import GelfondSarnak.Arithmetic.DivisorMoments
import GelfondSarnak.Arithmetic.Dyadic

/-! Dyadic Type-II transfer with the exact divisor coefficient norm. -/

set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak
namespace Arithmetic
noncomputable section

/-- A common positive logarithmic budget, before the final absolute-constant comparison. -/
def transferLog (X : ℝ) : ℝ := 1 + Real.log (4 * X)

theorem transferLog_one_le {X : ℝ} (hX : 1 ≤ X) : 1 ≤ transferLog X := by
  have := Real.log_nonneg (by linarith : 1 ≤ 4 * X)
  unfold transferLog
  linarith

/-- Paper: a:weight-transfer, a:glob-divisor-moments.
The divisor coefficient enters Type II through its actual squared norm. -/
theorem divisorCoefficient_block_l2_bound {X : ℝ} (hX : 1 ≤ X) (Y : ℕ)
    (hY : 1 ≤ Y) (hYX : (Y : ℝ) < 2 * X) (b : ℕ → ℂ)
    (bounded : ∀ n : ℕ, ‖b n‖ ≤ (divisorCount 2 n : ℝ)) :
    Real.sqrt (∑ n ∈ Finset.Ico Y (2 * Y), ‖b n‖ ^ 2) ≤
      2 * Real.sqrt (Y : ℝ) * transferLog X ^ 2 := by
  have hYreal : 1 ≤ (Y : ℝ) := by exact_mod_cast hY
  have hYpos : 0 ≤ (Y : ℝ) := Nat.cast_nonneg _
  have hL : 1 ≤ transferLog X := transferLog_one_le hX
  have hsum : (∑ n ∈ Finset.Ico Y (2 * Y), ‖b n‖ ^ 2) ≤
      2 * (Y : ℝ) * transferLog X ^ 3 := by
    calc
      _ ≤ ∑ n ∈ Finset.Ico Y (2 * Y), (divisorCount 2 n : ℝ) ^ 2 := by
        apply Finset.sum_le_sum
        intro n _
        exact pow_le_pow_left₀ (norm_nonneg _) (bounded n) 2
      _ ≤ ∑ n ∈ Finset.Icc 1 (2 * Y), (divisorCount 2 n : ℝ) ^ 2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro n hn
          have := Finset.mem_Ico.mp hn
          exact Finset.mem_Icc.mpr ⟨hY.trans this.1, this.2.le⟩
        · intro n _ _
          positivity
      _ ≤ 2 * (Y : ℝ) * (1 + Real.log (2 * (Y : ℝ))) ^ 3 := by
        have h := divisor_square_moment 2 (by decide) (2 * (Y : ℝ)) (by linarith)
        have hfloor : ⌊2 * (Y : ℝ)⌋₊ = 2 * Y := by
          rw [show 2 * (Y : ℝ) = ((2 * Y : ℕ) : ℝ) by norm_cast]
          exact Nat.floor_natCast _
        simpa only [hfloor, Nat.reducePow, Nat.add_one_sub_one] using h
      _ ≤ _ := by
        have hbase : 0 ≤ 1 + Real.log (2 * (Y : ℝ)) := by
          have := Real.log_nonneg (by linarith : 1 ≤ 2 * (Y : ℝ))
          linarith
        have hlog : 1 + Real.log (2 * (Y : ℝ)) ≤ transferLog X := by
          unfold transferLog
          have hh := Real.log_le_log
            (by positivity : 0 < 2 * (Y : ℝ))
            (by linarith : 2 * (Y : ℝ) ≤ 4 * X)
          linarith
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase hlog 3) (by positivity)
  have hcube : transferLog X ^ 3 ≤ transferLog X ^ 4 := by
    have := mul_le_mul_of_nonneg_left hL (pow_nonneg (by linarith : 0 ≤ transferLog X) 3)
    simpa [pow_succ] using this
  have hroot : (Real.sqrt (∑ n ∈ Finset.Ico Y (2 * Y), ‖b n‖ ^ 2)) ^ 2 =
      ∑ n ∈ Finset.Ico Y (2 * Y), ‖b n‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg (fun n _ => sq_nonneg ‖b n‖))
  have hsqrtY := Real.sq_sqrt hYpos
  have hnonnegative : 0 ≤ 2 * Real.sqrt (Y : ℝ) * transferLog X ^ 2 := by positivity
  have hbound : (Real.sqrt (∑ n ∈ Finset.Ico Y (2 * Y), ‖b n‖ ^ 2)) ^ 2 ≤
      (2 * Real.sqrt (Y : ℝ) * transferLog X ^ 2) ^ 2 := by
    rw [hroot]
    calc
      _ ≤ 2 * (Y : ℝ) * transferLog X ^ 3 := hsum
      _ ≤ 2 * (Y : ℝ) * transferLog X ^ 4 :=
        mul_le_mul_of_nonneg_left hcube (by positivity)
      _ ≤ 4 * (Y : ℝ) * transferLog X ^ 4 := by
        have := mul_nonneg hYpos (pow_nonneg (by linarith : 0 ≤ transferLog X) 4)
        nlinarith
      _ = _ := by
        calc
          _ = 4 * (Real.sqrt (Y : ℝ)) ^ 2 * transferLog X ^ 4 := by rw [hsqrtY]
          _ = _ := by ring
  exact (sq_le_sq₀ (Real.sqrt_nonneg _) hnonnegative).mp hbound

/-- Scaling a bounded row coefficient to the unit ball preserves the exact product mask. -/
theorem typeIISum_scale_rows {X : ℝ} (f : ℕ → ℂ) (interval : SummationInterval X)
    (M Y : ℕ) (a b : ℕ → ℂ) (H : ℝ) (hH : H ≠ 0) :
    typeIISum f interval M Y a b =
      (H : ℂ) * typeIISum f interval M Y (fun m => a m / (H : ℂ)) b := by
  unfold typeIISum
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro n _
  have hHzero : (H : ℂ) ≠ 0 := by exact_mod_cast hH
  field_simp

/-- Paper: a:weight-transfer.
One relevant Type-II block has a fixed logarithmic loss, without replacing
its column squared norm by an exceptional-value estimate. -/
theorem typeII_block_bound {X U E C : ℝ} {f : ℕ → ℂ}
    (estimate : TypeIIEstimate X U E C f) (hX : 1 ≤ X) (hC : 1 ≤ C) (hE : 0 ≤ E)
    (interval : SummationInterval X) (M Y : ℕ) (hM : 1 ≤ M) (hY : 1 ≤ Y)
    (hMU : U / 2 < (M : ℝ)) (hYU : U / 2 < (Y : ℝ))
    (hXY : X / 4 < (M : ℝ) * (Y : ℝ)) (hYX : (M : ℝ) * (Y : ℝ) < 2 * X)
    (a b : ℕ → ℂ) (H : ℝ) (hH : 0 < H)
    (bounded_a : ∀ m ∈ Finset.Ico M (2 * M), ‖a m‖ ≤ H)
    (bounded_b : ∀ n : ℕ, ‖b n‖ ≤ (divisorCount 2 n : ℝ)) :
    ‖typeIISum f interval M Y a b‖ ≤
      4 * C * X * E * H * transferLog X ^ 2 := by
  have hYreal : (Y : ℝ) < 2 * X := by
    have hMreal : 1 ≤ (M : ℝ) := by exact_mod_cast hM
    nlinarith [show 0 ≤ (Y : ℝ) from Nat.cast_nonneg Y]
  have hnormalized : ∀ m ∈ Finset.Ico M (2 * M), ‖a m / (H : ℂ)‖ ≤ 1 := by
    intro m hm
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hH]
    exact (div_le_one hH).mpr (bounded_a m hm)
  have hbound := estimate interval M Y hM hY hMU hYU hXY hYX
    (fun m => a m / (H : ℂ)) b hnormalized
  have hsqrtC : Real.sqrt C ≤ C := Real.sqrt_le_self_iff.mpr (Or.inr hC)
  rw [typeIISum_scale_rows f interval M Y a b H (ne_of_gt hH), norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hH]
  calc
    _ ≤ H * (Real.sqrt C * (M : ℝ) * Real.sqrt (Y : ℝ) * E *
        Real.sqrt (∑ n ∈ Finset.Ico Y (2 * Y), ‖b n‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hbound hH.le
    _ ≤ H * (C * (M : ℝ) * Real.sqrt (Y : ℝ) * E *
        (2 * Real.sqrt (Y : ℝ) * transferLog X ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ hH.le
      apply mul_le_mul _ (divisorCoefficient_block_l2_bound hX Y hY hYreal b bounded_b)
        (Real.sqrt_nonneg _) (by positivity)
      gcongr
    _ = 2 * C * ((M : ℝ) * (Y : ℝ)) * E * H * transferLog X ^ 2 := by
      calc
        _ = 2 * C * (M : ℝ) * E * H * transferLog X ^ 2 * (Real.sqrt (Y : ℝ)) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg Y)]; ring
    _ ≤ _ := by
      have hfactor : 0 ≤ 2 * C * E * H * transferLog X ^ 2 := by positivity
      have h := mul_le_mul_of_nonneg_left hYX.le hfactor
      nlinarith

end
end Arithmetic
end GelfondSarnak
