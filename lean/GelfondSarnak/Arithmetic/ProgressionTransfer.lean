import GelfondSarnak.Targets.FiniteFourier

/-! Arithmetic-progression restrictions from uniform linear-phase bounds. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak
namespace Arithmetic
noncomputable section

/-- The finite Fourier expansion of one arithmetic-progression indicator. -/
theorem progression_sum_eq_fourier (indices : Finset ℕ) (f : ℕ → ℂ)
    (d : ℕ) [NeZero d] (a : ZMod d) :
    (∑ n ∈ indices.filter (fun n : ℕ => (n : ZMod d) = a), f n) =
      (d : ℂ)⁻¹ * ∑ k : ZMod d,
        ZMod.stdAddChar (-(k * a)) *
          ∑ n ∈ indices, f n * e (((k.val : ℝ) / (d : ℝ)) * (n : ℝ)) := by
  classical
  rw [Finset.sum_filter]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  have h := residue_indicator_eq_fourier d (n : ZMod d) a
  calc
    (if (n : ZMod d) = a then f n else 0) =
        f n * (if (n : ZMod d) = a then (1 : ℂ) else 0) := by split_ifs <;> simp
    _ = f n * ((d : ℂ)⁻¹ * ∑ k : ZMod d,
        ZMod.stdAddChar (k * ((n : ZMod d) - a))) := by rw [h]
    _ = _ := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, stdAddChar_mul_natCast_eq_e]
      ring

/-- Paper: a:weight-transfer.
The absolute coefficient mass of the progression Fourier expansion is exactly one,
so uniform linear-phase bounds retain their constant on every progression. -/
theorem progression_sum_bound (indices : Finset ℕ) (f : ℕ → ℂ)
    (bound : ℝ) (bound_nonneg : 0 ≤ bound)
    (linear_phase_bound : ∀ θ : ℝ,
      ‖∑ n ∈ indices, f n * e (θ * (n : ℝ))‖ ≤ bound)
    (d : ℕ) [NeZero d] (a : ZMod d) :
    ‖∑ n ∈ indices.filter (fun n : ℕ => (n : ZMod d) = a), f n‖ ≤ bound := by
  classical
  rw [progression_sum_eq_fourier, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (d : ℝ)⁻¹ * ∑ k : ZMod d,
        ‖ZMod.stdAddChar (-(k * a)) *
          ∑ n ∈ indices, f n * e (((k.val : ℝ) / (d : ℝ)) * (n : ℝ))‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (d : ℝ)⁻¹ * ∑ _k : ZMod d, bound := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro k _
      rw [norm_mul]
      simpa only [ZMod.stdAddChar_apply, Circle.norm_coe, one_mul] using linear_phase_bound
        ((k.val : ℝ) / (d : ℝ))
    _ = bound := by
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      have hd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
      field_simp

end
end Arithmetic
end GelfondSarnak
