import GelfondSarnak.Baker.Plan
import LambertDigits.Resonance.Natural.BakerFiniteType

/-!
# The two-logarithm bound for a fixed pair, sign-free

Paper: `cllt:sparse`, eq. `cllt:jointbaker`, dependent case. `LambertDigits` proves
`baker_pair_linear_form_bound` for `q log v − p log u` with `q ≥ 1`. This file
removes the sign condition (`n < 0`, `n = 0`, `n > 0`) and proves
`PairLowerBoundStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Baker

open LambertDigits.Transcendence.LinearForms LambertDigits.Resonance.Geometry.Converse

theorem natAbs_cast_real (n : ℤ) : ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

/-- **Two-logarithm bound** for a fixed Baker pair, all signs. -/
theorem pairLowerBound : PairLowerBoundStatement := by
  intro b
  obtain ⟨C, hC, c, hc, hbound⟩ := baker_pair_linear_form_bound feldman_auxiliary_function
    algebraic_value_gap analytic_half_lattice_step kummer_parity_separation
    cw_parameter_arithmetic b
  have hlogu : 0 < Real.log (b.u : ℝ) := Real.log_pos b.u_gt_one
  refine ⟨C, min c (Real.log (b.u : ℝ)), hC, lt_min hc hlogu, ?_⟩
  intro m n hmn
  have hX : (2 : ℝ) ≤ max (max |(m : ℝ)| |(n : ℝ)|) 2 := le_max_right _ _
  have hXpow : (max (max |(m : ℝ)| |(n : ℝ)|) 2) ^ (-C) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hXnn : 0 ≤ (max (max |(m : ℝ)| |(n : ℝ)|) 2) ^ (-C) := Real.rpow_nonneg (by linarith) _
  have hmin_le : min c (Real.log (b.u : ℝ)) ≤ c := min_le_left _ _
  rcases lt_trichotomy n 0 with hn | hn | hn
  · -- `n < 0`: `m log u + n log v = −(|n| log v − m log u)`
    have hq : 1 ≤ n.natAbs := by omega
    have h := hbound m n.natAbs hq
    have hlh : logarithmicHeight m n.natAbs = max (max |(m : ℝ)| |(n : ℝ)|) 2 := by
      unfold logarithmicHeight
      rw [natAbs_cast_real]
    have heq : |(m : ℝ) * Real.log (b.u : ℝ) + (n : ℝ) * Real.log (b.v : ℝ)| =
        |cwLinearForm b m n.natAbs| := by
      unfold cwLinearForm
      rw [natAbs_cast_real, abs_of_neg (by exact_mod_cast hn : (n : ℝ) < 0), ← abs_neg]
      congr 1
      ring
    rw [heq, ← hlh]
    rw [hlh] at h ⊢
    exact (mul_le_mul_of_nonneg_right hmin_le hXnn).trans h
  · -- `n = 0`, `m ≠ 0`
    subst hn
    have hm : m ≠ 0 := by
      intro hm0
      exact hmn (by rw [hm0])
    have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
    simp only [Int.cast_zero, zero_mul, add_zero, abs_mul, abs_of_pos hlogu]
    calc min c (Real.log (b.u : ℝ)) * (max (max |(m : ℝ)| |(0 : ℝ)|) 2) ^ (-C)
        ≤ Real.log (b.u : ℝ) * 1 :=
          mul_le_mul (min_le_right _ _) (by simpa using hXpow) (by simpa using hXnn) hlogu.le
      _ ≤ |(m : ℝ)| * Real.log (b.u : ℝ) := by nlinarith
  · -- `n > 0`: `m log u + n log v = n log v − (−m) log u`
    have hq : 1 ≤ n.natAbs := by omega
    have h := hbound (-m) n.natAbs hq
    have hlh : logarithmicHeight (-m) n.natAbs = max (max |(m : ℝ)| |(n : ℝ)|) 2 := by
      unfold logarithmicHeight
      rw [natAbs_cast_real, Int.cast_neg, abs_neg]
    have heq : |(m : ℝ) * Real.log (b.u : ℝ) + (n : ℝ) * Real.log (b.v : ℝ)| =
        |cwLinearForm b (-m) n.natAbs| := by
      unfold cwLinearForm
      rw [natAbs_cast_real, abs_of_pos (by exact_mod_cast hn : (0 : ℝ) < n)]
      congr 1
      push_cast
      ring
    rw [heq]
    rw [hlh] at h
    exact (mul_le_mul_of_nonneg_right hmin_le hXnn).trans h

end GelfondSarnak.Baker
