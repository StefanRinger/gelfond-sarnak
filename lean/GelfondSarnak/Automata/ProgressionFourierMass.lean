import GelfondSarnak.Automata.GridFourierComparison
import GelfondSarnak.GRH.LinearMinorRationalSum
import GelfondSarnak.GRH.PolynomialMixedGeometric
import GelfondSarnak.Foundation.Characters

/-!
# The Fourier character mass of an actual progression segment

The rational packing estimates imported here are unconditional finite
lemmas. No GRH parameter or analytic assumption occurs. The progression
has its original starting point, positive step and length inside the
original residue interval; its reduced period is never replaced by a
coprimality assumption on the step.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

/-- Paper: b:aut-progressions. Canonical representatives of the
whole finite grid enumerate the original full residue interval exactly. -/
theorem sum_grid_values_eq_range {Q : ℕ} [NeZero Q] (f : ℕ → ℝ) :
    (∑ x : ZMod Q, f x.val) = ∑ n ∈ Finset.range Q, f n := by
  cases Q with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ Q => exact Fin.sum_univ_eq_sum_range f (Q + 1)

/-- Paper: b:aut-progressions. The actual reduced denominator
of a rational progression step divides and is at most the original modulus. -/
theorem progression_denominator_le (Q step : ℕ) (hQ : 0 < Q) :
    ((step : ℚ) / Q).den ≤ Q := by
  have h := Rat.den_dvd (step : ℤ) (Q : ℤ)
  rw [Rat.divInt_eq_div] at h
  simp only [Int.cast_natCast] at h
  exact Nat.le_of_dvd hQ (Int.natCast_dvd_natCast.mp h)

/-- Paper: b:aut-progressions. A progression segment inside the
original interval has length at most the actual reduced period, including
noncoprime steps. -/
theorem progression_length_le_denominator (Q start step length : ℕ)
    (hQ : 0 < Q) (hstep : 0 < step)
    (hinside : ∀ n < length, start + step * n < Q) :
    length ≤ ((step : ℚ) / Q).den := by
  let approximation : ℚ := (step : ℚ) / Q
  have happroximation : 0 < approximation := by dsimp [approximation]; positivity
  have hnum : (1 : ℚ) ≤ (approximation.num : ℚ) := by
    exact_mod_cast (show (1 : ℤ) ≤ approximation.num from
      Int.add_one_le_iff.mpr (Rat.num_pos.mpr happroximation))
  have hQrat : (0 : ℚ) < Q := by exact_mod_cast hQ
  have hdenrat : (0 : ℚ) < approximation.den := by
    exact_mod_cast approximation.den_pos
  have hid : (step : ℚ) * approximation.den = (Q : ℚ) * approximation.num := by
    have h := Rat.num_div_den approximation
    change (approximation.num : ℚ) / approximation.den = (step : ℚ) / Q at h
    simpa only [mul_comm] using ((div_eq_div_iff hdenrat.ne' hQrat.ne').mp h).symm
  have hperiod : Q ≤ step * approximation.den := by
    have hrat : (Q : ℚ) ≤ (step : ℚ) * approximation.den := by
      rw [hid]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hnum hQrat.le
    exact_mod_cast hrat
  by_contra hlength
  have hdenlt : approximation.den < length := by dsimp [approximation]; omega
  have h := hinside approximation.den hdenlt
  omega

/-- Paper: b:aut-progressions. The actual rational-step capped
geometric kernel has total mass at most an absolute multiple of
`Q * (1 + log Q)`, uniformly in the reduced denominator. -/
theorem progression_kernel_mass_le (Q step length : ℕ) (hQ : 0 < Q)
    (hlength : length ≤ ((step : ℚ) / Q).den) :
    (∑ n ∈ Finset.range Q,
      GRH.linearMinorKernel length ((step : ℝ) / Q * (n : ℝ))) ≤
        72 * (Q : ℝ) * (1 + Real.log Q) := by
  let approximation : ℚ := (step : ℚ) / Q
  have hdenle : approximation.den ≤ Q := progression_denominator_le Q step hQ
  have hden : (0 : ℝ) < approximation.den := by exact_mod_cast approximation.den_pos
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hQone : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have hlogQ : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg hQone
  have hlengthReal : (length : ℝ) ≤ approximation.den := by exact_mod_cast hlength
  have hdenReal : (approximation.den : ℝ) ≤ Q := by exact_mod_cast hdenle
  by_cases hone : approximation.den = 1
  · have hlengthOne : (length : ℝ) ≤ 1 := by simpa only [hone, Nat.cast_one] using hlengthReal
    calc
      _ ≤ ∑ _n ∈ Finset.range Q, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        exact (GRH.truncatedReciprocal_le_height _ _).trans hlengthOne
      _ = (Q : ℝ) := by simp
      _ ≤ _ := by nlinarith [mul_nonneg hQr.le hlogQ]
  · have htwo : 2 ≤ approximation.den := by have := approximation.den_pos; omega
    have happrox : |(step : ℝ) / Q - (approximation : ℝ)| ≤
        1 / (approximation.den : ℝ) ^ 2 := by
      simp only [approximation, Rat.cast_div, Rat.cast_natCast, sub_self, abs_zero]
      positivity
    have hmass := GRH.rational_linear_kernel_sum_le approximation htwo
      ((step : ℝ) / Q) happrox length (Nat.cast_nonneg _) (Finset.range Q) Q
      (by intro n hn; exact (Finset.mem_range.mp hn).le)
    have hlog : Real.log (approximation.den : ℝ) ≤ Real.log Q :=
      Real.log_le_log hden hdenReal
    have hbudget : 4 * (length : ℝ) + 8 * (approximation.den : ℝ) *
        (1 + Real.log approximation.den) ≤
        12 * (approximation.den : ℝ) * (1 + Real.log Q) := by
      calc
        _ ≤ 4 * (approximation.den : ℝ) + 8 * (approximation.den : ℝ) *
            (1 + Real.log Q) :=
          add_le_add (mul_le_mul_of_nonneg_left hlengthReal (by norm_num))
            (mul_le_mul_of_nonneg_left (show 1 + Real.log (approximation.den : ℝ) ≤ 1 + Real.log Q by linarith) (by positivity))
        _ ≤ _ := by nlinarith [mul_nonneg hden.le hlogQ]
    have hblocks : ((Q / (approximation.den / 2) + 1 : ℕ) : ℝ) ≤
        6 * (Q : ℝ) / approximation.den := by
      have h := GRH.half_denominator_block_count_le approximation.den Q htwo
      have honeDiv : 1 ≤ (Q : ℝ) / approximation.den := (one_le_div hden).mpr hdenReal
      calc
        _ ≤ 3 * ((Q : ℝ) / approximation.den + 1) := h
        _ ≤ 6 * ((Q : ℝ) / approximation.den) := by linarith
        _ = _ := by ring
    calc
      _ ≤ _ := hmass
      _ ≤ (6 * (Q : ℝ) / approximation.den) *
          (12 * (approximation.den : ℝ) * (1 + Real.log Q)) :=
        mul_le_mul hblocks hbudget (by positivity) (by positivity)
      _ = _ := by field_simp; ring

/-- Paper: b:aut-progressions. The exact character sum along the
original arithmetic progression has its actual rational geometric bound. -/
theorem progression_character_sum_le_kernel {Q : ℕ} [NeZero Q]
    (start step length : ℕ) (frequency : ZMod Q) :
    ‖∑ n ∈ Finset.range length,
      ZMod.stdAddChar (((start + step * n : ℕ) : ZMod Q) * frequency)‖ ≤
        GRH.linearMinorKernel length ((step : ℝ) / Q * (frequency.val : ℝ)) := by
  have hterm (n : ℕ) :
      ZMod.stdAddChar (((start + step * n : ℕ) : ZMod Q) * frequency) =
        e (((step : ℝ) / Q * (frequency.val : ℝ)) * (n : ℝ) +
          (start : ℝ) / Q * (frequency.val : ℝ)) := by
    rw [mul_comm, stdAddChar_mul_natCast_eq_e]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  apply GRH.linear_sum_le_capped_kernel (Finset.range length)
  · simpa only [Finset.coe_range] using (Set.ordConnected_Iio : Set.OrdConnected (Set.Iio length))
  · simp

/-- Paper: b:aut-progressions. The original progression has
unnormalized Fourier character mass `O(Q log Q)`, uniformly in both
endpoints and in every positive step, including noncoprime steps. -/
theorem progression_fourier_character_mass_le {Q : ℕ} [NeZero Q]
    (start step length : ℕ) (hstep : 0 < step)
    (hinside : ∀ n < length, start + step * n < Q) :
    (∑ frequency : ZMod Q,
      ‖∑ n ∈ Finset.range length,
        ZMod.stdAddChar (((start + step * n : ℕ) : ZMod Q) * frequency)‖) ≤
          72 * (Q : ℝ) * (1 + Real.log Q) := by
  calc
    _ ≤ ∑ frequency : ZMod Q,
        GRH.linearMinorKernel length ((step : ℝ) / Q * (frequency.val : ℝ)) := by
      apply Finset.sum_le_sum
      intro frequency hfrequency
      exact progression_character_sum_le_kernel start step length frequency
    _ = ∑ n ∈ Finset.range Q,
        GRH.linearMinorKernel length ((step : ℝ) / Q * (n : ℝ)) :=
      sum_grid_values_eq_range (Q := Q)
        (fun n => GRH.linearMinorKernel length ((step : ℝ) / Q * (n : ℝ)))
    _ ≤ _ := progression_kernel_mass_le Q step length (NeZero.pos Q)
      (progression_length_le_denominator Q start step length (NeZero.pos Q) hstep hinside)

end
end GelfondSarnak.Automata
