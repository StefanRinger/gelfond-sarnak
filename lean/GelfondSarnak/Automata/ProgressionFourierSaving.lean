import GelfondSarnak.Automata.CenteredGridFourier
import GelfondSarnak.Automata.ProgressionFourierMass

/-!
# A power saving on every original arithmetic progression

The logarithmic Fourier cost is absorbed explicitly into half the
coefficient saving. Applying the result to the constructed centered
window bound gives a uniform estimate on every actual progression
segment, without any comparison, digit-transfer or GRH hypothesis.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

/-- Paper: b:aut-progressions. A logarithmic Fourier loss is
bounded by an explicit positive power at every scale at least one. -/
theorem progression_logarithm_le_power (scale exponent : ℝ)
    (hscale : 1 ≤ scale) (hexponent : 0 < exponent) :
    1 + Real.log scale ≤ (1 + exponent⁻¹) * scale ^ exponent := by
  have hpositive : 0 < scale := lt_of_lt_of_le zero_lt_one hscale
  have hpower : 1 ≤ scale ^ exponent := Real.one_le_rpow hscale hexponent.le
  have hexp := Real.add_one_le_exp (Real.log scale * exponent)
  rw [← Real.rpow_def_of_pos hpositive exponent] at hexp
  have hlog : Real.log scale ≤ scale ^ exponent / exponent := by
    apply (le_div_iff₀ hexponent).mpr
    linarith
  calc
    _ ≤ scale ^ exponent + scale ^ exponent / exponent := add_le_add hpower hlog
    _ = _ := by ring

/-- Paper: b:aut-progressions. The full Fourier logarithm
cost consumes only half of an arbitrary positive coefficient saving. -/
theorem progression_logarithmic_power_budget (scale saving : ℝ)
    (hscale : 1 ≤ scale) (hsaving : 0 < saving) :
    scale ^ (-saving) * scale * (1 + Real.log scale) ≤
      (1 + (saving / 2)⁻¹) * scale ^ (1 - saving / 2) := by
  have hpositive : 0 < scale := lt_of_lt_of_le zero_lt_one hscale
  have hlog := progression_logarithm_le_power scale (saving / 2) hscale (by positivity)
  calc
    _ ≤ scale ^ (-saving) * scale *
        ((1 + (saving / 2)⁻¹) * scale ^ (saving / 2)) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = (1 + (saving / 2)⁻¹) *
        (scale ^ (-saving) * scale ^ (1 : ℝ) * scale ^ (saving / 2)) := by
      rw [Real.rpow_one]
      ring
    _ = _ := by
      rw [← Real.rpow_add hpositive, ← Real.rpow_add hpositive]
      congr 1
      congr 1
      ring

/-- Paper: b:aut-progressions. A uniform normalized Fourier
coefficient power saving implies a uniform power saving along every
original progression segment, with an explicit constant and exponent. -/
theorem norm_grid_progression_sum_le {Q : ℕ} [NeZero Q]
    (f : ZMod Q → ℂ) (saving constant : ℝ)
    (hsaving : 0 < saving) (hconstant : 0 ≤ constant)
    (hfourier : ∀ frequency,
      ‖normalizedGridFourier f frequency‖ ≤ constant * (Q : ℝ) ^ (-saving))
    (start step length : ℕ) (hstep : 0 < step)
    (hinside : ∀ n < length, start + step * n < Q) :
    ‖∑ n ∈ Finset.range length, f ((start + step * n : ℕ) : ZMod Q)‖ ≤
      (72 * constant * (1 + (saving / 2)⁻¹)) * (Q : ℝ) ^ (1 - saving / 2) := by
  have hQ : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q from NeZero.pos Q)
  calc
    _ ≤ (constant * (Q : ℝ) ^ (-saving)) *
        ∑ frequency : ZMod Q,
          ‖∑ n ∈ Finset.range length,
            ZMod.stdAddChar (((start + step * n : ℕ) : ZMod Q) * frequency)‖ :=
      norm_sum_le_fourier_character_mass (Finset.range length)
        (fun n => ((start + step * n : ℕ) : ZMod Q)) f _ hfourier
    _ ≤ (constant * (Q : ℝ) ^ (-saving)) *
        (72 * (Q : ℝ) * (1 + Real.log Q)) :=
      mul_le_mul_of_nonneg_left
        (progression_fourier_character_mass_le start step length hstep hinside) (by positivity)
    _ = (72 * constant) * ((Q : ℝ) ^ (-saving) * (Q : ℝ) * (1 + Real.log Q)) := by ring
    _ ≤ (72 * constant) *
        ((1 + (saving / 2)⁻¹) * (Q : ℝ) ^ (1 - saving / 2)) :=
      mul_le_mul_of_nonneg_left (progression_logarithmic_power_budget Q saving hQ hsaving)
        (by positivity)
    _ = _ := by ring

namespace ResetFrame

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
  {M : Automaton q S} (F : ResetFrame M)

/-- Paper: b:aut-progressions. All actual centered transition
entries have a power-saving sum on every original progression segment.
The saving and constant precede every length, entry, exit, starting point,
positive step and segment length. No analytic input remains. -/
theorem exists_centeredEntry_progression_bound (hq : 2 ≤ q) :
    ∃ saving constant : ℝ, 0 < saving ∧ 0 < constant ∧
      ∀ (digitLength : ℕ) (incoming outgoing : Automaton.ImageState (S := S)),
        M.HasImageHistory incoming → ∀ (start step length : ℕ), 0 < step →
          (∀ n < length, start + step * n < q ^ digitLength) →
          ‖∑ n ∈ Finset.range length,
            F.centeredWindowEntry hq incoming outgoing
              (fixedLSDWord (q := q) (by omega) digitLength (start + step * n))‖ ≤
            constant * ((q : ℝ) ^ digitLength) ^ (1 - saving) := by
  obtain ⟨saving, constant, hsaving, hconstant, hfourier⟩ :=
    F.exists_centeredGrid_fourier_bound hq
  refine ⟨saving / 2, 72 * constant * (1 + (saving / 2)⁻¹), by positivity, by positivity, ?_⟩
  intro digitLength incoming outgoing history start step length hstep hinside
  letI : NeZero (q ^ digitLength) := ⟨pow_ne_zero _ (by omega)⟩
  have h := norm_grid_progression_sum_le
    (F.centeredGridTable hq incoming outgoing digitLength) saving constant hsaving hconstant.le
    (by simpa only [Nat.cast_pow] using hfourier digitLength incoming outgoing history)
    start step length hstep hinside
  have hsum : (∑ n ∈ Finset.range length,
      F.centeredGridTable hq incoming outgoing digitLength
        ((start + step * n : ℕ) : ZMod (q ^ digitLength))) =
      ∑ n ∈ Finset.range length,
        F.centeredWindowEntry hq incoming outgoing
          (fixedLSDWord (q := q) (by omega) digitLength (start + step * n)) := by
    apply Finset.sum_congr rfl
    intro n hn
    simp only [centeredGridTable, windowEntryTable, Bool.true_eq, ite_true,
      conjugatePow, ZMod.val_natCast_of_lt (hinside n (Finset.mem_range.mp hn))]
  simpa only [hsum, Nat.cast_pow] using h

end ResetFrame
end
end GelfondSarnak.Automata
