import GelfondSarnak.Automata.ProgressionMeanStability

/-!
# Original progression segments and their actual moving means

The finite arithmetic progression is identified with the original residue-filtered interval.
Progression means consequently control every such segment inside a common ambient interval.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical Filter
open scoped BigOperators Topology

/-- Paper: thm:automatic-prime. A finite progression is exactly its
original residue-filtered half-open interval, with no endpoint losses. -/
theorem sum_progression_eq_filtered_interval (sequence : ℕ → ℂ)
    (start step length : ℕ) (hstep : 0 < step) :
    (∑ i ∈ Finset.range length, sequence (start + step * i)) =
      ∑ n ∈ (Finset.Ico start (start + step * length)).filter
        (fun n : ℕ => (n : ZMod step) = (start : ZMod step)), sequence n := by
  apply Finset.sum_bij (fun i _ => start + step * i)
  · intro i hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, ?_⟩, ?_⟩
    · exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hi) hstep) start
    · simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
  · intro i hi j hj heq
    exact Nat.mul_left_cancel hstep (Nat.add_left_cancel heq)
  · intro n hn
    obtain ⟨hinterval, hresidue⟩ := Finset.mem_filter.mp hn
    obtain ⟨hlower, hupper⟩ := Finset.mem_Ico.mp hinterval
    have hmod : Nat.ModEq step start n :=
      (ZMod.natCast_eq_natCast_iff start n step).mp hresidue.symm
    obtain ⟨i, hi⟩ := (Nat.modEq_iff_dvd' hlower).mp hmod
    have hvalue : start + step * i = n := by omega
    refine ⟨i, Finset.mem_range.mpr ?_, hvalue⟩
    have hmul : step * i < step * length := by omega
    exact (Nat.mul_lt_mul_left hstep).mp hmul
  · intro i hi
    rfl

/-- Paper: thm:automatic-prime. The actual centered progression segment
is the difference of the two original centered prefix sums. -/
theorem sum_progression_centered_eq (sequence : ℕ → ℂ) (modulus : ℕ)
    (hmodulus : 0 < modulus) (residue : ZMod modulus) (mean : ℂ)
    (start length : ℕ) (hresidue : (start : ZMod modulus) = residue) :
    (∑ i ∈ Finset.range length, (sequence (start + modulus * i) - mean)) =
      progressionCenteredPrefix sequence modulus residue mean (start + modulus * length) -
        progressionCenteredPrefix sequence modulus residue mean start := by
  rw [sum_progression_eq_filtered_interval (fun n => sequence n - mean)
    start modulus length hmodulus]
  simp only [hresidue, progressionCenteredPrefix, Finset.sum_filter]
  exact Finset.sum_Ico_eq_sub _ (Nat.le_add_right _ _)

/-- Paper: thm:automatic-prime, b:automatic-normality. A genuine progression
mean controls all actual segments of that fixed progression, uniformly
in their moving initial points and lengths below the ambient scale. -/
theorem progressionMean_uniform_segments (sequence : ℕ → ℂ)
    (modulus : ℕ) [NeZero modulus] (residue : ZMod modulus) (mean : ℂ)
    (hmean : Tendsto (progressionMean sequence modulus residue) atTop (nhds mean))
    {error : ℝ} (herror : 0 < error) :
    ∃ threshold : ℕ, ∀ scale : ℕ, threshold ≤ scale →
      ∀ start length : ℕ, (start : ZMod modulus) = residue →
        start + modulus * length ≤ scale →
        ‖∑ i ∈ Finset.range length, (sequence (start + modulus * i) - mean)‖ ≤
          error * (scale : ℝ) := by
  obtain ⟨threshold, hthreshold⟩ :=
    progressionMean_uniform_centered_endpoints sequence modulus residue mean hmean herror
  refine ⟨threshold, ?_⟩
  intro scale hscale start length hresidue hend
  rw [sum_progression_centered_eq sequence modulus (NeZero.pos modulus) residue mean
    start length hresidue]
  exact hthreshold scale hscale start (start + modulus * length)
    ((Nat.le_add_right _ _).trans hend) hend

end
end GelfondSarnak.Automata
