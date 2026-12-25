import GelfondSarnak.Automata.ProgressionMeanSegments
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Forcing the actual mean from positive progression segments

This elementary analytic step compares the actual progression mean to
an actual constant approximation on arbitrarily large positive segments.
The following cylinder realization module supplies those segments from
the original finite automaton and its proved progression estimate.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical Filter
open scoped BigOperators Topology

/-- Paper: thm:automatic-prime, b:aut-test-data. A genuine progression
mean agrees with a constant which approximates the original sequence
with a power saving on arbitrarily large segments of fixed positive
relative length. The segment hypothesis is discharged by literal high
cylinders in the automatic specialization. -/
theorem progression_mean_eq_of_positive_segments (sequence : ℕ → ℂ)
    (modulus : ℕ) [NeZero modulus] (residue : ZMod modulus) (mean candidate : ℂ)
    (hmean : Tendsto (progressionMean sequence modulus residue) atTop (nhds mean))
    (density saving constant : ℝ) (hdensity : 0 < density) (hsaving : 0 < saving)
    (hsegments : ∀ threshold : ℕ, ∃ scale start length : ℕ,
      threshold ≤ scale ∧ (start : ZMod modulus) = residue ∧
        start + modulus * length ≤ scale ∧
        density * (scale : ℝ) ≤ length ∧
        ‖∑ i ∈ Finset.range length, (sequence (start + modulus * i) - candidate)‖ ≤
          constant * (scale : ℝ) ^ (1 - saving)) :
    candidate = mean := by
  by_contra hne
  have hnorm : 0 < ‖candidate - mean‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let error : ℝ := density * ‖candidate - mean‖ / 4
  have herror : 0 < error := by dsimp [error]; positivity
  obtain ⟨firstThreshold, hfirst⟩ :=
    progressionMean_uniform_segments sequence modulus residue mean hmean herror
  have hdecay : Tendsto (fun N : ℕ => constant * (N : ℝ) ^ (-saving))
      atTop (nhds 0) := by
    simpa only [Function.comp_apply, mul_zero] using tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop hsaving).comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop))
  obtain ⟨secondThreshold, hsecond⟩ :=
    eventually_atTop.mp (hdecay.eventually (gt_mem_nhds herror))
  obtain ⟨scale, start, length, hscale, hresidue, hend, hlength, hconstant⟩ :=
    hsegments (max 1 (max firstThreshold secondThreshold))
  have hscalePositive : (0 : ℝ) < scale := by
    exact_mod_cast (show 0 < scale by omega)
  have hfirstBound := hfirst scale (by omega) start length hresidue hend
  have hpower := hsecond scale (by omega)
  have hconstantBound :
      ‖∑ i ∈ Finset.range length, (sequence (start + modulus * i) - candidate)‖ ≤
        error * scale := by
    have hfactor : (scale : ℝ) ^ (1 - saving) = (scale : ℝ) * (scale : ℝ) ^ (-saving) := by
      rw [show 1 - saving = 1 + (-saving) by ring, Real.rpow_add hscalePositive, Real.rpow_one]
    rw [hfactor] at hconstant
    nlinarith
  have hidentity :
      (∑ i ∈ Finset.range length, (sequence (start + modulus * i) - mean)) -
        (∑ i ∈ Finset.range length, (sequence (start + modulus * i) - candidate)) =
          (length : ℂ) * (candidate - mean) := by
    rw [← Finset.sum_sub_distrib]
    have hterm (i : ℕ) : sequence (start + modulus * i) - mean -
        (sequence (start + modulus * i) - candidate) = candidate - mean := by ring
    simp only [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hcomparison : (length : ℝ) * ‖candidate - mean‖ ≤ 2 * error * scale := by
    have h := norm_sub_le
      (∑ i ∈ Finset.range length, (sequence (start + modulus * i) - mean))
      (∑ i ∈ Finset.range length, (sequence (start + modulus * i) - candidate))
    rw [hidentity, norm_mul, Complex.norm_natCast] at h
    linarith
  have hdensityBound := mul_le_mul_of_nonneg_right hlength hnorm.le
  dsimp [error] at hcomparison
  nlinarith [mul_pos (mul_pos hdensity hnorm) hscalePositive]

end
end GelfondSarnak.Automata

