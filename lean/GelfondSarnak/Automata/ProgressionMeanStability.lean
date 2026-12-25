import GelfondSarnak.Automata.ProgressionMeans
import GelfondSarnak.Automata.UniformPrefix

/-!
# Progression means on the actual moving cylinder intervals

A progression mean controls the actual centered sum between any two moving endpoints below the
ambient scale. The count is the original progression count throughout. No positive-density cylinder
or test-law equality is assumed by this elementary limit conversion.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical Filter
open scoped BigOperators Topology

/-- The actual centered zero-based prefix on one fixed progression. -/
def progressionCenteredPrefix (sequence : ℕ → ℂ) (modulus : ℕ)
    (residue : ZMod modulus) (mean : ℂ) (endpoint : ℕ) : ℂ :=
  ∑ n ∈ (Finset.range endpoint).filter (fun n : ℕ => (n : ZMod modulus) = residue),
    (sequence n - mean)

/-- Paper: thm:automatic-prime, b:automatic-normality. The original centered
prefix is its actual progression count times its mean discrepancy,
including cutoffs with no points of the chosen progression. -/
theorem progressionCenteredPrefix_eq (sequence : ℕ → ℂ) (modulus : ℕ)
    (residue : ZMod modulus) (mean : ℂ) (endpoint : ℕ) :
    progressionCenteredPrefix sequence modulus residue mean endpoint =
      (progressionMean sequence modulus residue endpoint - mean) *
        (progressionCount modulus residue endpoint : ℂ) := by
  let indices := (Finset.range endpoint).filter (fun n : ℕ => (n : ZMod modulus) = residue)
  change (∑ n ∈ indices, (sequence n - mean)) =
    ((∑ n ∈ indices, sequence n) / (indices.card : ℂ) - mean) * (indices.card : ℂ)
  by_cases hzero : indices.card = 0
  · have hempty : indices = ∅ := Finset.card_eq_zero.mp hzero
    simp [hempty]
  · have hnonzero : (indices.card : ℂ) ≠ 0 := by exact_mod_cast hzero
    rw [Finset.sum_sub_distrib, sub_mul, div_mul_cancel₀ _ hnonzero]
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring

/-- Paper: thm:automatic-prime, b:automatic-normality. A genuine progression
mean gives the normalized centered-prefix limit with the actual count
density, without a regularity assumption on later endpoints. -/
theorem progressionCenteredPrefix_normalized_tendsto (sequence : ℕ → ℂ)
    (modulus : ℕ) [NeZero modulus] (residue : ZMod modulus) (mean : ℂ)
    (hmean : Tendsto (progressionMean sequence modulus residue) atTop (nhds mean)) :
    Tendsto (fun N : ℕ => progressionCenteredPrefix sequence modulus residue mean N / (N : ℂ))
      atTop (nhds 0) := by
  have h := (hmean.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => mean) atTop (nhds mean))).mul
    (tendsto_progression_density modulus residue)
  simpa only [progressionCenteredPrefix_eq, mul_div_assoc, sub_self, zero_mul] using h

/-- Paper: thm:automatic-prime, b:automatic-normality. The original centered
prefix has the norm-decay form needed for uniform moving endpoints. -/
theorem progressionCenteredPrefix_norm_tendsto (sequence : ℕ → ℂ)
    (modulus : ℕ) [NeZero modulus] (residue : ZMod modulus) (mean : ℂ)
    (hmean : Tendsto (progressionMean sequence modulus residue) atTop (nhds mean)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ‖progressionCenteredPrefix sequence modulus residue mean N‖)
      atTop (nhds 0) := by
  have h := (progressionCenteredPrefix_normalized_tendsto sequence modulus residue mean hmean).norm
  simpa only [norm_div, norm_mul, norm_inv, Complex.norm_natCast, norm_zero,
    div_eq_mul_inv, mul_comm] using h

/-- Paper: thm:automatic-prime, b:automatic-normality. A genuine original
progression mean controls centered sums between arbitrary moving prefix
endpoints uniformly below the ambient scale. -/
theorem progressionMean_uniform_centered_endpoints (sequence : ℕ → ℂ)
    (modulus : ℕ) [NeZero modulus] (residue : ZMod modulus) (mean : ℂ)
    (hmean : Tendsto (progressionMean sequence modulus residue) atTop (nhds mean))
    {error : ℝ} (herror : 0 < error) :
    ∃ threshold : ℕ, ∀ scale : ℕ, threshold ≤ scale →
      ∀ lower upper : ℕ, lower ≤ scale → upper ≤ scale →
        ‖progressionCenteredPrefix sequence modulus residue mean upper -
          progressionCenteredPrefix sequence modulus residue mean lower‖ ≤ error * (scale : ℝ) := by
  obtain ⟨threshold, hthreshold⟩ := finite_interval_norm_decay_uniform
    (fun _ : Unit => progressionCenteredPrefix sequence modulus residue mean)
    (fun _ => progressionCenteredPrefix_norm_tendsto sequence modulus residue mean hmean) herror
  exact ⟨threshold, fun scale hscale lower upper hlower hupper =>
    hthreshold scale hscale () lower upper hlower hupper⟩

end
end GelfondSarnak.Automata
