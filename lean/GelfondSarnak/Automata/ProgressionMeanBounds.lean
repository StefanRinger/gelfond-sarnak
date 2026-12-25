import GelfondSarnak.Automata.ProgressionMeans

/-! # Original norm bounds for actual progression means -/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical Filter
open scoped BigOperators Topology

/-- Paper: thm:automatic-prime. Every actual finite progression mean
inherits the original unit bound, including empty early progressions. -/
theorem norm_progressionMean_le_one (sequence : ℕ → ℂ)
    (hbound : ∀ n, ‖sequence n‖ ≤ 1) (modulus : ℕ) (residue : ZMod modulus) (N : ℕ) :
    ‖progressionMean sequence modulus residue N‖ ≤ 1 := by
  let indices := (Finset.range N).filter (fun n : ℕ => (n : ZMod modulus) = residue)
  have hsum : ‖∑ n ∈ indices, sequence n‖ ≤ (indices.card : ℝ) := by
    calc
      _ ≤ ∑ n ∈ indices, ‖sequence n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ indices, (1 : ℝ) := Finset.sum_le_sum (fun n _ => hbound n)
      _ = _ := by simp
  change ‖(∑ n ∈ indices, sequence n) / (indices.card : ℂ)‖ ≤ 1
  rw [norm_div, Complex.norm_natCast]
  by_cases hzero : indices.card = 0
  · simp [hzero]
  · exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hzero)).mpr hsum

/-- Paper: thm:automatic-prime. A genuine progression limit has the
original unit bound; no boundedness condition on the limit is added. -/
theorem norm_progressionLimit_le_one (sequence : ℕ → ℂ)
    (hbound : ∀ n, ‖sequence n‖ ≤ 1) (modulus : ℕ) (residue : ZMod modulus) (mean : ℂ)
    (hmean : Tendsto (progressionMean sequence modulus residue) atTop (nhds mean)) :
    ‖mean‖ ≤ 1 :=
  le_of_tendsto hmean.norm (Filter.Eventually.of_forall
    (fun N => norm_progressionMean_le_one sequence hbound modulus residue N))

end
end GelfondSarnak.Automata

