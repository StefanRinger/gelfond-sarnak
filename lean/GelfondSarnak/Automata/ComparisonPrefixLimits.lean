import GelfondSarnak.Automata.AutomaticComparisonSequence
import GelfondSarnak.Automata.PrefixLimits
import GelfondSarnak.Foundation.Characters

/-!
# Positive arithmetic prefixes of the actual comparison sequence

The original interval and progression cut is instantiated with the full positive prefix, the
original polynomial twist with zero, and the given arithmetic weight.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical Filter Targets
open scoped BigOperators Topology

/-- The original progression cut selecting the whole positive prefix. -/
def positivePrefixCut (N : ℕ) : ProgressionCut :=
  ⟨1, N, 0, 1, by omega⟩

/-- Paper: thm:automatic-orbit, thm:automatic-prime. The actual positive-prefix
cut has exactly the original positive indices, including both endpoints. -/
theorem positivePrefixCut_indices (N : ℕ) :
    (positivePrefixCut N).indices N = Finset.Icc 1 N := by
  ext n
  change n ∈ ((Finset.Icc (1 : ℕ) N).filter fun n : ℕ =>
      (1 : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ (N : ℝ) ∧ Int.ModEq (1 : ℤ) (n : ℤ) 0) ↔
    n ∈ Finset.Icc 1 N
  rw [Finset.mem_filter]
  simp only [Finset.mem_Icc]
  constructor
  · exact And.left
  · intro hn
    refine ⟨hn, ?_, ?_, ?_⟩
    · exact_mod_cast hn.1
    · exact_mod_cast hn.2
    · simp [Int.ModEq]

/-- Paper: thm:automatic-orbit, thm:automatic-prime. The actual comparison
conclusion implies cancellation of every original non-prime-indicator
weighted positive prefix. In particular it applies to Möbius, Liouville
and von Mangoldt. -/
theorem comparison_weighted_positivePrefix_tendsto (sequence : ℕ → ℂ)
    (twistDegree : ℕ) (comparison : AutomaticComparisonConclusion sequence twistDegree)
    (weight : ArithmeticWeight) (hweight : weight ≠ .prime) :
    Tendsto (positivePrefixMean (fun n => (weight.value n : ℂ) * (2 * sequence n)))
      atTop (nhds 0) := by
  obtain ⟨saving, constant, threshold, hsaving, hconstant, hthreshold, hbound⟩ := comparison
  apply positivePrefixMean_tendsto_zero_of_power_bound _ saving constant hsaving
  filter_upwards [eventually_ge_atTop threshold] with N hN
  have h := hbound N hN 0 (by simp) (positivePrefixCut N) weight
  rw [positivePrefixCut_indices] at h
  simpa only [Polynomial.eval_zero, e_zero, mul_one, if_neg hweight, div_one,
    Real.rpow_eq_pow] using h

/-- Paper: thm:automatic-orbit, thm:automatic-prime. A fixed finite change of
the actual weighted sequence preserves its original positive-prefix
limit. No boundedness of the arithmetic weight is required. -/
theorem positivePrefixMean_tendsto_of_equal_tail (first second : ℕ → ℂ)
    (cutoff : ℕ) (hequal : ∀ n, cutoff ≤ n → first n = second n)
    (mean : ℂ) (hmean : Tendsto (positivePrefixMean second) atTop (nhds mean)) :
    Tendsto (positivePrefixMean first) atTop (nhds mean) := by
  let difference : ℂ := (∑ n ∈ Finset.range cutoff, (first n - second n)) -
    (first 0 - second 0)
  have hsum (N : ℕ) (hN : cutoff ≤ N) :
      (∑ n ∈ Finset.Icc 1 N, (first n - second n)) = difference := by
    rw [sum_positive_prefix_eq, hequal N hN, sub_self, add_zero]
    congr 1
    have hlength : N = cutoff + (N - cutoff) := (Nat.add_sub_of_le hN).symm
    rw [hlength, Finset.sum_range_add]
    have hzero : (∑ n ∈ Finset.range (N - cutoff),
        (first (cutoff + n) - second (cutoff + n))) = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      rw [hequal _ (Nat.le_add_right _ _), sub_self]
    rw [hzero, add_zero]
  have hsmall : Tendsto (fun N : ℕ => difference / (N : ℂ)) atTop (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_div, Complex.norm_natCast] using
      tendsto_const_div_atTop_nhds_zero_nat ‖difference‖
  have hdiff : Tendsto (fun N => positivePrefixMean first N - positivePrefixMean second N)
      atTop (nhds 0) := by
    apply Filter.Tendsto.congr' _ hsmall
    filter_upwards [eventually_ge_atTop cutoff] with N hN
    rw [positivePrefixMean, positivePrefixMean, ← sub_div, ← Finset.sum_sub_distrib, hsum N hN]
  simpa only [sub_add_cancel, zero_add] using hdiff.add hmean

end
end GelfondSarnak.Automata
