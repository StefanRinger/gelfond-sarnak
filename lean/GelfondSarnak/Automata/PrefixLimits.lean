import GelfondSarnak.Automata.BlockMeans
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Original positive prefixes and finite initial changes

The paper uses sums on `1 ≤ n ≤ N`, whereas finite reset densities use
`0 ≤ n < N`. The exact boundary identities below retain both endpoints.
A fixed early change is treated by its literal finite sum.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical Filter
open scoped BigOperators Topology

/-- The original normalized positive-index prefix. -/
def positivePrefixMean (sequence : ℕ → ℂ) (N : ℕ) : ℂ :=
  (∑ n ∈ Finset.Icc 1 N, sequence n) / (N : ℂ)

/-- Paper: thm:automatic-orbit, thm:automatic-prime. The two prefix
conventions differ by exactly their original two boundary values. -/
theorem sum_positive_prefix_eq (sequence : ℕ → ℂ) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, sequence n) =
      (∑ n ∈ Finset.range N, sequence n) + sequence N - sequence 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]
    ring

/-- Paper: thm:automatic-orbit, thm:automatic-prime. The original
positive prefix and the reset-counting prefix differ only by a bounded
endpoint error, with no positivity assumption on the early cutoff. -/
theorem norm_positivePrefixMean_sub_prefixMean_le (sequence : ℕ → ℂ)
    (bound : ℝ) (hbound : ∀ n, ‖sequence n‖ ≤ bound) (N : ℕ) :
    ‖positivePrefixMean sequence N - prefixMean sequence N‖ ≤ 2 * bound / N := by
  have hid : positivePrefixMean sequence N - prefixMean sequence N =
      (sequence N - sequence 0) / (N : ℂ) := by
    rw [positivePrefixMean, prefixMean, sum_positive_prefix_eq]
    ring
  rw [hid, norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  exact (norm_sub_le _ _).trans (by linarith [hbound N, hbound 0])

/-- Paper: thm:automatic-orbit. A proved mean for the
actual bounded zero-based prefix gives the same mean in the original
positive-index convention. -/
theorem positivePrefixMean_tendsto_of_prefixMean (sequence : ℕ → ℂ)
    (bound : ℝ) (hbound : ∀ n, ‖sequence n‖ ≤ bound) (mean : ℂ)
    (hmean : Tendsto (prefixMean sequence) atTop (nhds mean)) :
    Tendsto (positivePrefixMean sequence) atTop (nhds mean) := by
  have htail : Tendsto (fun N : ℕ => 2 * bound / (N : ℝ)) atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (2 * bound)
  have hnorm : Tendsto (fun N => ‖positivePrefixMean sequence N - prefixMean sequence N‖)
      atTop (nhds 0) :=
    squeeze_zero (fun _ => norm_nonneg _)
      (norm_positivePrefixMean_sub_prefixMean_le sequence bound hbound) htail
  have hdiff : Tendsto (fun N => positivePrefixMean sequence N - prefixMean sequence N)
      atTop (nhds 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have h := hdiff.add hmean
  simpa only [sub_add_cancel, zero_add] using h

/-- Paper: thm:automatic-orbit, thm:automatic-prime. A fixed finite
change of an arbitrary sequence does not change its prefix limit. The
proof uses its actual finite initial sum and does not assume a bound on
the sequence or its arithmetic weight. -/
theorem prefixMean_tendsto_of_equal_tail (first second : ℕ → ℂ)
    (cutoff : ℕ) (hequal : ∀ n, cutoff ≤ n → first n = second n)
    (mean : ℂ) (hmean : Tendsto (prefixMean second) atTop (nhds mean)) :
    Tendsto (prefixMean first) atTop (nhds mean) := by
  let difference : ℂ := ∑ n ∈ Finset.range cutoff, (first n - second n)
  have hsum (N : ℕ) (hN : cutoff ≤ N) :
      (∑ n ∈ Finset.range N, (first n - second n)) = difference := by
    have hlength : N = cutoff + (N - cutoff) := (Nat.add_sub_of_le hN).symm
    rw [hlength, Finset.sum_range_add]
    have hzero : (∑ n ∈ Finset.range (N - cutoff), (first (cutoff + n) - second (cutoff + n))) = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      rw [hequal _ (Nat.le_add_right _ _), sub_self]
    rw [hzero, add_zero]
  have hsmall : Tendsto (fun N : ℕ => difference / (N : ℂ)) atTop (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_div, Complex.norm_natCast] using
      tendsto_const_div_atTop_nhds_zero_nat ‖difference‖
  have hdiff : Tendsto (fun N => prefixMean first N - prefixMean second N)
      atTop (nhds 0) := by
    apply Filter.Tendsto.congr' _ hsmall
    filter_upwards [eventually_ge_atTop cutoff] with N hN
    rw [prefixMean, prefixMean, ← sub_div, ← Finset.sum_sub_distrib, hsum N hN]
  have h := hdiff.add hmean
  simpa only [sub_add_cancel, zero_add] using h

/-- Paper: b:aut-comparison, thm:automatic-orbit, thm:automatic-prime. An actual
positive-prefix power saving gives a vanishing normalized prefix, with
no qualitative cancellation input added. -/
theorem positivePrefixMean_tendsto_zero_of_power_bound (sequence : ℕ → ℂ)
    (saving constant : ℝ) (hsaving : 0 < saving)
    (hbound : ∀ᶠ N : ℕ in atTop,
      ‖∑ n ∈ Finset.Icc 1 N, sequence n‖ ≤ constant * (N : ℝ) ^ (1 - saving)) :
    Tendsto (positivePrefixMean sequence) atTop (nhds 0) := by
  have hdecay : Tendsto (fun N : ℕ => constant * (N : ℝ) ^ (-saving)) atTop (nhds 0) := by
    simpa only [Function.comp_apply, mul_zero] using tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop hsaving).comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) _ hdecay
  filter_upwards [hbound, eventually_ge_atTop (1 : ℕ)] with N hN hNpos
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [positivePrefixMean, norm_div, Complex.norm_natCast]
  calc
    _ ≤ (constant * (N : ℝ) ^ (1 - saving)) / N :=
      div_le_div_of_nonneg_right hN hNR.le
    _ = constant * ((N : ℝ) ^ (1 - saving) * (N : ℝ) ^ (-1 : ℝ)) := by
      rw [Real.rpow_neg_one]
      ring
    _ = _ := by
      rw [← Real.rpow_add hNR]
      congr 1
      congr 1
      ring

end
end GelfondSarnak.Automata
