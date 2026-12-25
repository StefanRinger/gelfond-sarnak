import GelfondSarnak.Arithmetic.Dyadic
import GelfondSarnak.Arithmetic.WeightProgressions
import GelfondSarnak.Targets.Global

/-! # Exact original progression cuts on dyadic intervals

The real interval endpoints, positive global cutoff, and original integer
residue are retained. The residue condition is separated only to enter
the progression-uniform arithmetic estimate.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Targets Arithmetic

/-- Paper: a:weight-transfer, b:digital-estimate. The original integer
congruence is exactly the residue condition used by the arithmetic transfer. -/
theorem original_modEq_iff_zmod (d n : ℕ) (residue : ℤ) :
    Int.ModEq (d : ℤ) (n : ℤ) residue ↔ (n : ZMod d) = (residue : ZMod d) := by
  rw [Int.modEq_iff_dvd]
  constructor
  · intro h
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (residue - (n : ℤ)) d).mpr h
    have heq : (residue : ZMod d) - (n : ZMod d) = 0 := by
      simpa only [Int.cast_sub, Int.cast_natCast] using hz
    exact (sub_eq_zero.mp heq).symm
  · intro h
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (residue - (n : ℤ)) d).mp
    simpa only [Int.cast_sub, Int.cast_natCast] using sub_eq_zero.mpr h.symm

/-- The actual real-endpoint cutoff inside the original dyadic block. -/
def originalDyadicCut (cut : ProgressionCut) (N k : ℕ) :
    SummationInterval ((2 : ℝ) ^ k) where
  indices := (dyadicBlock k).filter (fun n =>
    n ≤ N ∧ cut.lower ≤ (n : ℝ) ∧ (n : ℝ) ≤ cut.upper)
  orderConnected := by
    constructor
    intro a ha b hb c hc
    simp only [Finset.mem_coe, Finset.mem_filter, dyadicBlock,
      Finset.mem_Ico] at ha hb ⊢
    exact ⟨⟨ha.1.1.trans hc.1, hc.2.trans_lt hb.1.2⟩,
      hc.2.trans hb.2.1, ha.2.2.1.trans (by exact_mod_cast hc.1),
      (by exact_mod_cast hc.2 : (c : ℝ) ≤ b).trans hb.2.2.2⟩
  lower := by
    intro n hn
    exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1
  upper := by
    intro n hn
    have h := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).2
    have hreal : (n : ℝ) < (2 : ℝ) ^ (k + 1) := by exact_mod_cast h
    simpa only [pow_succ, mul_comm] using hreal

/-- Paper: a:weight-transfer. The residue-filtered original
dyadic interval is exactly the corresponding fiber of the full cutoff. -/
theorem originalDyadicCut_residue_indices (cut : ProgressionCut) (N k : ℕ) :
    (originalDyadicCut cut N k).indices.filter
        (fun n : ℕ => (n : ZMod cut.modulus) = (cut.residue : ZMod cut.modulus)) =
      (cut.indices N).filter (fun n => Nat.log 2 n = k) := by
  ext n
  simp only [originalDyadicCut, ProgressionCut.indices, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hblock, hN, hlower, hupper⟩, hresidue⟩
    have hpositive := dyadicBlock_positive k n hblock
    exact ⟨⟨⟨by omega, hN⟩, hlower, hupper,
      (original_modEq_iff_zmod cut.modulus n cut.residue).mpr hresidue⟩,
      (mem_dyadicBlock_iff n k hpositive).mp hblock⟩
  · rintro ⟨⟨⟨hpositive, hN⟩, hlower, hupper, hresidue⟩, hlog⟩
    exact ⟨⟨(mem_dyadicBlock_iff n k (by omega)).mpr hlog,
      hN, hlower, hupper⟩,
      (original_modEq_iff_zmod cut.modulus n cut.residue).mp hresidue⟩

/-- Paper: a:weight-transfer, b:digital-estimate. The global weighted
sum is the exact sum of original dyadic progression sums, with no extra
points, changed endpoints, or assumptions on the digital arguments. -/
theorem globalWeightedSum_eq_originalDyadicCuts (data : GlobalData) (input : ℝ → ℝ)
    (positions : GlobalPosition data) (frequency : GlobalFrequency data)
    (twist : Polynomial ℝ) (cut : ProgressionCut) (weight : ArithmeticWeight) (N : ℕ) :
    globalWeightedSum data input positions frequency twist cut weight N =
      ∑ k ∈ dyadicLevels N,
        progressionWeightedIntervalSum (globalPhase data input positions frequency twist)
          (originalDyadicCut cut N k) weight cut.modulus (cut.residue : ZMod cut.modulus) := by
  unfold globalWeightedSum
  symm
  simp only [progressionWeightedIntervalSum, originalDyadicCut_residue_indices]
  apply Finset.sum_fiberwise_of_maps_to
  intro n hn
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le
    (Nat.log_mono_right (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2))

end GelfondSarnak.Transfer
