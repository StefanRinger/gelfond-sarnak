import GelfondSarnak.LocalLimit.ResonanceProjection
import GelfondSarnak.Probability.FiniteMeasure
import GelfondSarnak.Targets.MainFromGlobal

/-! # Positive class measures on the original summation interval

The only normalization is the original count N or primeCount N. The
progression, the nonnegativity guard and every original prime remain
inside the finite weights. Individual class masses are never inverted.
The construction applies to real polynomials without an integrality
restriction on their coefficients.
-/

set_option autoImplicit false
noncomputable section
open Classical MeasureTheory
open scoped BigOperators

namespace GelfondSarnak.LocalLimit
open Targets

/-- The unchanged positive sample, including the empty sample at N = 0. -/
abbrev OriginalPositiveSample (N : ℕ) := ↥(Finset.Icc 1 N)

/-- Paper: b:thm-llt-statement. The original arithmetic weight on
the progression, with the original nonnegative-argument convention. -/
def originalLocalLimitRawWeight (P : Polynomial ℝ) (primeStarts : Bool)
    (d : ℕ) (a : ℤ) (n : ℕ) : ℝ :=
  if Int.ModEq (d : ℤ) (n : ℤ) a ∧ nonnegativeArgument P.eval n
  then (mainSamplingWeight primeStarts).value n else 0

/-- Paper: b:thm-llt-statement. Normalization by the full original
N or primeCount N; no residue-class count occurs in the denominator. -/
def originalLocalLimitWeight (P : Polynomial ℝ) (N : ℕ) (primeStarts : Bool)
    (d : ℕ) (a : ℤ) (n : ℕ) : ℝ :=
  (mainBaseline N primeStarts : ℝ)⁻¹ *
    originalLocalLimitRawWeight P primeStarts d a n

/-- Paper: b:thm-llt-statement. Restriction of the original
normalized weight to one actual residue class of the input index. -/
def originalResidueClassWeight (P : Polynomial ℝ) (N : ℕ) (primeStarts : Bool)
    (d : ℕ) (a : ℤ) (M : ℕ) [NeZero M] (residue : ZMod M)
    (n : OriginalPositiveSample N) : ℝ :=
  if (n.val : ZMod M) = residue
  then originalLocalLimitWeight P N primeStarts d a n.val else 0

/-- Paper: b:thm-llt-statement. The positive functional is the
existing finite weighted measure on the unchanged original sample. -/
def originalResidueClassMeasure (P : Polynomial ℝ) (N : ℕ) (primeStarts : Bool)
    (d : ℕ) (a : ℤ) (M : ℕ) [NeZero M] (residue : ZMod M) :
    Measure (OriginalPositiveSample N) :=
  Probability.finiteWeightMeasure
    (originalResidueClassWeight P N primeStarts d a M residue)

/-- Paper: b:thm-llt-statement, the actual R_{h,k}(N). The residue
is the original integer floor, with the same progression and guard as
the digit count. For an integer-valued real polynomial this is its
actual integer value; no coefficient-integrality premise is used. -/
def originalResonanceCount (P : Polynomial ℝ) (N : ℕ) (primeStarts : Bool)
    (d : ℕ) (a : ℤ) (G : ℕ) [NeZero G] (k : ℤ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N,
    originalLocalLimitRawWeight P primeStarts d a n *
      (if (Int.floor (P.eval (n : ℝ)) : ZMod G) = (k : ZMod G) then 1 else 0)

private theorem samplingWeight_nonneg (primeStarts : Bool) (n : ℕ) :
    0 ≤ (mainSamplingWeight primeStarts).value n := by
  cases primeStarts <;>
    simp only [mainSamplingWeight, Bool.false_eq_true, ite_false, ite_true,
      ArithmeticWeight.value]
  all_goals split_ifs <;> norm_num

private theorem samplingWeight_real_sum (N : ℕ) (primeStarts : Bool) :
    (∑ n ∈ Finset.Icc 1 N, (mainSamplingWeight primeStarts).value n) =
      (mainBaseline N primeStarts : ℝ) := by
  have hsum := congrArg Complex.re (mainSamplingWeight_sum N primeStarts)
  simpa using hsum

private theorem rawWeight_bounds (P : Polynomial ℝ) (primeStarts : Bool)
    (d : ℕ) (a : ℤ) (n : ℕ) :
    0 ≤ originalLocalLimitRawWeight P primeStarts d a n ∧
      originalLocalLimitRawWeight P primeStarts d a n ≤
        (mainSamplingWeight primeStarts).value n := by
  unfold originalLocalLimitRawWeight
  split_ifs
  · exact ⟨samplingWeight_nonneg primeStarts n, le_rfl⟩
  · exact ⟨le_rfl, samplingWeight_nonneg primeStarts n⟩

/-- Paper: b:thm-llt-statement. Every original normalized weight
is nonnegative, including when the global denominator vanishes. -/
theorem originalLocalLimitWeight_nonneg (P : Polynomial ℝ) (N : ℕ)
    (primeStarts : Bool) (d : ℕ) (a : ℤ) (n : ℕ) :
    0 ≤ originalLocalLimitWeight P N primeStarts d a n := by
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (rawWeight_bounds P primeStarts d a n).1

/-- Paper: b:thm-llt-statement. The full original positive mass
is at most one; zero denominators and empty samples require no exception. -/
theorem originalLocalLimitWeight_sum_le_one (P : Polynomial ℝ) (N : ℕ)
    (primeStarts : Bool) (d : ℕ) (a : ℤ) :
    (∑ n ∈ Finset.Icc 1 N, originalLocalLimitWeight P N primeStarts d a n) ≤ 1 := by
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N,
        (mainBaseline N primeStarts : ℝ)⁻¹ *
          (mainSamplingWeight primeStarts).value n := by
      apply Finset.sum_le_sum
      intro n hn
      exact mul_le_mul_of_nonneg_left (rawWeight_bounds P primeStarts d a n).2
        (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = (mainBaseline N primeStarts : ℝ)⁻¹ *
        (mainBaseline N primeStarts : ℝ) := by
      rw [← Finset.mul_sum, samplingWeight_real_sum]
    _ ≤ 1 := by
      by_cases hzero : (mainBaseline N primeStarts : ℝ) = 0
      · simp [hzero]
      · rw [inv_mul_cancel₀ hzero]

/-- Paper: b:thm-llt-statement. Each actual class weight remains
nonnegative, without a positive-mass condition on that class. -/
theorem originalResidueClassWeight_nonneg (P : Polynomial ℝ) (N : ℕ)
    (primeStarts : Bool) (d : ℕ) (a : ℤ) (M : ℕ) [NeZero M]
    (residue : ZMod M) (n : OriginalPositiveSample N) :
    0 ≤ originalResidueClassWeight P N primeStarts d a M residue n := by
  unfold originalResidueClassWeight
  split_ifs
  · exact originalLocalLimitWeight_nonneg P N primeStarts d a n.val
  · exact le_rfl

/-- Paper: b:thm-llt-statement. The actual residue classes
partition each original weight exactly, including all zero weights. -/
theorem originalResidueClassWeight_sum (P : Polynomial ℝ) (N : ℕ)
    (primeStarts : Bool) (d : ℕ) (a : ℤ) (M : ℕ) [NeZero M]
    (n : OriginalPositiveSample N) :
    (∑ residue : ZMod M, originalResidueClassWeight P N primeStarts d a M residue n) =
      originalLocalLimitWeight P N primeStarts d a n.val := by
  simp [originalResidueClassWeight]

/-- Paper: b:thm-llt-statement. The positive class measure has its
true mass between zero and one, also for N = 0 and empty prime classes. -/
theorem originalResidueClassMeasure_mass_bounds (P : Polynomial ℝ) (N : ℕ)
    (primeStarts : Bool) (d : ℕ) (a : ℤ) (M : ℕ) [NeZero M]
    (residue : ZMod M) :
    0 ≤ (originalResidueClassMeasure P N primeStarts d a M residue).real Set.univ ∧
      (originalResidueClassMeasure P N primeStarts d a M residue).real Set.univ ≤ 1 := by
  have hmass := Probability.finiteWeightMeasure_mass
    (originalResidueClassWeight P N primeStarts d a M residue)
    (originalResidueClassWeight_nonneg P N primeStarts d a M residue)
  change (originalResidueClassMeasure P N primeStarts d a M residue).real Set.univ =
    ∑ n : OriginalPositiveSample N,
      originalResidueClassWeight P N primeStarts d a M residue n at hmass
  constructor
  · rw [hmass]
    exact Finset.sum_nonneg fun n _ =>
      originalResidueClassWeight_nonneg P N primeStarts d a M residue n
  · rw [hmass]
    calc
      _ ≤ ∑ n : OriginalPositiveSample N,
          originalLocalLimitWeight P N primeStarts d a n.val := by
        apply Finset.sum_le_sum
        intro n hn
        unfold originalResidueClassWeight
        split_ifs
        · exact le_rfl
        · exact originalLocalLimitWeight_nonneg P N primeStarts d a n.val
      _ = ∑ n ∈ Finset.Icc 1 N,
          originalLocalLimitWeight P N primeStarts d a n := Finset.sum_coe_sort _ _
      _ ≤ 1 := originalLocalLimitWeight_sum_le_one P N primeStarts d a

/-- Paper: b:thm-llt-statement. A vanishing original denominator
gives exactly zero mass, without defining a conditional probability. -/
theorem originalResidueClassMeasure_mass_of_baseline_zero (P : Polynomial ℝ)
    (N : ℕ) (primeStarts : Bool) (d : ℕ) (a : ℤ) (M : ℕ) [NeZero M]
    (residue : ZMod M) (hzero : mainBaseline N primeStarts = 0) :
    (originalResidueClassMeasure P N primeStarts d a M residue).real Set.univ = 0 := by
  rw [originalResidueClassMeasure, Probability.finiteWeightMeasure_mass _
    (originalResidueClassWeight_nonneg P N primeStarts d a M residue)]
  simp [originalResidueClassWeight, originalLocalLimitWeight, hzero]

/-- Paper: b:thm-llt-statement. Integrals against an actual class
measure retain the literal finite original weights. -/
theorem originalResidueClassMeasure_complex (P : Polynomial ℝ) (N : ℕ)
    (primeStarts : Bool) (d : ℕ) (a : ℤ) (M : ℕ) [NeZero M]
    (residue : ZMod M) (f : ℕ → ℂ) :
    (∫ n, f n.val ∂originalResidueClassMeasure P N primeStarts d a M residue) =
      ∑ n : OriginalPositiveSample N,
        (originalResidueClassWeight P N primeStarts d a M residue n : ℂ) * f n.val :=
  Probability.finiteWeightMeasure_complex _
    (originalResidueClassWeight_nonneg P N primeStarts d a M residue) _

/-- Paper: b:thm-llt-statement. Reassembling all actual classes
recovers the original normalized sum, not a sum of class probabilities. -/
theorem original_residue_classes_integral (P : Polynomial ℝ) (N : ℕ)
    (primeStarts : Bool) (d : ℕ) (a : ℤ) (M : ℕ) [NeZero M] (f : ℕ → ℂ) :
    (∑ residue : ZMod M,
      ∫ n, f n.val ∂originalResidueClassMeasure P N primeStarts d a M residue) =
      ∑ n ∈ Finset.Icc 1 N,
        (originalLocalLimitWeight P N primeStarts d a n : ℂ) * f n := by
  simp_rw [originalResidueClassMeasure_complex]
  rw [Finset.sum_comm]
  calc
    _ = ∑ n : OriginalPositiveSample N,
        (originalLocalLimitWeight P N primeStarts d a n.val : ℂ) * f n.val := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, originalResidueClassWeight_sum]
    _ = _ := Finset.sum_coe_sort (Finset.Icc 1 N)
        (fun n => (originalLocalLimitWeight P N primeStarts d a n : ℂ) * f n)

/-- Paper: b:thm-llt-statement. The actual class measures and the
complete finite resonance sum recover exactly G times the original
R_{h,k}(N), normalized only by N or primeCount N. No class positivity,
polynomial period or coefficient-integrality hypothesis is needed for
this finite identity. -/
theorem original_residue_classes_resonance_sum (P : Polynomial ℝ) (N : ℕ)
    (primeStarts : Bool) (d : ℕ) (a : ℤ) (M : ℕ) [NeZero M]
    (G : ℕ) [NeZero G] (k : ℤ) :
    (∑ residue : ZMod M, ∑ b : ZMod G,
      ∫ n, ZMod.stdAddChar
        (b * ((Int.floor (P.eval (n.val : ℝ)) : ZMod G) - (k : ZMod G)))
        ∂originalResidueClassMeasure P N primeStarts d a M residue) =
      (G : ℂ) * (mainBaseline N primeStarts : ℂ)⁻¹ *
        (originalResonanceCount P N primeStarts d a G k : ℂ) := by
  rw [Finset.sum_comm]
  have hinner (b : ZMod G) :=
    original_residue_classes_integral P N primeStarts d a M
      (fun n => ZMod.stdAddChar (b * ((Int.floor (P.eval (n : ℝ)) : ZMod G) - (k : ZMod G))))
  simp_rw [hinner]
  rw [finite_resonance_projection]
  have hcount : (∑ n ∈ Finset.Icc 1 N,
      (originalLocalLimitWeight P N primeStarts d a n : ℂ) *
        (if (Int.floor (P.eval (n : ℝ)) : ZMod G) = (k : ZMod G)
          then (1 : ℂ) else 0)) =
        (mainBaseline N primeStarts : ℂ)⁻¹ *
          (originalResonanceCount P N primeStarts d a G k : ℂ) := by
    simp only [originalLocalLimitWeight, originalResonanceCount,
      Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_natCast, apply_ite, Complex.ofReal_one, Complex.ofReal_zero,
      Finset.mul_sum, mul_assoc]
  rw [hcount, mul_assoc]

end GelfondSarnak.LocalLimit
