import GelfondSarnak.Transfer.PolynomialClassBases
import GelfondSarnak.Transfer.PolynomialProfileUniformity
import GelfondSarnak.Transfer.PolynomialMergedSelection

/-! # Coefficient-uniform estimates for the original bases and progressions

The original bases may be multiplicatively dependent. The class bases,
finite profile constants, and comparison loss are chosen before the
polynomial, original positions, frequencies, or interval. Actual merging
then selects one existing reference and changes neither the phase nor its
common zero extension.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Polynomial Targets Arithmetic Filter

/-- Paper: b:mb-class, b:mb-blockidentity, b:glob-coefficient-uniformity,
a:weight-transfer, b:digital-estimate. All original bases, including dependent
bases, satisfy the polynomial estimate on every original interval and
progression. The gain is in the unchanged squared global defect, and the
unit weight has no logarithmic loss. -/
theorem exists_polynomial_original_progression_estimates
    (data : GlobalData) (degree : ℕ) (hs : 2 ≤ degree)
    (leadingLower coefficientPower : ℝ) (hleadingLower : 0 < leadingLower) :
    ∃ epsilon gain C : ℝ,
      0 < epsilon ∧ epsilon ≤ 1 ∧ 0 < gain ∧ gain ≤ 1 ∧ 1 ≤ C ∧
      ∀ᶠ Xreal : ℝ in atTop,
        ∀ (P : ℝ[X]) (hP : P.natDegree = degree),
        leadingLower ≤ P.coeff degree → P.coeff degree ≤ Xreal ^ epsilon →
        (∀ i < degree, |P.coeff i| ≤ Xreal ^ coefficientPower) →
        ∀ positions : GlobalPosition data,
        (∀ a, Function.Injective (positions a)) →
        (∀ a j, (positions a j : ℝ) ≤ Xreal ^ epsilon) →
        ∀ frequency : GlobalFrequency data,
        ∀ (twist : ℝ[X]), twist.natDegree ≤ data.twistDegree →
        ∀ interval : SummationInterval Xreal,
        ∀ (d : ℕ) [NeZero d] (a : ZMod d),
        let E := Xreal ^ (-gain * (globalDefect data frequency) ^ 2)
        (‖progressionWeightedIntervalSum
            (globalPhase data P.eval positions frequency twist) interval .unit d a‖ ≤
          C * Xreal * E) ∧
        (∀ weight : ArithmeticWeight, weight ≠ .unit →
          ‖progressionWeightedIntervalSum
              (globalPhase data P.eval positions frequency twist) interval weight d a‖ ≤
            204800 * C * Xreal * E * Real.log (2 * Xreal) ^ 6) := by
  obtain ⟨classBases, classOf, root, period, exponent, blockLength,
    hclass, hclassEq, hroot, hexponent, hperiod, hperiodDef, hexponentDvd,
    hdivisor, hbase, hradix, hblock, hcommonRadix, hindependent⟩ :=
    exists_polynomial_class_bases data.bases
  obtain ⟨epsilon, carryGain, C, hepsilon, hepsilonOne, hcarryGain,
    hcarryGainUpper, hC, hprofiles⟩ :=
    exists_polynomial_profile_progression_estimates data classBases hindependent
      degree hs leadingLower coefficientPower hleadingLower
  let gain := min 1 (mergedGlobalGain root period carryGain)
  have hgain : 0 < gain := lt_min (by norm_num)
    (mergedGlobalGain_pos root period hcarryGain)
  refine ⟨epsilon, gain, C, hepsilon, hepsilonOne, hgain, min_le_left _ _, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hprofiles] with Xreal hX hall
  intro P hP hleading hleadingUpper hcoefficients positions hinjective hpositions
    frequency twist htwist interval d hd a
  letI : NeZero d := hd
  obtain ⟨label, hselected⟩ := exists_actual_merged_reference_power_control
    data classBases classOf hclass root period exponent hroot hperiod hbase hdivisor
    hradix positions hinjective frequency
  let reference : MergedProfileReference data classBases :=
    ⟨actualMergedProfile data classOf hclass positions, label⟩
  let profileData := mergedProfileGlobalData data classBases reference.1
  let mergedPositions : GlobalPosition profileData :=
    mergedGlobalPositions data classBases classOf hclass positions
  let mergedWeights : GlobalDigitWeight profileData :=
    mergedGlobalDigitWeight data classBases classOf hclass positions frequency
  have hinjectiveMerged (c) : Function.Injective (mergedPositions c) :=
    mergedClassPosition_injective data classOf positions c
  have hpositionsMerged (c) (j) : (mergedPositions c j : ℝ) ≤ Xreal ^ epsilon :=
    mergedClassPosition_bound data classOf positions hpositions c j
  have hzeroMerged (c) (j) : mergedWeights c j 0 = 0 :=
    mergedGlobalDigitWeight_zero data classBases classOf hclass positions frequency c j
  have h := hall reference P hP hleading hleadingUpper hcoefficients
    mergedPositions hinjectiveMerged hpositionsMerged twist htwist mergedWeights
    hzeroMerged interval d a
  have hphase : globalPhase data P.eval positions frequency twist =
      digitWeightGlobalPhase profileData P.eval mergedPositions mergedWeights twist := by
    funext n
    exact globalPhase_eq_mergedDigitWeightGlobalPhase data classBases classOf hclass
      positions frequency blockLength hblock hcommonRadix P.eval twist n
  rw [← hphase] at h
  have hpower : Xreal ^ (-carryGain * carryDefect (classBases.base label.1)
      (mergedWeights label.1 label.2)) ≤
      Xreal ^ (-gain * (globalDefect data frequency) ^ 2) := by
    apply (hselected carryGain hcarryGain.le Xreal hX).trans
    apply Real.rpow_le_rpow_of_exponent_le hX
    have hgainLe : gain ≤ mergedGlobalGain root period carryGain := min_le_right _ _
    simpa only [neg_mul] using neg_le_neg
      (mul_le_mul_of_nonneg_right hgainLe (sq_nonneg (globalDefect data frequency)))
  have hmain := mul_le_mul_of_nonneg_left hpower
    (mul_nonneg (zero_le_one.trans hC) (zero_le_one.trans hX))
  constructor
  · exact h.1.trans hmain
  · intro weight hweight
    apply (h.2 weight hweight).trans
    have hscaled := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmain (by norm_num : (0 : ℝ) ≤ 204800))
      (by positivity : 0 ≤ Real.log (2 * Xreal) ^ 6)
    convert hscaled using 1 <;> ring

end GelfondSarnak.Transfer
