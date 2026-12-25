import GelfondSarnak.Power.PowerTypeI
import GelfondSarnak.Power.PowerTypeII
import GelfondSarnak.Transfer.PolynomialJointArithmetic
import GelfondSarnak.Transfer.PolynomialWeightProgressions
import GelfondSarnak.Transfer.PolynomialProfileUniformity
import GelfondSarnak.Transfer.PolynomialOriginalProgressions
import GelfondSarnak.Transfer.PolynomialGlobalConclusion
import GelfondSarnak.Targets.Corollaries

/-! # The global power conclusion and unconditional Theorem B for all inputs

All analytic inputs for nonintegral powers `scale * x ^ c` (`c > 1`) come
from `exists_typeI_power_arithmetic_estimate` and
`exists_typeII_power_arithmetic_estimate`. Reusing the five-weight arithmetic transfer,
dependent-base merging, and geometric dyadic summation discharges `GlobalConclusion` for every fixed
power input, and together with `Transfer.polynomial_globalForInputs` proves
`ProofInputs.GlobalDigitalEstimate` without GRH or any other hypothesis.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.PowerTransfer
open Targets Arithmetic Transfer Filter

/-- Paper: b:sp-I, b:sp-II, a:weight-transfer, b:digital-estimate, `master:B` (power case). The
actual nonintegral-power Type-I and Type-II estimates hold jointly at every later positive cutoff
below one fixed admissible bound. Type II is constructed after that cutoff is chosen. One position
exponent, one positive bounded gain, one constant at least one, and one threshold precede every
position family, twist, and zero-normalized digit weight. -/
theorem exists_power_joint_arithmetic_estimates
    (data : GlobalData) {scale c : ℝ} (hscale : 0 < scale) (hc : 1 < c)
    (hnonint : c ∉ Set.range (Int.cast : ℤ → ℝ))
    (star : Fin data.bases.count) (referencePosition : Fin (data.positionCount star))
    (hindep : ∀ a, a ≠ star →
      ¬ MultiplicativelyDependent (data.bases.base a) (data.bases.base star)) :
    ∃ b0 : ℝ, 0 < b0 ∧ b0 ≤ 1 / 100 ∧
      ∀ b : ℝ, 0 < b → b ≤ b0 →
      ∃ epsilon gain C : ℝ,
        0 < epsilon ∧ epsilon ≤ 1 ∧ 0 < gain ∧ gain ≤ 1 / 8 ∧ 1 ≤ C ∧
        ∀ᶠ Xreal : ℝ in atTop,
          ∀ positions : GlobalPosition data,
          (∀ a, Function.Injective (positions a)) →
          (∀ a j, (positions a j : ℝ) ≤ Xreal ^ epsilon) →
          ∀ twist : Polynomial ℝ, twist.natDegree ≤ data.twistDegree →
          ∀ weights : GlobalDigitWeight data, (∀ a j, weights a j 0 = 0) →
          Arithmetic.TypeIEstimate Xreal (Xreal ^ b)
            (Xreal ^ (-gain * carryDefect (data.bases.base star) (weights star referencePosition))) C
            (digitWeightGlobalPhase data (fun x => scale * Real.rpow x c) positions weights twist) ∧
          Arithmetic.TypeIIEstimate Xreal (Xreal ^ b)
            (Xreal ^ (-gain * carryDefect (data.bases.base star) (weights star referencePosition))) C
            (digitWeightGlobalPhase data (fun x => scale * Real.rpow x c) positions weights twist) := by
  obtain ⟨b0, epsilonI, gainI, CI, hb0, hb0Small, hepsilonI, hepsilonIOne,
    hgainI, hCI, htypeI⟩ :=
    exists_typeI_power_arithmetic_estimate data hscale hc hnonint star referencePosition hindep
  refine ⟨b0, hb0, hb0Small, ?_⟩
  intro b hb hbb0
  have hbSmall : b ≤ 1 / 100 := hbb0.trans hb0Small
  obtain ⟨epsilonII, gainII, CII, hepsilonII, _hepsilonIIOne,
    hgainII, hCII, htypeII⟩ :=
    exists_typeII_power_arithmetic_estimate data hscale hc hnonint star referencePosition
      hindep hb hbSmall
  let epsilon := min epsilonI epsilonII
  let gain := min (1 / 8 : ℝ) (min gainI gainII)
  let C := 1 + CI + CII
  have hepsilon : 0 < epsilon := lt_min hepsilonI hepsilonII
  have hepsilonIle : epsilon ≤ epsilonI := min_le_left _ _
  have hepsilonIIle : epsilon ≤ epsilonII := min_le_right _ _
  have hepsilonOne : epsilon ≤ 1 := hepsilonIle.trans hepsilonIOne
  have hgain : 0 < gain := lt_min (by norm_num) (lt_min hgainI hgainII)
  have hgainSmall : gain ≤ 1 / 8 := min_le_left _ _
  have hgainIle : gain ≤ gainI := (min_le_right _ _).trans (min_le_left _ _)
  have hgainIIle : gain ≤ gainII := (min_le_right _ _).trans (min_le_right _ _)
  have hCone : 1 ≤ C := by dsimp only [C]; linarith
  have hCIle : CI ≤ C := by dsimp only [C]; linarith
  have hCIIle : CII ≤ C := by dsimp only [C]; linarith
  refine ⟨epsilon, gain, C, hepsilon, hepsilonOne, hgain, hgainSmall, hCone, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), htypeI, htypeII]
    with Xreal hX htypeI htypeII
  intro positions hinjective hpositions twist htwist weights hw
  have hcapI : Xreal ^ epsilon ≤ Xreal ^ epsilonI :=
    Real.rpow_le_rpow_of_exponent_le hX hepsilonIle
  have hcapII : Xreal ^ epsilon ≤ Xreal ^ epsilonII :=
    Real.rpow_le_rpow_of_exponent_le hX hepsilonIIle
  have hpositionsI (a : Fin data.bases.count) (j : Fin (data.positionCount a)) :
      (positions a j : ℝ) ≤ Xreal ^ epsilonI := (hpositions a j).trans hcapI
  have hpositionsII (a : Fin data.bases.count) (j : Fin (data.positionCount a)) :
      (positions a j : ℝ) ≤ Xreal ^ epsilonII := (hpositions a j).trans hcapII
  have hI := htypeI positions hinjective hpositionsI twist htwist weights hw
  have hII := htypeII positions hinjective hpositionsII twist htwist weights hw
  let defect := carryDefect (data.bases.base star) (weights star referencePosition)
  have hdefect : 0 ≤ defect := carryDefect_nonneg _ _
  have herrorI : Xreal ^ (-gainI * defect) ≤ Xreal ^ (-gain * defect) := by
    apply Real.rpow_le_rpow_of_exponent_le hX
    have hproduct := mul_le_mul_of_nonneg_right hgainIle hdefect
    linarith
  have herrorII : Xreal ^ (-gainII * defect) ≤ Xreal ^ (-gain * defect) := by
    apply Real.rpow_le_rpow_of_exponent_le hX
    have hproduct := mul_le_mul_of_nonneg_right hgainIIle hdefect
    linarith
  have hXnonnegative : 0 ≤ Xreal := zero_le_one.trans hX
  have hcutoff : Xreal ^ b ≤ Xreal ^ b0 :=
    Real.rpow_le_rpow_of_exponent_le hX hbb0
  refine ⟨?_, ?_⟩
  · exact Transfer.typeIEstimate_mono_original_parameters hXnonnegative
      (Real.rpow_nonneg hXnonnegative b) hcutoff
      (Real.rpow_nonneg hXnonnegative _) herrorI hCI.le hCIle hI
  · exact Transfer.typeIIEstimate_mono_original_parameters
      (Real.rpow_nonneg hXnonnegative _) herrorII hCIIle hII

/-- Paper: b:sp-I, b:sp-II, a:weight-transfer, b:digital-estimate, `master:B` (power case). The
actual nonintegral-power construction supplies all five arithmetic weights on every original
interval and every residue class, with no logarithmic loss for the unit weight. -/
theorem exists_power_weight_progression_estimates
    (data : GlobalData) {scale c : ℝ} (hscale : 0 < scale) (hc : 1 < c)
    (hnonint : c ∉ Set.range (Int.cast : ℤ → ℝ))
    (star : Fin data.bases.count) (referencePosition : Fin (data.positionCount star))
    (hindep : ∀ a, a ≠ star →
      ¬ MultiplicativelyDependent (data.bases.base a) (data.bases.base star)) :
    ∃ b0 : ℝ, 0 < b0 ∧ b0 ≤ 1 / 100 ∧
      ∀ b : ℝ, 0 < b → b ≤ b0 →
      ∃ epsilon gain C : ℝ,
        0 < epsilon ∧ epsilon ≤ 1 ∧ 0 < gain ∧ gain ≤ 1 / 8 ∧ 1 ≤ C ∧
        ∀ᶠ Xreal : ℝ in atTop,
          ∀ positions : GlobalPosition data,
          (∀ a, Function.Injective (positions a)) →
          (∀ a j, (positions a j : ℝ) ≤ Xreal ^ epsilon) →
          ∀ (twist : Polynomial ℝ), twist.natDegree ≤ data.twistDegree →
          ∀ weights : GlobalDigitWeight data, (∀ a j, weights a j 0 = 0) →
          ∀ interval : SummationInterval Xreal,
          ∀ (d : ℕ) [NeZero d] (a : ZMod d),
          let E := Xreal ^ (-gain * carryDefect (data.bases.base star) (weights star referencePosition))
          (‖progressionWeightedIntervalSum
              (digitWeightGlobalPhase data (fun x => scale * Real.rpow x c) positions weights twist)
              interval .unit d a‖ ≤ C * Xreal * E) ∧
          (∀ weight : ArithmeticWeight, weight ≠ .unit →
            ‖progressionWeightedIntervalSum
                (digitWeightGlobalPhase data (fun x => scale * Real.rpow x c) positions weights twist)
                interval weight d a‖ ≤
              204800 * C * Xreal * E * Real.log (2 * Xreal) ^ 6) := by
  obtain ⟨b0, hb0, hb0Small, hcommon⟩ :=
    exists_power_joint_arithmetic_estimates data hscale hc hnonint star referencePosition hindep
  refine ⟨b0, hb0, hb0Small, ?_⟩
  intro b hb hbb0
  obtain ⟨epsilon, gain, C, hepsilon, hepsilonOne, hgain, hgainUpper, hC, hestimates⟩ :=
    hcommon b hb hbb0
  refine ⟨epsilon, gain, C, hepsilon, hepsilonOne, hgain, hgainUpper, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (3 : ℝ), hestimates] with Xreal hX hestimates
  intro positions hinjective hpositions twist htwist weights hw interval d hd a
  let : NeZero d := hd
  let f := digitWeightGlobalPhase data (fun x => scale * Real.rpow x c) positions weights twist
  let defect := carryDefect (data.bases.base star) (weights star referencePosition)
  let E := Xreal ^ (-gain * defect)
  have hXone : 1 ≤ Xreal := by linarith
  have hU : 1 ≤ Xreal ^ b := Real.one_le_rpow hXone hb.le
  have hUX : Xreal ^ b ≤ Xreal ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hXone (by linarith [hbb0, hb0Small])
  have hE := Transfer.carrySaving_bounds hXone hgain.le hgainUpper
    (carryDefect_nonneg (data.bases.base star) (weights star referencePosition))
    (carryDefect_le_two (data.bases.base star) (weights star referencePosition))
  have hlinear (theta : ℝ) :
      TypeIEstimate Xreal (Xreal ^ b) E C (fun n => f n * e (theta * (n : ℝ))) ∧
      TypeIIEstimate Xreal (Xreal ^ b) E C (fun n => f n * e (theta * (n : ℝ))) := by
    have h := hestimates positions hinjective hpositions
      (twist + Polynomial.C theta * Polynomial.X)
      (Transfer.globalTwist_add_linear_natDegree_le data twist htwist theta) weights hw
    simp only [Transfer.digitWeightGlobalPhase_add_linear_fun] at h
    exact h
  exact common_weight_transfer_progressions hX hU hUX hE.1 hE.2 hC
    (fun n => norm_digitWeightGlobalPhase_le_one data (fun x => scale * Real.rpow x c)
      positions weights twist n)
    (fun theta => (hlinear theta).1) (fun theta => (hlinear theta).2) interval d a

/-- Paper: b:mb-class, b:digital-estimate, `master:B` (power case).
All genuine merged profiles and all their references admit one set of
nonintegral-power progression constants. -/
theorem exists_power_profile_progression_estimates
    (data : GlobalData) (classBases : DistinctBases)
    (hindependent : ∀ c d, c ≠ d →
      ¬ MultiplicativelyDependent (classBases.base c) (classBases.base d))
    {scale c : ℝ} (hscale : 0 < scale) (hc : 1 < c)
    (hnonint : c ∉ Set.range (Int.cast : ℤ → ℝ)) :
    ∃ epsilon gain C : ℝ,
      0 < epsilon ∧ epsilon ≤ 1 ∧ 0 < gain ∧ gain ≤ 1 / 8 ∧ 1 ≤ C ∧
      ∀ᶠ Xreal : ℝ in atTop,
        ∀ reference : Transfer.MergedProfileReference data classBases,
        let profileData := Transfer.mergedProfileGlobalData data classBases reference.1
        ∀ positions : GlobalPosition profileData,
        (∀ a, Function.Injective (positions a)) →
        (∀ a j, (positions a j : ℝ) ≤ Xreal ^ epsilon) →
        ∀ (twist : Polynomial ℝ), twist.natDegree ≤ data.twistDegree →
        ∀ weights : GlobalDigitWeight profileData, (∀ a j, weights a j 0 = 0) →
        ∀ interval : SummationInterval Xreal,
        ∀ (d : ℕ) [NeZero d] (a : ZMod d),
        let E := Xreal ^ (-gain * carryDefect
          (classBases.base reference.2.1) (weights reference.2.1 reference.2.2))
        (‖progressionWeightedIntervalSum
            (digitWeightGlobalPhase profileData (fun x => scale * Real.rpow x c) positions weights twist)
            interval .unit d a‖ ≤ C * Xreal * E) ∧
        (∀ weight : ArithmeticWeight, weight ≠ .unit →
          ‖progressionWeightedIntervalSum
              (digitWeightGlobalPhase profileData (fun x => scale * Real.rpow x c) positions weights twist)
              interval weight d a‖ ≤
            204800 * C * Xreal * E * Real.log (2 * Xreal) ^ 6) := by
  have hchoice (reference : Transfer.MergedProfileReference data classBases) :=
    exists_power_weight_progression_estimates
      (Transfer.mergedProfileGlobalData data classBases reference.1)
      hscale hc hnonint reference.2.1 reference.2.2
      (fun a ha => hindependent a reference.2.1 ha)
  choose cutoff hcutoff hcutoffSmall hafterCutoff using hchoice
  let b := Transfer.finiteStageGain cutoff
  have hb : 0 < b := Transfer.finiteStageGain_pos cutoff hcutoff
  have hper (reference : Transfer.MergedProfileReference data classBases) :=
    hafterCutoff reference b hb (Transfer.finiteStageGain_le cutoff reference)
  choose epsilonAt gainAt constantAt hepsilonAt hepsilonAtOne hgainAt
    hgainAtUpper hconstantAt hestimates using hper
  let epsilon := min 1 (Transfer.finiteStageGain epsilonAt)
  let gain := min (1 / 8) (Transfer.finiteStageGain gainAt)
  let C := 1 + ∑ reference, constantAt reference
  have hepsilon : 0 < epsilon := lt_min (by norm_num)
    (Transfer.finiteStageGain_pos epsilonAt hepsilonAt)
  have hgain : 0 < gain := lt_min (by norm_num)
    (Transfer.finiteStageGain_pos gainAt hgainAt)
  have hsum : 0 ≤ ∑ reference, constantAt reference :=
    Finset.sum_nonneg (fun reference _ => zero_le_one.trans (hconstantAt reference))
  have hC : 1 ≤ C := by dsimp only [C]; linarith
  refine ⟨epsilon, gain, C, hepsilon, min_le_left _ _, hgain,
    min_le_left _ _, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_all.mpr hestimates]
    with Xreal hX hall
  intro reference
  dsimp only
  intro positions hinjective hpositions twist htwist weights hw interval d hd a
  letI : NeZero d := hd
  have hepsilonRef : epsilon ≤ epsilonAt reference :=
    (min_le_right _ _).trans (Transfer.finiteStageGain_le epsilonAt reference)
  have hpositionsRef (c) (j) : (positions c j : ℝ) ≤ Xreal ^ epsilonAt reference :=
    (hpositions c j).trans (Real.rpow_le_rpow_of_exponent_le hX hepsilonRef)
  have h := hall reference positions hinjective hpositionsRef twist htwist weights hw interval d a
  have hgainRef : gain ≤ gainAt reference :=
    (min_le_right _ _).trans (Transfer.finiteStageGain_le gainAt reference)
  have hconstantRef : constantAt reference ≤ C := by
    have hsingle := Finset.single_le_sum
      (fun other _ => zero_le_one.trans (hconstantAt other)) (Finset.mem_univ reference)
    dsimp only [C]
    linarith
  have hXzero : 0 ≤ Xreal := zero_le_one.trans hX
  have hdefect := carryDefect_nonneg (classBases.base reference.2.1)
    (weights reference.2.1 reference.2.2)
  have hpower : Xreal ^ (-gainAt reference * carryDefect
      (classBases.base reference.2.1) (weights reference.2.1 reference.2.2)) ≤
      Xreal ^ (-gain * carryDefect
        (classBases.base reference.2.1) (weights reference.2.1 reference.2.2)) := by
    apply Real.rpow_le_rpow_of_exponent_le hX
    simpa only [neg_mul] using neg_le_neg
      (mul_le_mul_of_nonneg_right hgainRef hdefect)
  have hmain : constantAt reference * Xreal *
      Xreal ^ (-gainAt reference * carryDefect
        (classBases.base reference.2.1) (weights reference.2.1 reference.2.2)) ≤
      C * Xreal * Xreal ^ (-gain * carryDefect
        (classBases.base reference.2.1) (weights reference.2.1 reference.2.2)) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hconstantRef hXzero) hpower
      (Real.rpow_nonneg hXzero _) (mul_nonneg (zero_le_one.trans hC) hXzero)
  constructor
  · exact h.1.trans hmain
  · intro weight hweight
    apply (h.2 weight hweight).trans
    have hscaled := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmain (by norm_num : (0 : ℝ) ≤ 204800))
      (by positivity : 0 ≤ Real.log (2 * Xreal) ^ 6)
    convert hscaled using 1 <;> (try dsimp only [Transfer.mergedProfileGlobalData]) <;> ring

/-- Paper: b:mb-class, b:mb-blockidentity, a:weight-transfer, b:digital-estimate, `master:B` (power
case). All original bases, including dependent bases, satisfy the nonintegral-power estimate on
every original interval and progression. The gain is in the unchanged squared global defect, and the
unit weight has no logarithmic loss. -/
theorem exists_power_original_progression_estimates
    (data : GlobalData) {scale c : ℝ} (hscale : 0 < scale) (hc : 1 < c)
    (hnonint : c ∉ Set.range (Int.cast : ℤ → ℝ)) :
    ∃ epsilon gain C : ℝ,
      0 < epsilon ∧ epsilon ≤ 1 ∧ 0 < gain ∧ gain ≤ 1 ∧ 1 ≤ C ∧
      ∀ᶠ Xreal : ℝ in atTop,
        ∀ positions : GlobalPosition data,
        (∀ a, Function.Injective (positions a)) →
        (∀ a j, (positions a j : ℝ) ≤ Xreal ^ epsilon) →
        ∀ frequency : GlobalFrequency data,
        ∀ (twist : Polynomial ℝ), twist.natDegree ≤ data.twistDegree →
        ∀ interval : SummationInterval Xreal,
        ∀ (d : ℕ) [NeZero d] (a : ZMod d),
        let E := Xreal ^ (-gain * (globalDefect data frequency) ^ 2)
        (‖progressionWeightedIntervalSum
            (globalPhase data (fun x => scale * Real.rpow x c) positions frequency twist)
            interval .unit d a‖ ≤ C * Xreal * E) ∧
        (∀ weight : ArithmeticWeight, weight ≠ .unit →
          ‖progressionWeightedIntervalSum
              (globalPhase data (fun x => scale * Real.rpow x c) positions frequency twist)
              interval weight d a‖ ≤
            204800 * C * Xreal * E * Real.log (2 * Xreal) ^ 6) := by
  obtain ⟨classBases, classOf, root, period, exponent, blockLength,
    hclass, _hclassEq, hroot, _hexponent, hperiod, _hperiodDef, _hexponentDvd,
    hdivisor, hbase, hradix, hblock, hcommonRadix, hindependent⟩ :=
    Transfer.exists_polynomial_class_bases data.bases
  obtain ⟨epsilon, carryGain, C, hepsilon, hepsilonOne, hcarryGain,
    _hcarryGainUpper, hC, hprofiles⟩ :=
    exists_power_profile_progression_estimates data classBases hindependent hscale hc hnonint
  let gain := min 1 (Transfer.mergedGlobalGain root period carryGain)
  have hgain : 0 < gain := lt_min (by norm_num)
    (Transfer.mergedGlobalGain_pos root period hcarryGain)
  refine ⟨epsilon, gain, C, hepsilon, hepsilonOne, hgain, min_le_left _ _, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hprofiles] with Xreal hX hall
  intro positions hinjective hpositions frequency twist htwist interval d hd a
  letI : NeZero d := hd
  obtain ⟨label, hselected⟩ := Transfer.exists_actual_merged_reference_power_control
    data classBases classOf hclass root period exponent hroot hperiod hbase hdivisor
    hradix positions hinjective frequency
  let reference : Transfer.MergedProfileReference data classBases :=
    ⟨Transfer.actualMergedProfile data classOf hclass positions, label⟩
  let profileData := Transfer.mergedProfileGlobalData data classBases reference.1
  let mergedPositions : GlobalPosition profileData :=
    Transfer.mergedGlobalPositions data classBases classOf hclass positions
  let mergedWeights : GlobalDigitWeight profileData :=
    Transfer.mergedGlobalDigitWeight data classBases classOf hclass positions frequency
  have hinjectiveMerged (c) : Function.Injective (mergedPositions c) :=
    Transfer.mergedClassPosition_injective data classOf positions c
  have hpositionsMerged (c) (j) : (mergedPositions c j : ℝ) ≤ Xreal ^ epsilon :=
    Transfer.mergedClassPosition_bound data classOf positions hpositions c j
  have hzeroMerged (c) (j) : mergedWeights c j 0 = 0 :=
    Transfer.mergedGlobalDigitWeight_zero data classBases classOf hclass positions frequency c j
  have h := hall reference mergedPositions hinjectiveMerged hpositionsMerged twist htwist
    mergedWeights hzeroMerged interval d a
  have hphase : globalPhase data (fun x => scale * Real.rpow x c) positions frequency twist =
      digitWeightGlobalPhase profileData (fun x => scale * Real.rpow x c)
        mergedPositions mergedWeights twist := by
    funext n
    exact Transfer.globalPhase_eq_mergedDigitWeightGlobalPhase data classBases classOf hclass
      positions frequency blockLength hblock hcommonRadix (fun x => scale * Real.rpow x c) twist n
  rw [← hphase] at h
  have hpower : Xreal ^ (-carryGain * carryDefect (classBases.base label.1)
      (mergedWeights label.1 label.2)) ≤
      Xreal ^ (-gain * (globalDefect data frequency) ^ 2) := by
    apply (hselected carryGain hcarryGain.le Xreal hX).trans
    apply Real.rpow_le_rpow_of_exponent_le hX
    have hgainLe : gain ≤ Transfer.mergedGlobalGain root period carryGain := min_le_right _ _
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

/-- Paper: b:digital-estimate, global:uniform, `master:B` (power case). The global estimate holds
for every fixed nonintegral power `scale * x ^ c` (`scale > 0`, `c > 1`, `c ∉ ℤ`), without GRH. -/
theorem globalConclusion_power (data : GlobalData)
    {scale c : ℝ} (hscale : 0 < scale) (hc : 1 < c)
    (hnonint : ∀ z : ℤ, c ≠ (z : ℝ)) :
    GlobalConclusion data (.power scale c hscale hc hnonint) := by
  have hnonint' : c ∉ Set.range (Int.cast : ℤ → ℝ) := fun ⟨z, hz⟩ => hnonint z hz.symm
  obtain ⟨epsilon, gain, C, hepsilon, _hepsilonOne, hgain, hgainOne, hC, hinterval⟩ :=
    exists_power_original_progression_estimates data hscale hc hnonint'
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp hinterval
  have hrootTends : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop
  have hthreshold : ∀ᶠ N : ℕ in atTop, 2 ≤ N ∧ X0 ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
    (eventually_ge_atTop 2).and (hrootTends.eventually (eventually_ge_atTop X0))
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hthreshold
  let globalC := Transfer.polynomialDyadicConstant * (204800 * C + 4)
  have hglobalC : 0 < globalC := mul_pos Transfer.polynomialDyadicConstant_pos (by linarith)
  refine ⟨epsilon / 2, gain, globalC, 6, max 2 N0,
    by positivity, hgain, hglobalC, by norm_num, le_max_left _ _, ?_⟩
  intro N hN positions hpositions frequency twist htwist cut weight
  have hNtwo : 2 ≤ N := (le_max_left _ _).trans hN
  have hNreal : (2 : ℝ) ≤ N := by exact_mod_cast hNtwo
  have hNone : (1 : ℝ) ≤ N := by linarith
  have hNpositive : (0 : ℝ) < N := by linarith
  have hrootThreshold := (hN0 N ((le_max_right _ _).trans hN)).2
  let L := globalLogLoss weight 6 N
  have hL : 0 ≤ L := by
    dsimp only [L]
    rw [Transfer.globalLogLoss_six]
    split_ifs <;> positivity
  let s := 1 - gain * (globalDefect data frequency) ^ 2
  have hdefect := globalDefect_bounds data frequency
  have hs : 3 / 4 ≤ s := frequency_summation_exponent hgain.le hgainOne hdefect.1 hdefect.2
  have hsOne : s ≤ 1 := by
    dsimp only [s]
    have hnonnegative := mul_nonneg hgain.le (sq_nonneg (globalDefect data frequency))
    linarith
  let inputFn : ℝ → ℝ := fun x => scale * Real.rpow x c
  let f := globalPhase data inputFn positions frequency twist
  have hbounded (n : ℕ) : ‖f n‖ ≤ 1 := by
    rw [show f n = digitWeightGlobalPhase data inputFn positions
      (fun a j digit => frequency a j * (digit : ℝ)) twist n from
        (Transfer.digitWeightGlobalPhase_scalar data inputFn positions frequency twist n).symm]
    exact norm_digitWeightGlobalPhase_le_one data inputFn positions
      (fun a j digit => frequency a j * (digit : ℝ)) twist n
  let block (k : ℕ) := progressionWeightedIntervalSum f (Transfer.originalDyadicCut cut N k)
    weight cut.modulus (cut.residue : ZMod cut.modulus)
  have hblockSmall (k : ℕ) (hk : k ∈ dyadicLevels N)
      (_hsmall : (2 : ℝ) ^ k < (N : ℝ) ^ (1 / 2 : ℝ)) :
      ‖block k‖ ≤ 2 * (2 : ℝ) ^ k * (2 * L) := by
    apply Transfer.progression_interval_trivial_bound (Transfer.dyadic_scale_bounds N (by omega) k hk).1
      (by positivity) f (Transfer.originalDyadicCut cut N k) weight
    intro n hn
    have hweightBound : ‖(weight.value n : ℂ)‖ ≤ 2 * L := by
      by_cases hweight : weight = .unit
      · have hLunit : L = 1 := by simp only [L, globalLogLoss, hweight, ite_true]
        rw [hLunit, hweight]
        exact (Transfer.norm_unit_arithmeticWeight_le_one n).trans (by norm_num)
      · have hnN : n ≤ N := (Finset.mem_filter.mp hn).2.1
        have hnReal : (n : ℝ) ≤ 2 * (N : ℝ) := by
          have : (n : ℝ) ≤ N := by exact_mod_cast hnN
          linarith
        have hLnonunit : L = Real.log (2 * (N : ℝ)) ^ 6 := by
          simp only [L, Transfer.globalLogLoss_six, hweight, ite_false]
        rw [hLnonunit]
        exact (Transfer.norm_arithmeticWeight_le_log hNone weight n hnReal).trans
          (Transfer.one_add_log_le_two_log_six hNreal)
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hbounded n)).trans hweightBound
  have hblockLarge (k : ℕ) (hk : k ∈ dyadicLevels N)
      (hlarge : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ k) :
      ‖block k‖ ≤ (204800 * C * L) * ((2 : ℝ) ^ k) ^ s := by
    let X := (2 : ℝ) ^ k
    have hXbounds := Transfer.dyadic_scale_bounds N (by omega) k hk
    have hXpositive : 0 < X := by positivity
    have hpositionsBlock (a) (j) : (positions a j : ℝ) ≤ X ^ epsilon :=
      (hpositions.2 a j).trans
        (Transfer.half_exponent_le_large_block (Nat.cast_nonneg N) hlarge hepsilon.le)
    letI : NeZero cut.modulus := ⟨by have := cut.modulus_pos; omega⟩
    have h := hX0 X (hrootThreshold.trans hlarge) positions hpositions.1 hpositionsBlock
      frequency twist htwist (Transfer.originalDyadicCut cut N k)
      cut.modulus (cut.residue : ZMod cut.modulus)
    have hpower : X * X ^ (-gain * (globalDefect data frequency) ^ 2) = X ^ s := by
      rw [show s = 1 + (-gain * (globalDefect data frequency) ^ 2) by dsimp only [s]; ring,
        Real.rpow_add hXpositive, Real.rpow_one]
    by_cases hweight : weight = .unit
    · have hLunit : L = 1 := by simp only [L, globalLogLoss, hweight, ite_true]
      have hunit : ‖block k‖ ≤ C * X ^ s := by
        dsimp only [block]
        rw [hweight]
        simpa only [← mul_assoc, ← hpower] using h.1
      apply hunit.trans
      rw [hLunit, mul_one]
      exact mul_le_mul_of_nonneg_right (by linarith : C ≤ 204800 * C)
        (Real.rpow_nonneg (by positivity) _)
    · have hLnonunit : L = Real.log (2 * (N : ℝ)) ^ 6 := by
        simp only [L, Transfer.globalLogLoss_six, hweight, ite_false]
      have hlog : Real.log (2 * X) ^ 6 ≤ L := by
        rw [hLnonunit]
        have hXtwo : 1 ≤ 2 * X := by
          change 1 ≤ 2 * (2 : ℝ) ^ k
          linarith [hXbounds.1]
        apply pow_le_pow_left₀ (Real.log_nonneg hXtwo)
        exact Real.log_le_log (by positivity)
          (mul_le_mul_of_nonneg_left hXbounds.2 (by norm_num))
      apply (h.2 weight hweight).trans
      calc
        _ = (204800 * C * X ^ s) * Real.log (2 * X) ^ 6 := by
          rw [← hpower]
          ring
        _ ≤ (204800 * C * X ^ s) * L :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = _ := by ring
  have hsum := Transfer.dyadic_sum_of_large_block_saving N (by omega) s (204800 * C * L)
    (2 * L) hs hsOne (by positivity) (by positivity) block hblockSmall hblockLarge
  have hfull : ‖globalWeightedSum data inputFn positions frequency twist cut weight N‖ ≤
      globalC * (N : ℝ) ^ s * L := by
    rw [Transfer.globalWeightedSum_eq_originalDyadicCuts]
    convert hsum using 1 <;> dsimp only [globalC] <;> ring
  have hpowerGlobal : (N : ℝ) ^ s = (N : ℝ) *
      Real.exp (-gain * (globalDefect data frequency) ^ 2 * Real.log (N : ℝ)) := by
    rw [show s = 1 + (-gain * (globalDefect data frequency) ^ 2) by dsimp only [s]; ring,
      Real.rpow_add hNpositive, Real.rpow_one, Real.rpow_def_of_pos hNpositive]
    congr 2
    ring
  rw [hpowerGlobal] at hfull
  exact hfull.trans_eq (by dsimp only [L]; ring)

/-- Paper: b:digital-estimate, `master:B` (power case).
The shared input-class target holds unconditionally for all nonintegral
power inputs. -/
theorem power_globalForInputs : GlobalForInputs powerInputs := by
  intro data input hinput
  cases input with
  | polynomial _ _ _ => exact False.elim hinput
  | power scale c hscale hc hnonint => exact globalConclusion_power data hscale hc hnonint

/-- Paper: b:digital-estimate, `master:B`. Proof of
`ProofInputs.GlobalDigitalEstimate` for both polynomials and nonintegral powers, without GRH
or any other hypothesis. -/
theorem allInputs_globalDigitalEstimate : ProofInputs.GlobalDigitalEstimate :=
  globalDigitalEstimate_of_polynomial_and_power Transfer.polynomial_globalForInputs
    power_globalForInputs

/-- Paper: b:digital-estimate, `master:B`.
The parameterized all-input global target holds unconditionally. -/
theorem allInputs_globalForInputs : GlobalForInputs allInputs :=
  globalForInputs_all_iff.mpr allInputs_globalDigitalEstimate

/-- Paper: master:B.
The main joint-word conclusion holds unconditionally for nonintegral powers. -/
theorem power_mainConclusion (data : MainData) (hinput : powerInputs data.input) :
    MainConclusion data :=
  mainConclusion_of_globalForInputs power_globalForInputs data hinput

/-- Paper: master:B.
The main joint-word conclusion holds unconditionally for all admissible inputs. -/
theorem allInputs_mainConclusion (data : MainData) : MainConclusion data :=
  mainTheorem allInputs_globalDigitalEstimate data

/-- Paper: b:thm-all-moduli, allmod:formula, `master:B`.
The all-moduli conclusion holds unconditionally for nonintegral powers. -/
theorem power_allModuliConclusion (data : AllModuliData) (hinput : powerInputs data.input) :
    AllModuliConclusion data :=
  allModuliConclusion_of_globalForInputs power_globalForInputs data hinput

/-- Paper: b:thm-all-moduli, allmod:formula, `master:B`.
The all-moduli conclusion holds unconditionally for all admissible inputs. -/
theorem allInputs_allModuliConclusion (data : AllModuliData) : AllModuliConclusion data :=
  allModuliConclusion_of_global data
    (allInputs_globalDigitalEstimate (allModuliGlobalData data) data.input)

/-- Paper: master:B. Unconditional prime-start
equidistribution of one digit sum for all admissible inputs. -/
theorem allInputs_primeDigitEquidistribution (input : AdmissibleInput) (q m : ℕ)
    (hq : 2 ≤ q) (hm : 2 ≤ m) (hcoprime : Nat.Coprime m (q - 1)) :
    ∃ (eta C : ℝ) (N₀ : ℕ), 0 < eta ∧ 0 < C ∧ 2 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → ∀ residue : ZMod m,
        |(singleDigitCount input q m residue N true : ℝ) - (primeCount N : ℝ) / (m : ℝ)| ≤
          C * Real.rpow (N : ℝ) (1 - eta) / Real.log (N : ℝ) :=
  primeDigitEquidistribution allInputs_globalDigitalEstimate input q m hq hm hcoprime

/-- Paper: master:B. Unconditional integer-start
equidistribution of one digit sum for all admissible inputs. -/
theorem allInputs_integerDigitEquidistribution (input : AdmissibleInput) (q m : ℕ)
    (hq : 2 ≤ q) (hm : 2 ≤ m) (hcoprime : Nat.Coprime m (q - 1)) :
    ∃ (eta C : ℝ) (N₀ : ℕ), 0 < eta ∧ 0 < C ∧ 2 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → ∀ residue : ZMod m,
        |(singleDigitCount input q m residue N false : ℝ) - (N : ℝ) / (m : ℝ)| ≤
          C * Real.rpow (N : ℝ) (1 - eta) :=
  integerDigitEquidistribution allInputs_globalDigitalEstimate input q m hq hm hcoprime

end GelfondSarnak.PowerTransfer
