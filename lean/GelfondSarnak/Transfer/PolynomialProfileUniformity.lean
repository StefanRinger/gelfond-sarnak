import GelfondSarnak.Transfer.PolynomialWeightProgressions
import GelfondSarnak.Transfer.PolynomialMergedProfiles
import GelfondSarnak.Transfer.OuterPowerSaving

/-! # Uniform arithmetic estimates over the fixed finite merged profiles

The profile and reference range is fixed before the original positions.
The common Type-I cutoff is chosen first; each Type-II construction is
then used at that same cutoff. Only after this choice are the remaining
finite minima, constant, and threshold taken. No padding is introduced.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Polynomial Targets Arithmetic Filter

/-- Paper: b:mb-class, b:glob-coefficient-uniformity, b:digital-estimate.
All genuine merged profiles and all their references admit one set of polynomial
progression constants. The quantified family is finite and depends only on the
original structural data and fixed class bases. -/
theorem exists_polynomial_profile_progression_estimates
    (data : GlobalData) (classBases : DistinctBases)
    (hindependent : ∀ c d, c ≠ d →
      ¬ MultiplicativelyDependent (classBases.base c) (classBases.base d))
    (degree : ℕ) (hs : 2 ≤ degree)
    (leadingLower coefficientPower : ℝ) (hleadingLower : 0 < leadingLower) :
    ∃ epsilon gain C : ℝ,
      0 < epsilon ∧ epsilon ≤ 1 ∧ 0 < gain ∧ gain ≤ 1 / 8 ∧ 1 ≤ C ∧
      ∀ᶠ Xreal : ℝ in atTop,
        ∀ reference : MergedProfileReference data classBases,
        let profileData := mergedProfileGlobalData data classBases reference.1
        ∀ (P : ℝ[X]) (hP : P.natDegree = degree),
        leadingLower ≤ P.coeff degree → P.coeff degree ≤ Xreal ^ epsilon →
        (∀ i < degree, |P.coeff i| ≤ Xreal ^ coefficientPower) →
        ∀ positions : GlobalPosition profileData,
        (∀ a, Function.Injective (positions a)) →
        (∀ a j, (positions a j : ℝ) ≤ Xreal ^ epsilon) →
        ∀ (twist : ℝ[X]), twist.natDegree ≤ data.twistDegree →
        ∀ weights : GlobalDigitWeight profileData, (∀ a j, weights a j 0 = 0) →
        ∀ interval : SummationInterval Xreal,
        ∀ (d : ℕ) [NeZero d] (a : ZMod d),
        let E := Xreal ^ (-gain * carryDefect
          (classBases.base reference.2.1) (weights reference.2.1 reference.2.2))
        (‖progressionWeightedIntervalSum
            (digitWeightGlobalPhase profileData P.eval positions weights twist)
            interval .unit d a‖ ≤ C * Xreal * E) ∧
        (∀ weight : ArithmeticWeight, weight ≠ .unit →
          ‖progressionWeightedIntervalSum
              (digitWeightGlobalPhase profileData P.eval positions weights twist)
              interval weight d a‖ ≤
            204800 * C * Xreal * E * Real.log (2 * Xreal) ^ 6) := by
  have hprime (c : Fin classBases.count) :
      ∃ p : ℕ, p.Prime ∧ p ∣ classBases.base c :=
    Nat.exists_prime_and_dvd (by have := classBases.base_ge_two c; omega)
  choose prime hprime hprimeDvd using hprime
  have hchoice (reference : MergedProfileReference data classBases) :=
    exists_polynomial_weight_progression_estimates
      (mergedProfileGlobalData data classBases reference.1) degree hs
      reference.2.1 reference.2.2
      (fun a ha => hindependent a reference.2.1 ha)
      (hprime reference.2.1) (hprimeDvd reference.2.1)
      leadingLower coefficientPower hleadingLower
  choose cutoff hcutoff hcutoffSmall hafterCutoff using hchoice
  let b := finiteStageGain cutoff
  have hb : 0 < b := finiteStageGain_pos cutoff hcutoff
  have hper (reference : MergedProfileReference data classBases) :=
    hafterCutoff reference b hb (finiteStageGain_le cutoff reference)
  choose epsilonAt gainAt constantAt hepsilonAt hepsilonAtOne hgainAt
    hgainAtUpper hconstantAt hestimates using hper
  let epsilon := min 1 (finiteStageGain epsilonAt)
  let gain := min (1 / 8) (finiteStageGain gainAt)
  let C := 1 + ∑ reference, constantAt reference
  have hepsilon : 0 < epsilon := lt_min (by norm_num)
    (finiteStageGain_pos epsilonAt hepsilonAt)
  have hgain : 0 < gain := lt_min (by norm_num)
    (finiteStageGain_pos gainAt hgainAt)
  have hsum : 0 ≤ ∑ reference, constantAt reference :=
    Finset.sum_nonneg (fun reference _ => zero_le_one.trans (hconstantAt reference))
  have hC : 1 ≤ C := by dsimp only [C]; linarith
  refine ⟨epsilon, gain, C, hepsilon, min_le_left _ _, hgain,
    min_le_left _ _, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_all.mpr hestimates]
    with Xreal hX hall
  intro reference
  dsimp only
  intro P hP hleading hleadingUpper hcoefficients positions hinjective
    hpositions twist htwist weights hw interval d hd a
  letI : NeZero d := hd
  have hepsilonRef : epsilon ≤ epsilonAt reference :=
    (min_le_right _ _).trans (finiteStageGain_le epsilonAt reference)
  have hpositionsRef (c) (j) : (positions c j : ℝ) ≤ Xreal ^ epsilonAt reference :=
    (hpositions c j).trans (Real.rpow_le_rpow_of_exponent_le hX hepsilonRef)
  have hleadingRef : P.coeff degree ≤ Xreal ^ epsilonAt reference :=
    hleadingUpper.trans (Real.rpow_le_rpow_of_exponent_le hX hepsilonRef)
  have h := hall reference P hP hleading hleadingRef hcoefficients positions
    hinjective hpositionsRef twist htwist weights hw interval d a
  have hgainRef : gain ≤ gainAt reference :=
    (min_le_right _ _).trans (finiteStageGain_le gainAt reference)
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
    convert hscaled using 1 <;> (try dsimp only [mergedProfileGlobalData]) <;> ring

end GelfondSarnak.Transfer
