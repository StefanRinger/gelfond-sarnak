import GelfondSarnak.Targets.NormalityFromMain
import GelfondSarnak.Transfer.PolynomialNormality
import GelfondSarnak.Power.PowerGlobalConclusion

/-! # Nonintegral-power and all-input word normality and prime-start word normality

The unconditional power and all-input main theorems supply each fixed word
length. The total sequence and its finite initial completion are handled
by the generic word-frequency layer, including prime starts. No prime
number theorem, GRH statement or additional estimate is assumed here.
-/

set_option autoImplicit false
noncomputable section
open Classical Filter
open scoped BigOperators Topology

namespace GelfondSarnak.PowerTransfer
open Targets

/-- Paper: b:cor-digit-normality, master:B, `master:B` (power case). Nonintegral-power
joint digit sequences are normal and have uniform words at prime starts on
their literal joint residue alphabet. -/
theorem power_joint_word_normality (data : MainData)
    (hinput : powerInputs data.input) :
    WordNormal (mainOutputSequence data) ∧ PrimeWordNormal (mainOutputSequence data) := by
  apply wordNormal_of_mainConclusions data
  intro length hlength
  exact power_mainConclusion (data.withWordLength length hlength) hinput

/-- Paper: b:cor-digit-normality, master:B. Joint digit sequences for every
admissible input (polynomial or nonintegral power) are normal and have
uniform words at prime starts on their literal joint residue alphabet. -/
theorem allInputs_joint_word_normality (data : MainData) :
    WordNormal (mainOutputSequence data) ∧ PrimeWordNormal (mainOutputSequence data) := by
  apply wordNormal_of_mainConclusions data
  intro length hlength
  exact allInputs_mainConclusion (data.withWordLength length hlength)

/-- Paper: b:cor-digit-normality (sufficient direction), master:B, `b:cor-digit-normality` (power
sufficient direction). For every positive scale and nonintegral exponent `c > 1`, coprimality of the
output modulus with `q - 1` gives actual word normality and uniform words at prime starts. -/
theorem power_digit_normality {scale c : ℝ} (hscale : 0 < scale) (hc : 1 < c)
    (hnonint : ∀ z : ℤ, c ≠ (z : ℝ)) (q m : ℕ) (hq : 2 ≤ q) (hm : 2 ≤ m)
    (hcoprime : Nat.Coprime m (q - 1)) :
    letI : NeZero m := ⟨by omega⟩
    WordNormal (Transfer.digitResidueSequence (fun x => scale * Real.rpow x c) q m) ∧
      PrimeWordNormal (Transfer.digitResidueSequence (fun x => scale * Real.rpow x c) q m) := by
  letI : NeZero m := ⟨by omega⟩
  let input : AdmissibleInput := .power scale c hscale hc hnonint
  let data := singleMainData input q m hq hm hcoprime
  let equivalence := Transfer.singleMainAlphabetEquiv input q m hq hm hcoprime
  obtain ⟨hinteger, hprime⟩ := power_joint_word_normality data True.intro
  change WordNormal (fun n => equivalence (mainOutputSequence data n)) ∧
    PrimeWordNormal (fun n => equivalence (mainOutputSequence data n))
  exact ⟨hinteger.map_equiv equivalence, hprime.map_equiv equivalence⟩

/-- Paper: def:words, b:cor-digit-normality, `b:def-words`,
`b:cor-digit-normality`. Arbitrary choices at finitely many initial indices
leave nonintegral-power joint normality and prime-start normality unchanged. -/
theorem power_joint_word_normality_of_agree_from (data : MainData)
    (hinput : powerInputs data.input) (sequence : ℕ → MainAlphabet data)
    (start : ℕ) (hagree : ∀ n, start ≤ n → sequence n = mainOutputSequence data n) :
    WordNormal sequence ∧ PrimeWordNormal sequence := by
  obtain ⟨hinteger, hprime⟩ := power_joint_word_normality data hinput
  exact ⟨hinteger.of_agree_from start hagree,
    hprime.of_agree_from start hagree⟩

end GelfondSarnak.PowerTransfer
