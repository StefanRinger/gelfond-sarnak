import GelfondSarnak.Targets.WordFrequencyLimits
import GelfondSarnak.Targets.MainFromGlobal

/-! # Ordinary and prime word limits from the main theorem

The main theorem omits negative digital arguments. The total sequence here
uses the floor-to-natural convention at every index; its actual word counts differ
from the counts of the main theorem by a bounded initial segment.
-/

set_option autoImplicit false
noncomputable section
open Classical Filter
open scoped BigOperators Topology

namespace GelfondSarnak.Targets

/-- The literal joint residue alphabet of the prescribed bases and moduli. -/
abbrev MainAlphabet (data : MainData) := (i : Fin data.bases.count) → ZMod (data.modulus i)

/-- A total joint digit sequence, using the natural-floor convention also at the finitely
many negative input arguments. -/
def mainOutputSequence (data : MainData) (n : ℕ) : MainAlphabet data :=
  fun i => (floorDigitSum (data.bases.base i) data.input.eval n : ZMod (data.modulus i))

/-- Transpose an ordinary alphabet word into the original base-position array. -/
def mainResidueWord (data : MainData) (word : Fin data.wordLength → MainAlphabet data) :
    ResidueWord data := fun i j => word j i

/-- Paper: def:words, master:B, b:def-words, master:B.
The density in the unchanged joint theorem is the uniform density of
one word on the actual joint residue alphabet. -/
theorem jointWordDensity_eq_uniform (data : MainData) :
    jointWordDensity data = uniformWordDensity (MainAlphabet data) data.wordLength := by
  simp [jointWordDensity, uniformWordDensity, MainAlphabet, Fintype.card_pi,
    ZMod.card, Finset.prod_pow]

/-- Paper: def:words, master:B, b:def-words, master:B.
The actual total-sequence word count differs from the unchanged main
count only at initial starts with a negative digital argument. The bound
is uniform in the cutoff, the word and the choice of prime starts. -/
theorem wordCount_sub_jointWordCount_le (data : MainData) (start : ℕ)
    (hstart : ∀ n, start ≤ n → nonnegativeArgument data.input.eval n)
    (word : Fin data.wordLength → MainAlphabet data) (N : ℕ) (primeStarts : Bool) :
    |(wordCount (mainOutputSequence data) word N primeStarts : ℝ) -
      jointWordCount data (mainResidueWord data word) N primeStarts| ≤ start := by
  have hjoint : jointWordCount data (mainResidueWord data word) N primeStarts =
      positivePredicateCount (fun n =>
        (primeStarts = true → Nat.Prime n) ∧
        (∀ j : Fin data.wordLength,
          nonnegativeArgument data.input.eval (n + j.val)) ∧
        (∀ (i : Fin data.bases.count) (j : Fin data.wordLength),
          (floorDigitSum (data.bases.base i) data.input.eval (n + j.val) :
            ZMod (data.modulus i)) = mainResidueWord data word i j)) N := by
    unfold jointWordCount positivePredicateCount
    apply congrArg Finset.card
    ext n
    simp only [Finset.mem_filter]
  rw [wordCount, hjoint]
  apply positivePredicateCount_sub_le_of_agree_from _ _ start _ N
  intro n hn
  have hnonnegative (j : Fin data.wordLength) :
      nonnegativeArgument data.input.eval (n + j.val) := hstart _ (by omega)
  constructor
  · rintro ⟨hprime, hword⟩
    refine ⟨hprime, hnonnegative, ?_⟩
    intro i j
    exact congrFun (hword j) i
  · rintro ⟨hprime, _hnonnegative, hword⟩
    refine ⟨hprime, ?_⟩
    intro j
    funext i
    exact hword i j

/-- Paper: b:cor-digit-normality, def:words, master:B, b:def-words. The unchanged main
target implies the literal integer and prime word limits of the total
joint sequence. The initial omission is discharged explicitly. -/
theorem MainConclusion.word_frequency_tendsto (data : MainData)
    (hmain : MainConclusion data) (word : Fin data.wordLength → MainAlphabet data) :
    Tendsto (fun N => wordFrequency (mainOutputSequence data) word N false) atTop
        (𝓝 (uniformWordDensity (MainAlphabet data) data.wordLength)) ∧
      Tendsto (fun N => wordFrequency (mainOutputSequence data) word N true) atTop
        (𝓝 (uniformWordDensity (MainAlphabet data) data.wordLength)) := by
  obtain ⟨eta, C, threshold, heta, hC, _hthreshold, hcounts⟩ := hmain
  obtain ⟨start, hstart⟩ := data.input.eventually_nonnegative
  have hinteger : Tendsto (fun N =>
      (jointWordCount data (mainResidueWord data word) N false : ℝ) / N)
      atTop (𝓝 (jointWordDensity data)) := by
    apply integer_count_frequency_tendsto _ (jointWordDensity data) C eta heta
    filter_upwards [eventually_ge_atTop threshold] with N hN
    exact (hcounts N hN (mainResidueWord data word)).1
  have hprime : Tendsto (fun N =>
      (jointWordCount data (mainResidueWord data word) N true : ℝ) / primeCount N)
      atTop (𝓝 (jointWordDensity data)) := by
    apply prime_count_frequency_tendsto _ (jointWordDensity data) C eta hC.le heta
    filter_upwards [eventually_ge_atTop threshold] with N hN
    exact (hcounts N hN (mainResidueWord data word)).2
  have hdifference (primeStarts : Bool) := normalizedCount_difference_tendsto_zero
    (fun N => wordCount (mainOutputSequence data) word N primeStarts)
    (fun N => jointWordCount data (mainResidueWord data word) N primeStarts) start
    (fun N => wordCount_sub_jointWordCount_le data start hstart word N primeStarts)
    primeStarts
  constructor
  · simpa only [wordFrequency, wordSamplingCount, Bool.false_eq_true, ite_false,
      sub_add_cancel, zero_add, jointWordDensity_eq_uniform] using
      (hdifference false).add hinteger
  · simpa only [wordFrequency, wordSamplingCount, ite_true,
      sub_add_cancel, zero_add, jointWordDensity_eq_uniform] using
      (hdifference true).add hprime

/-- Change only the positive word length in the fixed main data. -/
def MainData.withWordLength (data : MainData) (length : ℕ) (hlength : 1 ≤ length) : MainData :=
  { data with wordLength := length, wordLength_pos := hlength }

/-- Paper: b:cor-digit-normality, def:words, b:def-words. A main theorem at each fixed
word length gives both normality assertions for the same total joint
sequence. Constants may depend on the word length, as in the paper. -/
theorem wordNormal_of_mainConclusions (data : MainData)
    (hmain : ∀ length : ℕ, ∀ hlength : 1 ≤ length,
      MainConclusion (data.withWordLength length hlength)) :
    WordNormal (mainOutputSequence data) ∧ PrimeWordNormal (mainOutputSequence data) := by
  constructor
  · intro length hlength word
    exact (MainConclusion.word_frequency_tendsto (data.withWordLength length hlength)
      (hmain length hlength) word).1
  · intro length hlength word
    exact (MainConclusion.word_frequency_tendsto (data.withWordLength length hlength)
      (hmain length hlength) word).2

end GelfondSarnak.Targets
