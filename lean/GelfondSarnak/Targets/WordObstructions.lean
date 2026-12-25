import GelfondSarnak.Targets.WordFrequencyLimits

/-! # Actual missing-word obstructions to both normality assertions

A word excluded after finitely many relevant starts has relative frequency
zero with the original integer or prime denominator. A finite collection
smaller than the full word space therefore obstructs normality whenever it
contains every sufficiently late word. These are counting arguments.
-/

set_option autoImplicit false
noncomputable section
open Classical Filter
open scoped BigOperators Topology

namespace GelfondSarnak.Targets

/-- The literal finite word beginning at the given start of a total sequence. -/
def sequenceWord {alphabet : Type*} (sequence : ℕ → alphabet)
    (length start : ℕ) : Fin length → alphabet := fun j => sequence (start + j.val)

/-- Paper: def:words, b:cor-digit-normality, b:def-words. Every word on a nonempty finite
alphabet has strictly positive uniform density. -/
theorem uniformWordDensity_pos (alphabet : Type*) [Fintype alphabet] [Nonempty alphabet]
    (length : ℕ) : 0 < uniformWordDensity alphabet length := by
  unfold uniformWordDensity
  exact inv_pos.mpr (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _)

/-- Paper: b:cor-digit-normality (necessary direction). A word absent at all relevant starts after
`start` has at most `start` occurrences, with the original cutoff and
the original optional prime restriction. -/
theorem wordCount_le_of_avoided_after {alphabet : Type*} (sequence : ℕ → alphabet)
    {length : ℕ} (word : Fin length → alphabet) (primeStarts : Bool) (start : ℕ)
    (havoid : ∀ n, start ≤ n → (primeStarts = true → Nat.Prime n) →
      ¬ ∀ j, sequence (n + j.val) = word j) (N : ℕ) :
    wordCount sequence word N primeStarts ≤ start := by
  classical
  unfold wordCount positivePredicateCount
  calc
    _ ≤ (Finset.range start).card := by
      apply Finset.card_le_card
      intro n hn
      have hn' : n ∈ (Finset.Icc 1 N).filter (fun n =>
          (primeStarts = true → Nat.Prime n) ∧ ∀ j, sequence (n + j.val) = word j) := by
        convert hn
      obtain ⟨_hinterval, hprime, hword⟩ := Finset.mem_filter.mp hn'
      apply Finset.mem_range.mpr
      by_contra hsmall
      exact havoid n (by omega) hprime hword
    _ = start := Finset.card_range _

/-- Paper: b:cor-digit-normality (necessary direction). Eventual exclusion gives actual frequency
zero, using `N` or the unchanged `primeCount N` as the denominator. -/
theorem wordFrequency_tendsto_zero_of_eventually_avoided {alphabet : Type*}
    (sequence : ℕ → alphabet) {length : ℕ} (word : Fin length → alphabet)
    (primeStarts : Bool)
    (havoid : ∀ᶠ n : ℕ in atTop, (primeStarts = true → Nat.Prime n) →
      ¬ ∀ j, sequence (n + j.val) = word j) :
    Tendsto (fun N => wordFrequency sequence word N primeStarts) atTop (𝓝 (0 : ℝ)) := by
  obtain ⟨start, hstart⟩ := eventually_atTop.mp havoid
  have hbound (N : ℕ) :
      |(wordCount sequence word N primeStarts : ℝ) - (0 : ℕ)| ≤ start := by
    rw [Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast wordCount_le_of_avoided_after sequence word primeStarts start hstart N
  simpa only [wordFrequency, Nat.cast_zero, zero_div, sub_zero] using
    normalizedCount_difference_tendsto_zero
      (fun N => wordCount sequence word N primeStarts) (fun _ => 0) start hbound primeStarts

/-- Paper: b:cor-digit-normality (necessary direction). One eventually absent positive-length
word contradicts ordinary word normality of the actual total sequence. -/
theorem not_wordNormal_of_eventually_avoided {alphabet : Type*} [Fintype alphabet]
    (sequence : ℕ → alphabet) {length : ℕ} (hlength : 1 ≤ length)
    (word : Fin length → alphabet)
    (havoid : ∀ᶠ n : ℕ in atTop, ¬ ∀ j, sequence (n + j.val) = word j) :
    ¬ WordNormal sequence := by
  letI : Nonempty alphabet := ⟨sequence 0⟩
  intro hnormal
  have hzero := wordFrequency_tendsto_zero_of_eventually_avoided sequence word false
    (havoid.mono (fun _ h _ => h))
  have heq : uniformWordDensity alphabet length = 0 :=
    tendsto_nhds_unique (hnormal length hlength word) hzero
  exact (ne_of_gt (uniformWordDensity_pos alphabet length)) heq

/-- Paper: b:cor-digit-normality (necessary direction). One positive-length word eventually absent
at prime starts contradicts prime-start word normality. Its letters are
still read at `p+j`, not along the sequence of consecutive primes. -/
theorem not_primeWordNormal_of_eventually_avoided {alphabet : Type*} [Fintype alphabet]
    (sequence : ℕ → alphabet) {length : ℕ} (hlength : 1 ≤ length)
    (word : Fin length → alphabet)
    (havoid : ∀ᶠ n : ℕ in atTop, Nat.Prime n →
      ¬ ∀ j, sequence (n + j.val) = word j) :
    ¬ PrimeWordNormal sequence := by
  letI : Nonempty alphabet := ⟨sequence 0⟩
  intro hnormal
  have hzero := wordFrequency_tendsto_zero_of_eventually_avoided sequence word true
    (havoid.mono (fun _ h hprime => h (hprime rfl)))
  have heq : uniformWordDensity alphabet length = 0 :=
    tendsto_nhds_unique (hnormal length hlength word) hzero
  exact (ne_of_gt (uniformWordDensity_pos alphabet length)) heq

/-- Paper: b:cor-digit-normality (necessary direction). One eventually absent word obstructs both
normality assertions, without any change of the prime denominator. -/
theorem not_normalities_of_eventually_avoided {alphabet : Type*} [Fintype alphabet]
    (sequence : ℕ → alphabet) {length : ℕ} (hlength : 1 ≤ length)
    (word : Fin length → alphabet)
    (havoid : ∀ᶠ n : ℕ in atTop, ¬ ∀ j, sequence (n + j.val) = word j) :
    ¬ WordNormal sequence ∧ ¬ PrimeWordNormal sequence := by
  exact ⟨not_wordNormal_of_eventually_avoided sequence hlength word havoid,
    not_primeWordNormal_of_eventually_avoided sequence hlength word
      (havoid.mono (fun _ h _ => h))⟩

/-- Paper: b:cor-digit-normality (necessary direction), b:cons-few-words. A finite word collection
strictly smaller than the full word alphabet misses an actual word. -/
theorem exists_word_not_mem_of_card_lt {alphabet : Type*} [Fintype alphabet]
    {length : ℕ} (words : Finset (Fin length → alphabet))
    (hcard : words.card < (Fintype.card alphabet) ^ length) :
    ∃ word : Fin length → alphabet, word ∉ words := by
  classical
  by_contra hmissing
  have hall : ∀ word : Fin length → alphabet, word ∈ words := by
    simpa only [not_exists, not_not] using hmissing
  have heq : words = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
  have hfull : words.card = (Fintype.card alphabet) ^ length := by
    rw [heq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  omega

/-- Paper: b:cor-digit-normality (necessary direction), b:cons-few-words. If a small finite word
collection contains every sufficiently late word, there is one fixed
word excluded after finitely many starts. -/
theorem exists_eventually_avoided_word_of_small_collection
    {alphabet : Type*} [Fintype alphabet] (sequence : ℕ → alphabet)
    {length : ℕ} (words : Finset (Fin length → alphabet))
    (hcard : words.card < (Fintype.card alphabet) ^ length)
    (hwords : ∀ᶠ n : ℕ in atTop, sequenceWord sequence length n ∈ words) :
    ∃ word : Fin length → alphabet,
      ∀ᶠ n : ℕ in atTop, ¬ ∀ j, sequence (n + j.val) = word j := by
  obtain ⟨word, hmissing⟩ := exists_word_not_mem_of_card_lt words hcard
  refine ⟨word, hwords.mono ?_⟩
  intro n hn hword
  have heq : sequenceWord sequence length n = word := funext hword
  exact hmissing (heq ▸ hn)

/-- Paper: b:cor-digit-normality (necessary direction), b:cons-few-words. The actual finite-word
pigeonhole obstruction rules out ordinary and prime-start normality. The polynomial
complexity bound is proved in `Transfer/PolynomialWordCount.lean`. -/
theorem not_normalities_of_small_word_collection {alphabet : Type*} [Fintype alphabet]
    (sequence : ℕ → alphabet) {length : ℕ} (hlength : 1 ≤ length)
    (words : Finset (Fin length → alphabet))
    (hcard : words.card < (Fintype.card alphabet) ^ length)
    (hwords : ∀ᶠ n : ℕ in atTop, sequenceWord sequence length n ∈ words) :
    ¬ WordNormal sequence ∧ ¬ PrimeWordNormal sequence := by
  obtain ⟨word, hword⟩ := exists_eventually_avoided_word_of_small_collection
    sequence words hcard hwords
  exact not_normalities_of_eventually_avoided sequence hlength word hword

/-- Paper: b:cor-digit-normality (necessary direction). An absent word after a surjective letter
projection has an absent lift in the original alphabet. For the polynomial
obstruction, no count of the other lifts is needed. -/
theorem not_normalities_of_eventually_avoided_projection
    {alphabet projectedAlphabet : Type*} [Fintype alphabet]
    (sequence : ℕ → alphabet) (projection : alphabet → projectedAlphabet)
    (hsurjective : Function.Surjective projection) {length : ℕ} (hlength : 1 ≤ length)
    (word : Fin length → projectedAlphabet)
    (havoid : ∀ᶠ n : ℕ in atTop,
      ¬ ∀ j, projection (sequence (n + j.val)) = word j) :
    ¬ WordNormal sequence ∧ ¬ PrimeWordNormal sequence := by
  choose lifted hlifted using fun j : Fin length => hsurjective (word j)
  apply not_normalities_of_eventually_avoided sequence hlength lifted
  filter_upwards [havoid] with n havoid
  intro hword
  apply havoid
  intro j
  exact (congrArg projection (hword j)).trans (hlifted j)

/-- Paper: b:cor-digit-normality (necessary direction), b:cons-few-words. A small eventual
collection for the projected sequence obstructs both normality assertions
of the original sequence. The letter projection need only be surjective. -/
theorem not_normalities_of_small_projected_word_collection
    {alphabet projectedAlphabet : Type*} [Fintype alphabet] [Fintype projectedAlphabet]
    (sequence : ℕ → alphabet) (projection : alphabet → projectedAlphabet)
    (hsurjective : Function.Surjective projection) {length : ℕ} (hlength : 1 ≤ length)
    (words : Finset (Fin length → projectedAlphabet))
    (hcard : words.card < (Fintype.card projectedAlphabet) ^ length)
    (hwords : ∀ᶠ n : ℕ in atTop,
      sequenceWord (fun k => projection (sequence k)) length n ∈ words) :
    ¬ WordNormal sequence ∧ ¬ PrimeWordNormal sequence := by
  obtain ⟨word, hword⟩ := exists_eventually_avoided_word_of_small_collection
    (fun k => projection (sequence k)) words hcard hwords
  exact not_normalities_of_eventually_avoided_projection sequence projection hsurjective
    hlength word hword

end GelfondSarnak.Targets
