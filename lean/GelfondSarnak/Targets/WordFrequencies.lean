import GelfondSarnak.Targets.PowerSaving

/-! # Actual word frequencies of total finite-alphabet sequences

Starts are positive integers. At prime starts the remaining letters are
read at p+j, not at consecutive primes. The whole sequence is total;
finite changes of its initial values affect only finitely many starts.
-/

set_option autoImplicit false
noncomputable section
open Classical Filter
open scoped BigOperators Topology

namespace GelfondSarnak.Targets

/-- Count a predicate on the unchanged positive initial interval. -/
def positivePredicateCount (predicate : ℕ → Prop) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter predicate).card

/-- Paper: def:words, b:def-words.
The actual occurrences of a word in a total sequence, with optional
restriction of its starting index to primes. -/
def wordCount {alphabet : Type*} (sequence : ℕ → alphabet)
    {length : ℕ} (word : Fin length → alphabet) (N : ℕ) (primeStarts : Bool) : ℕ :=
  positivePredicateCount (fun n =>
    (primeStarts = true → Nat.Prime n) ∧ ∀ j, sequence (n + j.val) = word j) N

/-- The original number of possible starting indices. -/
def wordSamplingCount (N : ℕ) (primeStarts : Bool) : ℕ :=
  if primeStarts then primeCount N else N

/-- The actual word count divided by the original number of starts. -/
def wordFrequency {alphabet : Type*} (sequence : ℕ → alphabet)
    {length : ℕ} (word : Fin length → alphabet) (N : ℕ) (primeStarts : Bool) : ℝ :=
  (wordCount sequence word N primeStarts : ℝ) / wordSamplingCount N primeStarts

/-- The uniform density of one specified finite word. -/
def uniformWordDensity (alphabet : Type*) [Fintype alphabet] (length : ℕ) : ℝ :=
  ((Fintype.card alphabet : ℝ) ^ length)⁻¹

/-- Paper: def:words, b:def-words.
Every fixed positive-length word has its uniform integer-start frequency. -/
def WordNormal {alphabet : Type*} [Fintype alphabet]
    (sequence : ℕ → alphabet) : Prop :=
  ∀ length : ℕ, 1 ≤ length → ∀ word : Fin length → alphabet,
    Tendsto (fun N => wordFrequency sequence word N false) atTop
      (𝓝 (uniformWordDensity alphabet length))

/-- Paper: def:words, b:def-words.
Every fixed positive-length word has its uniform prime-start frequency. -/
def PrimeWordNormal {alphabet : Type*} [Fintype alphabet]
    (sequence : ℕ → alphabet) : Prop :=
  ∀ length : ℕ, 1 ≤ length → ∀ word : Fin length → alphabet,
    Tendsto (fun N => wordFrequency sequence word N true) atTop
      (𝓝 (uniformWordDensity alphabet length))

/-- Paper: def:words, omission of initial negative arguments, b:def-words. Predicates
agreeing after one fixed start have counts differing by at most that start, uniformly in the
cutoff. -/
theorem positivePredicateCount_sub_le_of_agree_from
    (first second : ℕ → Prop) (start : ℕ)
    (hagree : ∀ n, start ≤ n → (first n ↔ second n)) (N : ℕ) :
    |(positivePredicateCount first N : ℝ) - positivePredicateCount second N| ≤ start := by
  classical
  have hforward (P Q : ℕ → Prop)
      (himp : ∀ n, start ≤ n → P n → Q n) :
      positivePredicateCount P N ≤ positivePredicateCount Q N + start := by
    have hsubset : (Finset.Icc 1 N).filter P ⊆
        (Finset.Icc 1 N).filter Q ∪ Finset.range start := by
      intro n hn
      obtain ⟨hnrange, hnP⟩ := Finset.mem_filter.mp hn
      by_cases hs : start ≤ n
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnrange, himp n hs hnP⟩)
      · exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
    exact (Finset.card_le_card hsubset).trans
      (by simpa only [positivePredicateCount, Finset.card_range] using
        Finset.card_union_le ((Finset.Icc 1 N).filter Q) (Finset.range start))
  have hfirst : (positivePredicateCount first N : ℝ) ≤
      positivePredicateCount second N + start := by
    exact_mod_cast hforward first second (fun n hn => (hagree n hn).mp)
  have hsecond : (positivePredicateCount second N : ℝ) ≤
      positivePredicateCount first N + start := by
    exact_mod_cast hforward second first (fun n hn => (hagree n hn).mpr)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Paper: def:words, b:def-words.
Changing only an initial segment of a total sequence changes each actual
word count by at most the length of that segment, also at prime starts. -/
theorem wordCount_sub_le_of_agree_from {alphabet : Type*}
    (first second : ℕ → alphabet) (start : ℕ)
    (hagree : ∀ n, start ≤ n → first n = second n)
    {length : ℕ} (word : Fin length → alphabet) (N : ℕ) (primeStarts : Bool) :
    |(wordCount first word N primeStarts : ℝ) - wordCount second word N primeStarts| ≤
      start := by
  apply positivePredicateCount_sub_le_of_agree_from _ _ start _ N
  intro n hn
  apply and_congr Iff.rfl
  constructor
  · intro h j
    exact (hagree (n + j.val) (by omega)).symm.trans (h j)
  · intro h j
    exact (hagree (n + j.val) (by omega)).trans (h j)

/-- Paper: def:words, b:def-words.
An alphabet equivalence preserves the exact count after transporting
all letters of the prescribed word. -/
theorem wordCount_equiv {firstAlphabet secondAlphabet : Type*}
    (equivalence : firstAlphabet ≃ secondAlphabet) (sequence : ℕ → firstAlphabet)
    {length : ℕ} (word : Fin length → secondAlphabet) (N : ℕ) (primeStarts : Bool) :
    wordCount (fun n => equivalence (sequence n)) word N primeStarts =
      wordCount sequence (fun j => equivalence.symm (word j)) N primeStarts := by
  unfold wordCount positivePredicateCount
  apply congrArg Finset.card
  ext n
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hn, hp, h⟩
    refine ⟨hn, hp, fun j => ?_⟩
    simpa only [Equiv.symm_apply_apply] using congrArg equivalence.symm (h j)
  · rintro ⟨hn, hp, h⟩
    refine ⟨hn, hp, fun j => ?_⟩
    simpa only [Equiv.apply_symm_apply] using congrArg equivalence (h j)

/-- Paper: def:words, b:def-words.
Integer-start normality is invariant under a relabelling of the alphabet. -/
theorem WordNormal.map_equiv {firstAlphabet secondAlphabet : Type*}
    [Fintype firstAlphabet] [Fintype secondAlphabet]
    {sequence : ℕ → firstAlphabet} (h : WordNormal sequence)
    (equivalence : firstAlphabet ≃ secondAlphabet) :
    WordNormal (fun n => equivalence (sequence n)) := by
  intro length hlength word
  simpa only [wordFrequency, wordCount_equiv equivalence, uniformWordDensity,
    Fintype.card_congr equivalence] using
    h length hlength (fun j => equivalence.symm (word j))

/-- Paper: def:words, b:def-words.
Prime-start normality is invariant under a relabelling of the alphabet. -/
theorem PrimeWordNormal.map_equiv {firstAlphabet secondAlphabet : Type*}
    [Fintype firstAlphabet] [Fintype secondAlphabet]
    {sequence : ℕ → firstAlphabet} (h : PrimeWordNormal sequence)
    (equivalence : firstAlphabet ≃ secondAlphabet) :
    PrimeWordNormal (fun n => equivalence (sequence n)) := by
  intro length hlength word
  simpa only [wordFrequency, wordCount_equiv equivalence, uniformWordDensity,
    Fintype.card_congr equivalence] using
    h length hlength (fun j => equivalence.symm (word j))

end GelfondSarnak.Targets
