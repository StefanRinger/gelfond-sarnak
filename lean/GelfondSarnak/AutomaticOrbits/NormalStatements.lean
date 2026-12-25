import GelfondSarnak.AutomaticOrbits.Statements
import GelfondSarnak.Automata.WordFrequencyLimits

/-!
# The normality criterion: intermediate statements and assembly

Paper: `b:automatic-normality` (`appendices/integer-automata.tex`, "Normality criterion").

The statement `AutomaticNormalityStatement` (defined in `AutomaticOrbits/Statements.lean`) is split
into three intermediate statements, each with its own paper reference:

* `NormSufficientStatement`: the positive direction with rates ("When they hold, the counts of
  a word of length `l` are `N m^{−l} + O(N^{1−η_l})` and `π(N) m^{−l} + O(N^{1−η_l}/log N)`").
* `NormNecessaryStatement`: (ii) ⇒ (i) and (iii) ⇒ (i) ("Suppose a required test fails …
  contradicting either asserted uniform word law").
* `NormTestsLettersStatement`: "The unrestricted tests are equivalent to uniform letter
  frequencies in the original sequence on every fixed infinite progression."

The finiteness of the unrestricted condition is
`Automata.ResetFrame.uniformArithmeticTests_iff_finite`.

`automaticNormality_of_parts` assembles the statement from the three parts; the frequency
limits are obtained from the rates by `Automata.integer_frequency_tendsto_of_power_bound` and
`Automata.prime_frequency_tendsto_of_power_bound`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open Classical Filter Topology
open GelfondSarnak.Automata GelfondSarnak.Targets

/-- Paper: `b:automatic-normality`, positive direction with rates ("When they hold, the counts
of a word of length `l` are `N m^{−l} + O(N^{1−η_l})` and `π(N) m^{−l} + O(N^{1−η_l}/log N)` for
some `η_l > 0`"). For one LSD machine with zero-invariant output and any frame: if every
required test law is uniform, then the integer and prime word counts have the uniform main term
with a power saving, for every word length, uniformly in the word, for all `N ≥ 2`. -/
def NormSufficientStatement : Prop :=
  ∀ (q : ℕ) (hq : 2 ≤ q) (S A : Type) [Fintype S] [DecidableEq S] [Fintype A]
    (M : Automaton q S) (F : ResetFrame M) (output : S → A),
    2 ≤ Fintype.card A → (∀ s : S, output (M.step ⟨0, by omega⟩ s) = output s) →
    ∀ input : AdmissibleInput, RequiredTestsUniform F hq input output →
      ∀ l : ℕ, ∃ η C : ℝ, 0 < η ∧ ∀ N : ℕ, 2 ≤ N → ∀ word : Fin l → A,
        |(automaticWordCount (M := M) hq input output word N false : ℝ) -
            (N : ℝ) * uniformWordDensity A l| ≤ C * (N : ℝ) ^ (1 - η) ∧
        |(automaticWordCount (M := M) hq input output word N true : ℝ) -
            (primeCount N : ℝ) * uniformWordDensity A l| ≤
          C * (N : ℝ) ^ (1 - η) / Real.log N

/-- Paper: `b:automatic-normality`, necessity ("Suppose a required test fails. … Summing the
comparison over its finitely many words yields a positive lower proportion at least `γ/4` on the
chosen scales, contradicting either asserted uniform word law."): uniform limiting word
frequencies at integer starts (`primeStarts = false`) or at prime starts (`true`) force every
required test law to be uniform. -/
def NormNecessaryStatement : Prop :=
  ∀ (q : ℕ) (hq : 2 ≤ q) (S A : Type) [Fintype S] [DecidableEq S] [Fintype A]
    (M : Automaton q S) (F : ResetFrame M) (output : S → A),
    2 ≤ Fintype.card A → (∀ s : S, output (M.step ⟨0, by omega⟩ s) = output s) →
    ∀ (input : AdmissibleInput) (primeStarts : Bool),
      AutWordsNormal M hq input output primeStarts → RequiredTestsUniform F hq input output

/-- Paper: `b:automatic-normality` ("The unrestricted tests are equivalent to uniform letter
frequencies in the original sequence on every fixed infinite progression"), for one LSD machine
with zero-invariant output and any frame. -/
def NormTestsLettersStatement : Prop :=
  ∀ (q : ℕ) (hq : 2 ≤ q) (S A : Type) [Fintype S] [DecidableEq S] [Fintype A]
    (M : Automaton q S) (F : ResetFrame M) (output : S → A),
    (∀ s : S, output (M.step ⟨0, by omega⟩ s) = output s) →
    (F.UniformArithmeticTests hq output ↔ UniformProgressionLetters M hq output)

/-- Paper: `b:automatic-normality`. The rates of `NormSufficientStatement` give the uniform
limiting word frequencies at integer and at prime starts. -/
theorem autWordsNormal_of_rates {q : ℕ} (hq : 2 ≤ q) {S A : Type} [Fintype S] [DecidableEq S]
    [Fintype A] (M : Automaton q S) (input : AdmissibleInput) (output : S → A)
    (hrates : ∀ l : ℕ, ∃ η C : ℝ, 0 < η ∧ ∀ N : ℕ, 2 ≤ N → ∀ word : Fin l → A,
        |(automaticWordCount (M := M) hq input output word N false : ℝ) -
            (N : ℝ) * uniformWordDensity A l| ≤ C * (N : ℝ) ^ (1 - η) ∧
        |(automaticWordCount (M := M) hq input output word N true : ℝ) -
            (primeCount N : ℝ) * uniformWordDensity A l| ≤
          C * (N : ℝ) ^ (1 - η) / Real.log N)
    (primeStarts : Bool) : AutWordsNormal M hq input output primeStarts := by
  intro l word
  obtain ⟨η, C, hη, hbound⟩ := hrates l
  cases primeStarts
  · simp only [Bool.false_eq_true, ite_false]
    apply integer_frequency_tendsto_of_power_bound _ _ η C hη
    filter_upwards [eventually_ge_atTop 2] with N hN
    exact (hbound N hN word).1
  · simp only [ite_true]
    apply prime_frequency_tendsto_of_power_bound _ _ η (max C 1) hη (by positivity)
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    refine (hbound N hN word).2.trans ?_
    apply div_le_div_of_nonneg_right _ hlog.le
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- Paper: `b:automatic-normality`, assembled from the three parts and the
finiteness `Automata.ResetFrame.uniformArithmeticTests_iff_finite`. -/
theorem automaticNormality_of_parts (hS : NormSufficientStatement) (hN : NormNecessaryStatement)
    (hT : NormTestsLettersStatement) : AutomaticNormalityStatement := by
  intro q hq S A _ _ _ M F output hcard _hreach hzero input
  have hrates := hS q hq S A M F output hcard hzero input
  refine ⟨⟨fun h => autWordsNormal_of_rates hq M input output (hrates h) false,
      hN q hq S A M F output hcard hzero input false⟩,
    ⟨fun h => autWordsNormal_of_rates hq M input output (hrates h) true,
      hN q hq S A M F output hcard hzero input true⟩,
    hrates, hT q hq S A M F output hzero, F.uniformArithmeticTests_iff_finite hq output⟩

end GelfondSarnak.AutomaticOrbits
