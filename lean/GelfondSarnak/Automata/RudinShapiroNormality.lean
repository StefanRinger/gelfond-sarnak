import GelfondSarnak.Automata.WordFrequencyLimits
import GelfondSarnak.Automata.RudinShapiroParity
import GelfondSarnak.Automata.RudinShapiroLaw
import GelfondSarnak.Automata.ProofInputs
import GelfondSarnak.Automata.AutomaticComparisonSequence
import GelfondSarnak.Automata.ComparisonCellFamily

/-!
# The original Rudin--Shapiro word conclusions from actual comparison

The sequence is literally the parity of overlapping eleven occurrences in the canonical binary
digits. Its complete uniform-law certificate is proved by the finite four-state machine. The
hypothesis is the automatic comparison; the theorem without this hypothesis is in
`AutomataComparison/PowerCorollaries.lean`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata.RudinShapiro

noncomputable section
open Classical Filter Targets
open scoped BigOperators Topology

/-- The actual parity word count at integer or prime starts. -/
def wordCount (input : AdmissibleInput) {length : ℕ} (word : Fin length → Bool)
    (N : ℕ) (primeStarts : Bool) : ℕ :=
  ((Finset.Icc 1 N).filter fun n =>
    (primeStarts = true → Nat.Prime n) ∧ automaticWordDefined input length n ∧
      ∀ j : Fin length, parity (Int.floor (input.eval ((n + j.val : ℕ) : ℝ))).toNat = word j).card

/-- The unchanged original comparison sequence for the actual parity word. -/
def wordComparisonSequence (input : AdmissibleInput) {length : ℕ} (word : Fin length → Bool) : ℕ → ℂ :=
  automaticWordComparisonSequence resetFrame (by decide : 2 ≤ 2) input output word

/-- Paper: b:rudin-shapiro. The original overlapping-
eleven parity word count is exactly the certified automaton word count. -/
theorem wordCount_eq_automaticWordCount (input : AdmissibleInput) {length : ℕ}
    (word : Fin length → Bool) (N : ℕ) (primeStarts : Bool) :
    wordCount input word N primeStarts =
      automaticWordCount (M := machine) (by decide : 2 ≤ 2) input output word N primeStarts := by
  unfold wordCount automaticWordCount automaticWordMatches
  simp only [natural_output_eq_parity]

/-- Paper: b:rudin-shapiro. The actual padded laws meet
the positive word theorem with no exceptional inputs and no test input. -/
theorem paddedWordLaw_uniform (hq : 2 ≤ 2) (word : List (Fin 2)) (letter : Bool) :
    (resetFrame.paddedWordLaw hq ⟨0, by omega⟩ output word).mass letter =
      (Fintype.card Bool : ℝ)⁻¹ := by
  have hzero : (⟨0, by omega⟩ : Fin 2) = 0 := by decide
  rw [hzero, paddedWordLaw_eq_fair]
  norm_num [fairLaw]

/-- Paper: b:rudin-shapiro, b:automatic-normality. The actual
Rudin--Shapiro parity sequence has both original word-count power
formulas under precisely its actual automatic comparison. All constants
are chosen before the scale and the prescribed binary word. The open
global comparison preparation is not discharged by this corollary. -/
theorem word_power_saving_of_comparison (input : AdmissibleInput) (length twistDegree : ℕ)
    (comparison : ∀ word : Fin length → Bool,
      AutomaticComparisonConclusion (wordComparisonSequence input word) twistDegree) :
    ∃ eta C : ℝ, ∃ threshold : ℕ, 0 < eta ∧ 0 < C ∧ 2 ≤ threshold ∧
      ∀ N : ℕ, threshold ≤ N → ∀ word : Fin length → Bool,
        |(wordCount input word N false : ℝ) - (N : ℝ) * ((2 : ℝ) ^ length)⁻¹| ≤
          C * (N : ℝ) ^ (1 - eta) ∧
        |(wordCount input word N true : ℝ) - (primeCount N : ℝ) * ((2 : ℝ) ^ length)⁻¹| ≤
          C * (N : ℝ) ^ (1 - eta) / Real.log (N : ℝ) := by
  have h := automaticWord_power_saving_of_uniform_laws resetFrame (by decide : 2 ≤ 2)
    input output (paddedWordLaw_uniform (by decide : 2 ≤ 2)) length twistDegree comparison
  simpa only [wordCount_eq_automaticWordCount, uniformWordDensity, Fintype.card_bool, Nat.cast_ofNat] using h

/-- Paper: b:rudin-shapiro, b:automatic-normality. The original
Rudin--Shapiro sequence has uniform ordinary and prime-start word
frequencies under its actual comparison, at consecutive positions
p,p+1,... rather than consecutive primes. No GRH is used. -/
theorem word_frequencies_of_comparison (input : AdmissibleInput) (length twistDegree : ℕ)
    (comparison : ∀ word : Fin length → Bool,
      AutomaticComparisonConclusion (wordComparisonSequence input word) twistDegree) :
    ∀ word : Fin length → Bool,
      Tendsto (fun N : ℕ => (wordCount input word N false : ℝ) / N)
        atTop (nhds (((2 : ℝ) ^ length)⁻¹)) ∧
      Tendsto (fun N : ℕ => (wordCount input word N true : ℝ) / primeCount N)
        atTop (nhds (((2 : ℝ) ^ length)⁻¹)) := by
  have h := automaticWord_frequencies_of_uniform_laws resetFrame (by decide : 2 ≤ 2)
    input output (paddedWordLaw_uniform (by decide : 2 ≤ 2)) length twistDegree comparison
  simpa only [wordCount_eq_automaticWordCount, uniformWordDensity, Fintype.card_bool, Nat.cast_ofNat] using h

end
end GelfondSarnak.Automata.RudinShapiro

