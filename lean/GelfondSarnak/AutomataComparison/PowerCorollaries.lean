import GelfondSarnak.AutomataComparison.PowerComparison
import GelfondSarnak.AutomataComparison.PolynomialComparison
import GelfondSarnak.Automata.AutomaticProgressions
import GelfondSarnak.Automata.TwoEndsCoefficients
import GelfondSarnak.Automata.ProgressionIntervalFibres
import GelfondSarnak.Arithmetic.Convolution
import GelfondSarnak.Automata.LowResetWords
import GelfondSarnak.Automata.ResetProbability
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import GelfondSarnak.Automata.PolynomialFibres
import GelfondSarnak.Automata.PolynomialDerivativeCount
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import GelfondSarnak.Automata.HighPrefixDigits
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import GelfondSarnak.Automata.PolynomialMonotonicity
import GelfondSarnak.Automata.PolynomialLeadingApproximation
import Mathlib.Data.Nat.Log
import GelfondSarnak.Automata.PeriodicDensity
import GelfondSarnak.Automata.PrefixLimits
import Mathlib.Data.Set.Finite.Range
import GelfondSarnak.Automata.ComparisonPrefixLimits
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import GelfondSarnak.Automata.RudinShapiroNormality

/-! # Unconditional nonintegral-power and all-inputs automatic corollaries

Specializes `power_automaticComparisonConclusion` and
`allInputs_automaticComparisonConclusion` to Rudin--Shapiro word power saving
and uniform ordinary/prime-start word frequencies along nonintegral real powers
and along all admissible inputs (`b:rudin-shapiro`, `b:automatic-normality`). GRH is not used. -/

set_option autoImplicit false

namespace GelfondSarnak.AutomataComparison

noncomputable section
open Classical Filter Targets Automata
open scoped BigOperators Topology

private theorem allInputs_rudinShapiro_word_comparison
    (input : AdmissibleInput) (length : ℕ) (word : Fin length → Bool) :
    AutomaticComparisonConclusion
      (RudinShapiro.wordComparisonSequence input word) 0 := by
  have hzero : ∀ (j : Fin length) (state : RudinShapiro.State),
      letterIndicator RudinShapiro.output (word j)
        (RudinShapiro.machine.step ⟨0, by omega⟩ state) =
      letterIndicator RudinShapiro.output (word j) state := by
    intro j state
    have hz : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
    unfold letterIndicator
    rw [hz, RudinShapiro.output_zero_invariant]
  exact allInputs_automaticComparisonConclusion
    (S := fun _ : Fin length => RudinShapiro.State)
    (fun _ => RudinShapiro.resetFrame)
    (by decide : 2 ≤ 2) input
    (fun j => j.val) (fun _ _ h => Fin.ext h)
    (fun j => letterIndicator RudinShapiro.output (word j))
    (fun j state => norm_letterIndicator_le_one RudinShapiro.output (word j) state)
    hzero 0

/-- Paper: `b:rudin-shapiro`, `b:automatic-normality`.
Unconditional power-saving word counts (both integer starts and prime starts)
for the Rudin--Shapiro sequence evaluated along any nonintegral real power
`x ↦ scale * x ^ c` (`0 < scale`, `1 < c`, `c ∉ ℤ`). GRH is not used. -/
theorem power_rudinShapiro_word_power_saving
    {scale c : ℝ} (hscale : 0 < scale) (hc : 1 < c)
    (hnonint : ∀ z : ℤ, c ≠ (z : ℝ)) (length : ℕ) :
    ∃ eta C : ℝ, ∃ threshold : ℕ, 0 < eta ∧ 0 < C ∧ 2 ≤ threshold ∧
      ∀ N : ℕ, threshold ≤ N → ∀ word : Fin length → Bool,
        |(RudinShapiro.wordCount (.power scale c hscale hc hnonint) word N false : ℝ) -
            (N : ℝ) * ((2 : ℝ) ^ length)⁻¹| ≤
          C * (N : ℝ) ^ (1 - eta) ∧
        |(RudinShapiro.wordCount (.power scale c hscale hc hnonint) word N true : ℝ) -
            (primeCount N : ℝ) * ((2 : ℝ) ^ length)⁻¹| ≤
          C * (N : ℝ) ^ (1 - eta) / Real.log (N : ℝ) :=
  RudinShapiro.word_power_saving_of_comparison (.power scale c hscale hc hnonint) length 0
    (allInputs_rudinShapiro_word_comparison (.power scale c hscale hc hnonint) length)

/-- Paper: `b:rudin-shapiro`, `b:automatic-normality`.
Unconditional uniform ordinary and prime-start word frequencies for the
Rudin--Shapiro sequence along any nonintegral real power `x ↦ scale * x ^ c`. GRH is not used. -/
theorem power_rudinShapiro_word_frequencies
    {scale c : ℝ} (hscale : 0 < scale) (hc : 1 < c)
    (hnonint : ∀ z : ℤ, c ≠ (z : ℝ)) (length : ℕ) :
    ∀ word : Fin length → Bool,
      Tendsto (fun N : ℕ =>
          (RudinShapiro.wordCount (.power scale c hscale hc hnonint) word N false : ℝ) / N)
        atTop (nhds (((2 : ℝ) ^ length)⁻¹)) ∧
      Tendsto (fun N : ℕ =>
          (RudinShapiro.wordCount (.power scale c hscale hc hnonint) word N true : ℝ) / primeCount N)
        atTop (nhds (((2 : ℝ) ^ length)⁻¹)) :=
  RudinShapiro.word_frequencies_of_comparison (.power scale c hscale hc hnonint) length 0
    (allInputs_rudinShapiro_word_comparison (.power scale c hscale hc hnonint) length)

/-- Paper: `b:rudin-shapiro`, `b:automatic-normality`.
Unified unconditional power-saving word counts (both integer starts and prime
starts) for the Rudin--Shapiro sequence along any admissible input (nonlinear
real polynomials and nonintegral real powers). -/
theorem allInputs_rudinShapiro_word_power_saving
    (input : AdmissibleInput) (length : ℕ) :
    ∃ eta C : ℝ, ∃ threshold : ℕ, 0 < eta ∧ 0 < C ∧ 2 ≤ threshold ∧
      ∀ N : ℕ, threshold ≤ N → ∀ word : Fin length → Bool,
        |(RudinShapiro.wordCount input word N false : ℝ) -
            (N : ℝ) * ((2 : ℝ) ^ length)⁻¹| ≤
          C * (N : ℝ) ^ (1 - eta) ∧
        |(RudinShapiro.wordCount input word N true : ℝ) -
            (primeCount N : ℝ) * ((2 : ℝ) ^ length)⁻¹| ≤
          C * (N : ℝ) ^ (1 - eta) / Real.log (N : ℝ) :=
  RudinShapiro.word_power_saving_of_comparison input length 0
    (allInputs_rudinShapiro_word_comparison input length)

/-- Paper: `b:rudin-shapiro`, `b:automatic-normality`.
Unified unconditional uniform ordinary and prime-start word frequencies for the
Rudin--Shapiro sequence along any admissible input (nonlinear real polynomials
and nonintegral real powers). -/
theorem allInputs_rudinShapiro_word_frequencies
    (input : AdmissibleInput) (length : ℕ) :
    ∀ word : Fin length → Bool,
      Tendsto (fun N : ℕ =>
          (RudinShapiro.wordCount input word N false : ℝ) / N)
        atTop (nhds (((2 : ℝ) ^ length)⁻¹)) ∧
      Tendsto (fun N : ℕ =>
          (RudinShapiro.wordCount input word N true : ℝ) / primeCount N)
        atTop (nhds (((2 : ℝ) ^ length)⁻¹)) :=
  RudinShapiro.word_frequencies_of_comparison input length 0
    (allInputs_rudinShapiro_word_comparison input length)

end
end GelfondSarnak.AutomataComparison
