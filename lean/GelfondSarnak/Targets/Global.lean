module

public import GelfondSarnak.Targets.Common

@[expose] public section

/-!
# The global exponential-sum targets

The frequency-sensitive exponential gain is kept explicitly. A logarithmic
factor is omitted for the unit weight before any specialization of the
frequencies. The polynomial coefficient version has its own quantifier order.
-/

set_option autoImplicit false

open scoped BigOperators

namespace GelfondSarnak
namespace Targets

noncomputable section

/-- Fixed structural data in the global theorem. -/
structure GlobalData where
  bases : DistinctBases
  positionCount : Fin bases.count → ℕ
  positionCount_pos : ∀ i, 1 ≤ positionCount i
  twistDegree : ℕ
  twistDegree_pos : 1 ≤ twistDegree

/-- Position labels are finite and depend on the base. -/
abbrev GlobalPosition (data : GlobalData) :=
  (i : Fin data.bases.count) → Fin (data.positionCount i) → ℕ

/-- One real digital frequency for every position label. -/
abbrev GlobalFrequency (data : GlobalData) :=
  (i : Fin data.bases.count) → Fin (data.positionCount i) → ℝ

/-- The maximum distance from the inactive scalar frequencies. Its indexing
set is finite and nonempty by `GlobalData.positionCount_pos`. -/
def globalDefect (data : GlobalData) (frequency : GlobalFrequency data) : ℝ :=
  sSup (Set.range fun label : (Σ i : Fin data.bases.count,
      Fin (data.positionCount i)) =>
    circleNorm (((data.bases.base label.1 : ℝ) - 1) * frequency label.1 label.2))

/-- The polynomially growing position restriction in the digital estimate. -/
def GlobalPosition.admissible (data : GlobalData) (positions : GlobalPosition data)
    (N : ℕ) (epsilon : ℝ) : Prop :=
  (∀ i, Function.Injective (positions i)) ∧
  ∀ (i : Fin data.bases.count) (j : Fin (data.positionCount i)),
    (positions i j : ℝ) ≤ Real.rpow (N : ℝ) epsilon

/-- The exact zero extension prescribed in master:B. -/
def globalPhase (data : GlobalData) (input : ℝ → ℝ)
    (positions : GlobalPosition data) (frequency : GlobalFrequency data)
    (twist : Polynomial ℝ) (n : ℕ) : ℂ := by
  classical
  exact if ∀ (i : Fin data.bases.count) (j : Fin (data.positionCount i)),
      nonnegativeArgument input (n + positions i j) then
    e (twist.eval (n : ℝ) + ∑ i : Fin data.bases.count,
      ∑ j : Fin (data.positionCount i), frequency i j *
        (floorDigitSum (data.bases.base i) input (n + positions i j) : ℝ))
  else 0

/-- An arithmetic progression sum, with its interval cutoff retained. -/
def globalWeightedSum (data : GlobalData) (input : ℝ → ℝ)
    (positions : GlobalPosition data) (frequency : GlobalFrequency data)
    (twist : Polynomial ℝ) (cut : ProgressionCut) (weight : ArithmeticWeight)
    (N : ℕ) : ℂ :=
  ∑ n ∈ cut.indices N, (weight.value n : ℂ) *
    globalPhase data input positions frequency twist n

/-- The logarithmic loss for the weighted estimates, and no loss for `unit`. -/
def globalLogLoss (weight : ArithmeticWeight) (C₁ : ℝ) (N : ℕ) : ℝ :=
  if weight = .unit then 1 else Real.rpow (Real.log (2 * (N : ℝ))) C₁

/-- One instance of the inequality, before choosing its uniform constants. -/
def GlobalEstimate (data : GlobalData) (input : ℝ → ℝ)
    (epsilon c C₀ C₁ : ℝ) (N : ℕ) : Prop :=
  ∀ (positions : GlobalPosition data),
    GlobalPosition.admissible data positions N epsilon →
    ∀ (frequency : GlobalFrequency data) (twist : Polynomial ℝ),
      twist.natDegree ≤ data.twistDegree →
      ∀ (cut : ProgressionCut) (weight : ArithmeticWeight),
        ‖globalWeightedSum data input positions frequency twist cut weight N‖ ≤
          C₀ * (N : ℝ) * globalLogLoss weight C₁ N *
            Real.exp (-c * (globalDefect data frequency) ^ 2 * Real.log (N : ℝ))

/-- Paper: b:digital-estimate, global:uniform. All constants precede positions, frequencies,
progression moduli, interval endpoints, arithmetic weights, and every coefficient of the twist.
Proved in `MainTheorems/Main.lean` as `digitalEstimateTheorem`. -/
def GlobalConclusion (data : GlobalData) (input : AdmissibleInput) : Prop :=
  ∃ (epsilon c C₀ C₁ : ℝ) (N₀ : ℕ),
    0 < epsilon ∧ 0 < c ∧ 0 < C₀ ∧ 0 ≤ C₁ ∧ 2 ≤ N₀ ∧
    ∀ N : ℕ, N₀ ≤ N →
      GlobalEstimate data input.eval epsilon c C₀ C₁ N

/-- The full coefficient restrictions in the scale-dependent polynomial case. -/
def CoefficientBounds (degree : ℕ) (leadingLower coefficientPower epsilon : ℝ)
    (N : ℕ) (polynomial : Polynomial ℝ) : Prop :=
  polynomial.natDegree = degree ∧
  leadingLower ≤ polynomial.leadingCoeff ∧
  polynomial.leadingCoeff ≤ Real.rpow (N : ℝ) epsilon ∧
  ∀ k : ℕ, k < degree →
    |polynomial.coeff k| ≤ Real.rpow (N : ℝ) coefficientPower

/-- Paper: b:digital-estimate, b:glob-coefficient-uniformity.
The same constants work for every admissible scale-dependent polynomial,
including polynomials with negative values on a long initial interval. Proved in
`MainTheorems/Main.lean` as `digitalEstimateTheorem_coefficientUniform`. -/
def CoefficientUniformConclusion (data : GlobalData) (degree : ℕ)
    (leadingLower coefficientPower : ℝ) : Prop :=
  ∃ (epsilon c C₀ C₁ : ℝ) (N₀ : ℕ),
    0 < epsilon ∧ 0 < c ∧ 0 < C₀ ∧ 0 ≤ C₁ ∧ 2 ≤ N₀ ∧
    ∀ N : ℕ, N₀ ≤ N → ∀ polynomial : Polynomial ℝ,
      CoefficientBounds degree leadingLower coefficientPower epsilon N polynomial →
      GlobalEstimate data polynomial.eval epsilon c C₀ C₁ N

end
end Targets
end GelfondSarnak
