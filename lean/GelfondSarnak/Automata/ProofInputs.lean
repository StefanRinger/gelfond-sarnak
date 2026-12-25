import GelfondSarnak.GRH.Exponents
import GelfondSarnak.Targets.WindowTransfer

/-!
# Statements for the GRH estimates and the automatic comparison

This file defines propositions which occur as hypotheses in the intermediate theorems of `GRH/` and
`Automata/`. None of them is an axiom. The minor-arc estimates are proved as
`GRH.higherPolynomialMinorArcInput` in `GRH/PolynomialHigherMinorArcs.lean`, the preparation of the
automatic comparison as `allInputs_automaticComparisonPreparation` in
`AutomataComparison/PowerComparison.lean`. The GRH section has its own namespace.
-/

set_option autoImplicit false

namespace GelfondSarnak.GRH.ProofInputs

open LambertDigits.PrimeInputs.Transcendence

open scoped BigOperators

/-- Paper: a:linear-minor and a:classical-prime-minor-leading. The local minor-arc estimate. Only a
genuinely minor leading coefficient is covered, on one interval inside `[X,2X)`, with the paper's
logarithmic loss and degree-dependent saving. The statement neither assumes GRH nor contains the
full polynomial-twist conclusion. At degree one the printed `1/32` saving is weakened to
`polynomialMinorExponent 1 = 1/128`; for higher degrees the printed saving is retained exactly. -/
def PolynomialMinorArcEstimate (degree : ℕ) : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∃ logPower : ℕ,
      ∀ X : ℕ, 3 ≤ X → ∀ R : ℝ, 2 ≤ R →
        ∀ polynomial : Polynomial ℝ, polynomial.natDegree ≤ degree →
          (∀ (numerator : ℤ) (modulus : ℕ), 1 ≤ modulus → (modulus : ℝ) ≤ R →
            R < |polynomial.coeff degree - (numerator : ℝ) / (modulus : ℝ)| *
              (X : ℝ) ^ degree) →
          ∀ lower upper : ℕ, X ≤ lower → upper < 2 * X →
            ∀ weight : GelfondSarnak.Targets.ArithmeticWeight, IsSignedWeight weight →
              ‖∑ n ∈ Finset.Icc lower upper, (weight.value n : ℂ) *
                e (polynomial.eval (n : ℝ))‖ ≤
                C * (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ logPower *
                  R ^ (-polynomialMinorExponent degree)

/-- Paper: a:polynomial-twist. The local minor-arc estimate in all degrees. Each
degree-induction step uses only its own `PolynomialMinorArcEstimate`. -/
def PolynomialMinorArcInput : Prop :=
  ∀ degree : ℕ, 1 ≤ degree → PolynomialMinorArcEstimate degree

/-- Paper: a:classical-prime-minor-leading. The local minor-arc estimate in degrees at least
two; proved as `GRH.higherPolynomialMinorArcInput` in `GRH/PolynomialHigherMinorArcs.lean`.
The degree-one estimate is `GRH.polynomialMinorArcEstimate_one` in
`GRH/LinearPolynomialTwist.lean`. -/
def HigherPolynomialMinorArcInput : Prop :=
  ∀ degree : ℕ, 2 ≤ degree → PolynomialMinorArcEstimate degree

end GelfondSarnak.GRH.ProofInputs

namespace GelfondSarnak.Automata.ProofInputs

/-- Paper: b:aut-comparison, window:substitution. The structural preparation of the
automatic comparison: there are one- and two-group configurations with positive data
measures, all four local tests, exact cell expansions and the translation errors. The
proposition does not contain a local mean, a Type-I/II bound or the final arithmetic
comparison. For the automatic comparison sequence it is proved as
`allInputs_automaticComparisonPreparation` in `AutomataComparison/PowerComparison.lean`. -/
def AutomaticComparisonPreparation (input : GelfondSarnak.Targets.AdmissibleInput)
    (q : ℕ) (positions : Finset ℕ) (twistDegree familyCount : ℕ)
    (family : GelfondSarnak.Targets.WindowCellFamily familyCount)
    (sequence : ℕ → ℂ) : Prop :=
  ∃ templateCount : ℕ,
    ∃ templates : Fin templateCount →
      GelfondSarnak.Targets.WindowTemplate q input positions twistDegree,
      ∃ parameters : GelfondSarnak.Targets.WindowTransferParameters,
        GelfondSarnak.Targets.WindowPreparation templates family parameters (fun _ n => sequence n)

end GelfondSarnak.Automata.ProofInputs
