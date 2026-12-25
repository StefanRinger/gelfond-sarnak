module

public import GelfondSarnak.Local.UpperPopulationElimination
public import GelfondSarnak.Local.UpperActiveSlope
public import GelfondSarnak.Local.UpperAllocation

@[expose] public section

/-! # Actual derivative-slope laws for the complete original upper population -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local

/-- The proved affine form at one copied original integer origin. -/
def UpperPolynomialAffineAt (P : Polynomial ℝ) (M : ℝ) (origin D : ℤ)
    (degree L Q : ℕ) : Prop :=
  ∃ g : Polynomial ℝ, g.natDegree ≤ degree ∧
    (∀ y : ℤ, |(y : ℝ)| ≤ 3 * L → ∃ m : ℤ,
      P.eval ((origin + D * y : ℤ) : ℝ) / M = P.eval (origin : ℝ) / M +
        ((D : ℝ) * P.derivative.eval (origin : ℝ) / M) * (y : ℝ) + g.eval (y : ℝ) + m) ∧
    ∀ y : ℝ, |y| ≤ 3 * L → |g.eval y| ≤ 1 / (Q : ℝ) ^ 10

/-- Every original ordinary direction uses its actual copied derivative slope; unused directions use
the zero-slope original law. -/
def upperPopulationLawFamily {κ ι : Type*} {vars degree B Q : ℕ}
    (assigned : Finset (ι × κ)) (a : ℕ) (state : UpperLinearState (Fin vars)) (current : Fin vars)
    (copies : ι → UpperCopy) (P : κ → Polynomial ℝ) (hP : ∀ j, (P j).natDegree ≤ degree) (M : κ → ℝ)
    (hB : 0 < B) (hQ : 4 ≤ Q) (U : ℝ) (hU : 1 ≤ U) : Fin a → FiniteLaw (Fin B) :=
  allocatedUpperFamily assigned a
    (fun pair _ => selectedUpperLaw hB hQ U hU
      (upperPrefixSlope state current (copies pair.1) (P pair.2) (M pair.2))
      (upperPrefixSlope_degree state current (copies pair.1) (P pair.2) (hP pair.2) (M pair.2)))
    (selectedUpperLaw (vars := vars) (s := degree) hB hQ U hU 0 (by simp))

/-- Paper: b:sp-iteration. Each allocated actual factor uses its exact original copied derivative
law. -/
theorem upperPopulationLawFamily_assigned {κ ι : Type*} {vars degree B Q a : ℕ}
    (assigned : Finset (ι × κ)) (ha : 0 < a) (hcard : assigned.card ≤ a)
    (state : UpperLinearState (Fin vars)) (current : Fin vars)
    (copies : ι → UpperCopy) (P : κ → Polynomial ℝ) (hP : ∀ j, (P j).natDegree ≤ degree) (M : κ → ℝ)
    (hB : 0 < B) (hQ : 4 ≤ Q) (U : ℝ) (hU : 1 ≤ U)
    (pair : ι × κ) (hp : pair ∈ assigned) :
    upperPopulationLawFamily assigned a state current copies P hP M hB hQ U hU
      (allocatedUpperDirection assigned ha hcard pair) =
        selectedUpperLaw hB hQ U hU
          (upperPrefixSlope state current (copies pair.1) (P pair.2) (M pair.2))
          (upperPrefixSlope_degree state current (copies pair.1) (P pair.2) (hP pair.2) (M pair.2)) :=
  allocatedUpperFamily_assigned assigned ha hcard _ _ pair hp

end GelfondSarnak.Local
