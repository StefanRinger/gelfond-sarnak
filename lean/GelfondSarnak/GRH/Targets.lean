import GelfondSarnak.Targets.Common
import GelfondSarnak.PrimeInputs.GRHStatement

/-!
# The estimates which follow from Dirichlet GRH

The proposition `GRHDirichlet` is defined in `LambertDigits`. The definitions below are the
statements; they are proved from GRH in the other files of this directory
(`progressionEstimate_of_GRH`, `grh_polynomialTwistEstimate_all_degrees`). All constants precede the
scale, modulus, residue, interval, and polynomial coefficients. An integer interval
`Icc lower upper` also allows the empty interval.
-/

set_option autoImplicit false

open scoped BigOperators

namespace GelfondSarnak.GRH

noncomputable section

/-- Paper: a:grh-progression. The fixed saving in the progression lemma. -/
def progressionExponent : ℝ := 1 / 20000

/-- The two signed weights in Paper: a:polynomial-twist. -/
def IsSignedWeight (weight : Targets.ArithmeticWeight) : Prop :=
  weight = .moebius ∨ weight = .liouville

/-- The three weights in Paper: a:grh-progression. -/
def IsProgressionWeight (weight : Targets.ArithmeticWeight) : Prop :=
  IsSignedWeight weight ∨ weight = .vonMangoldt

/-- The actual sum in a residue class, retaining both interval endpoints. -/
def progressionSum (weight : Targets.ArithmeticWeight) (lower upper modulus : ℕ)
    (residue : ZMod modulus) : ℂ := by
  classical
  exact ∑ n ∈ (Finset.Icc lower upper).filter
    (fun n : ℕ => (n : ZMod modulus) = residue), (weight.value n : ℂ)

/-- The von Mangoldt main term uses the number of integers in the whole
interval, not the number in the selected residue class. -/
def progressionMainTerm (weight : Targets.ArithmeticWeight)
    (lower upper modulus : ℕ) (residue : ZMod modulus) : ℂ := by
  classical
  exact if weight = .vonMangoldt ∧ IsUnit residue then
    ((Finset.Icc lower upper).card : ℂ) / (Nat.totient modulus : ℂ) else 0

/-- Paper: a:grh-progression; source z1:GRH.
This is the full target, including nonunit classes and all real upper
scales. It is not an asserted proof. -/
def ProgressionEstimate : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ X : ℝ, 2 ≤ X → ∀ modulus : ℕ, 1 ≤ modulus →
      (modulus : ℝ) ≤ X ^ progressionExponent →
      ∀ (residue : ZMod modulus) (lower upper : ℕ),
        1 ≤ lower → (upper : ℝ) ≤ X →
        ∀ weight : Targets.ArithmeticWeight, IsProgressionWeight weight →
          ‖progressionSum weight lower upper modulus residue -
            progressionMainTerm weight lower upper modulus residue‖ ≤
              C * X ^ (1 - progressionExponent)

/-- Paper: a:polynomial-twist. The exact degree-dependent exponent. -/
def polynomialExponent : ℕ → ℝ
  | 0 => progressionExponent
  | k + 1 => polynomialExponent k /
      (1024 * ((k + 1 : ℕ) : ℝ) ^ 2 * (4 : ℝ) ^ (k + 1))

/-- The actual polynomially twisted signed sum on a progression. -/
def polynomialProgressionSum (weight : Targets.ArithmeticWeight)
    (polynomial : Polynomial ℝ) (lower upper modulus : ℕ)
    (residue : ZMod modulus) : ℂ := by
  classical
  exact ∑ n ∈ (Finset.Icc lower upper).filter
    (fun n : ℕ => (n : ZMod modulus) = residue),
      (weight.value n : ℂ) * e (polynomial.eval (n : ℝ))

/-- Paper: a:polynomial-twist. The full fixed-degree target has arbitrary
real coefficients and arbitrary positive progression modulus. -/
def PolynomialTwistEstimate (degree : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
    ∀ polynomial : Polynomial ℝ, polynomial.natDegree ≤ degree →
      ∀ modulus : ℕ, 1 ≤ modulus →
        ∀ (residue : ZMod modulus) (lower upper : ℕ),
          1 ≤ lower → upper ≤ N →
          ∀ weight : Targets.ArithmeticWeight, IsSignedWeight weight →
            ‖polynomialProgressionSum weight polynomial lower upper modulus residue‖ ≤
              C * (N : ℝ) ^ (1 - polynomialExponent degree)

end

end GelfondSarnak.GRH
