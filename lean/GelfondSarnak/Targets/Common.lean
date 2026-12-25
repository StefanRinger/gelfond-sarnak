module

public import GelfondSarnak.Foundation.CharactersCore
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.ArithmeticFunction.Liouville

@[expose] public section

/-!
# Common data for the Gelfond theorem statements

The definitions retain the positive-index convention, the zero extension at
negative digital arguments, and the five specific arithmetic weights. No
asymptotic estimate is asserted in this file.
-/

set_option autoImplicit false

open scoped BigOperators

namespace GelfondSarnak
namespace Targets

noncomputable section

/-- Paper: def:inputs. A fixed nonlinear input, with all its hypotheses. -/
inductive AdmissibleInput where
  | polynomial (polynomial : Polynomial ℝ)
      (degree_at_least_two : 2 ≤ polynomial.natDegree)
      (leading_coefficient_pos : 0 < polynomial.leadingCoeff)
  | power (scale exponent : ℝ)
      (scale_pos : 0 < scale) (exponent_gt_one : 1 < exponent)
      (exponent_not_integer : ∀ z : ℤ, exponent ≠ (z : ℝ))

/-- The canonical real-valued evaluation of an admissible input. -/
def AdmissibleInput.eval (input : AdmissibleInput) (x : ℝ) : ℝ :=
  match input with
  | .polynomial p _ _ => p.eval x
  | .power scale exponent _ _ _ => scale * Real.rpow x exponent

/-- The five weights in the Paper, including the unweighted case. -/
inductive ArithmeticWeight where
  | unit
  | prime
  | vonMangoldt
  | moebius
  | liouville
  deriving DecidableEq

/-- All arithmetic weights are extended by zero at the index zero. -/
def ArithmeticWeight.value (weight : ArithmeticWeight) (n : ℕ) : ℝ :=
  match weight with
  | .unit => if n = 0 then 0 else 1
  | .prime => if Nat.Prime n then 1 else 0
  | .vonMangoldt => ArithmeticFunction.vonMangoldt n
  | .moebius => (ArithmeticFunction.moebius n : ℝ)
  | .liouville => (ArithmeticFunction.liouville n : ℝ)

/-- An interval and a positive-modulus arithmetic progression. The global
cutoff is supplied separately, so empty intersections are allowed. -/
structure ProgressionCut where
  lower : ℝ
  upper : ℝ
  residue : ℤ
  modulus : ℕ
  modulus_pos : 1 ≤ modulus

/-- The positive integers at most `N` in the specified real interval and
integer arithmetic progression. -/
def ProgressionCut.indices (cut : ProgressionCut) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter fun n =>
    cut.lower ≤ (n : ℝ) ∧ (n : ℝ) ≤ cut.upper ∧
      Int.ModEq (cut.modulus : ℤ) (n : ℤ) cut.residue

/-- The prime-counting function in the convention `1 ≤ p ≤ N`. -/
def primeCount (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter Nat.Prime).card

/-- A nonempty finite list of pairwise distinct bases, without any requirement
of pairwise coprimality or multiplicative independence. -/
structure DistinctBases where
  count : ℕ
  count_pos : 1 ≤ count
  base : Fin count → ℕ
  base_ge_two : ∀ i, 2 ≤ base i
  distinct : Function.Injective base

/-- Whether the digital argument at this index is nonnegative. This test is
performed before applying `Int.toNat`. -/
def nonnegativeArgument (input : ℝ → ℝ) (n : ℕ) : Prop :=
  0 ≤ Int.floor (input (n : ℝ))

/-- The digit sum of a floor, used only inside a summand or count whose
nonnegativity condition has already been imposed. -/
def floorDigitSum (q : ℕ) (input : ℝ → ℝ) (n : ℕ) : ℕ :=
  digitSum q (Int.floor (input (n : ℝ))).toNat

end
end Targets
end GelfondSarnak
