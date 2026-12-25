module

public import GelfondSarnak.Transfer.PolynomialDigitWeightPhase
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

@[expose] public section

/-! # Exact linear-phase closure for the original weighted global phases -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Targets Polynomial

/-- Paper: a:weight-transfer, b:digital-estimate. Adding the
progression Fourier phase preserves the original twist-degree allowance. -/
theorem globalTwist_add_linear_natDegree_le (data : GlobalData)
    (twist : ℝ[X]) (htwist : twist.natDegree ≤ data.twistDegree) (theta : ℝ) :
    (twist + C theta * X).natDegree ≤ data.twistDegree := by
  apply Polynomial.natDegree_add_le_of_degree_le htwist
  exact ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le).trans
    data.twistDegree_pos

/-- Paper: a:weight-transfer, b:digital-estimate. The added linear
twist is exactly multiplication by its Fourier phase, including at the
original common zero extension. -/
theorem digitWeightGlobalPhase_add_linear (data : GlobalData) (input : ℝ → ℝ)
    (positions : GlobalPosition data) (weights : GlobalDigitWeight data)
    (twist : ℝ[X]) (theta : ℝ) (n : ℕ) :
    digitWeightGlobalPhase data input positions weights (twist + C theta * X) n =
      digitWeightGlobalPhase data input positions weights twist n * e (theta * (n : ℝ)) := by
  unfold digitWeightGlobalPhase
  split_ifs
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, e_add]
    ring
  · simp

/-- Paper: a:weight-transfer, b:digital-estimate. The exact
function identity passes uniform twist estimates to every progression
Fourier mode without changing the digit weights. -/
theorem digitWeightGlobalPhase_add_linear_fun (data : GlobalData) (input : ℝ → ℝ)
    (positions : GlobalPosition data) (weights : GlobalDigitWeight data)
    (twist : ℝ[X]) (theta : ℝ) :
    digitWeightGlobalPhase data input positions weights (twist + C theta * X) =
      fun n => digitWeightGlobalPhase data input positions weights twist n *
        e (theta * (n : ℝ)) :=
  funext (digitWeightGlobalPhase_add_linear data input positions weights twist theta)

end GelfondSarnak.Transfer
