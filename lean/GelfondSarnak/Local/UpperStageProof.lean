module

public import GelfondSarnak.Local.UpperIterationModel
public import GelfondSarnak.Local.UpperSelectedTwist
public import GelfondSarnak.Local.UpperCopyReindex
public import GelfondSarnak.Probability.IndependentReindex

@[expose] public section

/-! # The original causal population satisfies the proved analytic stage estimate -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Probability
namespace UpperIterationModel
variable {κ : Type*} (model : UpperIterationModel κ)

/-- The actual affine and numerical hypotheses at one original prefix.
These are local input geometry and real polynomial remainder statements, not norm or contraction
estimates. -/
structure StageRegular (n : ℕ) (d : History model.DrawPool n) (u : History model.UniformPool n) : Prop where
  fresh : ∀ i, i < n → model.current i ≠ model.current n
  cardinality : (model.assigned n).card ≤ model.directions n
  interval : model.radix ^ 6 * model.drawLength n ≤ model.length (model.current n)
  margin : (model.directions n + 1) * model.drawLength n ≤ model.length (model.current n)
  future : ∀ j, ((model.state n u).fix (model.current n) 0).coefficient j ≠ 0 →
    (model.length j : ℝ) ≤ model.futureRadius n
  radix_ge : ∀ j ∈ assignedUpperWindows model.windows model.owner n, 4 ≤ model.windowRadix j
  radix_le : ∀ j ∈ assignedUpperWindows model.windows model.owner n, model.windowRadix j ≤ model.radix
  comparison : ∀ j ∈ assignedUpperWindows model.windows model.owner n,
    model.radix ≤ model.comparisonBase j * model.windowRadix j
  size : ∀ pair ∈ model.assigned n,
    2 * (upperPrefixSlope (model.state n u) (model.current n) (model.copies n d pair.1)
      (model.polynomial pair.2) (model.modulus pair.2)).support.card + model.comparisonBase pair.2 ≤ model.radix
  affine : ∀ pair ∈ model.assigned n, ∀ x : model.UniformPool,
    UpperPolynomialAffineAt (model.polynomial pair.2) (model.modulus pair.2)
      (((model.state n u).fix (model.current n) 0).eval (upperPoolInput model.length x) + (model.copies n d pair.1).offset)
      ((model.state n u).coefficient (model.current n)) model.degree (model.length (model.current n)) model.radix

/-- The exact proven finite stage error, before any uniform numerical enlargement. -/
def stageError (n : ℕ) (d : History model.DrawPool n) (u : History model.UniformPool n) : ℝ :=
  (∑ pair ∈ model.assigned n, (2 : ℝ) ^ (model.directions n - 1) *
    (160 * ((model.degree : ℝ) + 1) *
      (2 * (upperPrefixSlope (model.state n u) (model.current n) (model.copies n d pair.1)
        (model.polynomial pair.2) (model.modulus pair.2)).support.card + model.comparisonBase pair.2) / model.radix)) +
    vdError (model.directions n) (model.drawLength n) (model.length (model.current n))

/-- Paper: b:sp-iteration. The present original twist is annihilated by the allocated directions at
every actual stage, including the original first stage. -/
theorem stageTwist_degree (n : ℕ) : (model.stageTwist n).natDegree < model.directions n := by
  by_cases hn : n = 0
  · subst n
    simpa [stageTwist] using model.twist_degree
  · simpa only [stageTwist, if_neg hn, Polynomial.natDegree_zero] using model.directions_pos n

set_option backward.isDefEq.respectTransparency false in
/-- Paper: b:sp-iteration.
The literal original causal kernel satisfies the full population step, with its untouched current
uniform law and every future average still inside the norm. All selected laws, support returns, pair
errors, copy updates and twist cancellation are proved. -/
theorem stage_elimination (n : ℕ) (hn : n < model.stages)
    (d : History model.DrawPool n) (u : History model.UniformPool n)
    (regular : model.StageRegular n d u) :
    model.value n (d,u) ^ (2 ^ model.directions n) ≤
      (model.kernel n d u).real (fun draw => (model.uniforms n).real (fun y =>
        model.value (n + 1) ((d,draw),(u,y)))) + model.stageError n d u := by
  let family := model.family n d u
  let copies := model.copies n d
  let state := model.state n u
  let V (z : ℤ) := ∏ j ∈ remainingUpperWindows model.windows model.owner (n + 1), model.window j z
  have hcoefficient := model.state_current_coefficient n u regular.fresh
  have h := upper_population_selected_twist model.length model.length_pos state (model.current n) copies
    model.windows model.owner n model.base model.windowRadix model.comparisonBase model.weight
    model.polynomial model.polynomial_degree model.modulus model.radix_ge (model.drawLength_pos n)
    regular.interval model.degree_pos (model.stageTwist n) (model.stageTwist_degree n)
    (model.directions_pos n) regular.cardinality regular.margin (model.futureRadius n)
    (model.futureRadius_ge n) regular.future regular.radix_ge regular.radix_le regular.comparison regular.size regular.affine
  dsimp only at h
  have hlen : (List.ofFn family).length = model.directions n := List.length_ofFn
  let f (pairs : Fin (model.directions n) → Fin (model.drawLength n) × Fin (model.drawLength n)) : ℝ :=
    (upperUniformLaw model.length model.length_pos).real (fun y =>
      ‖(upperUniformLaw model.length model.length_pos).complex (fun x =>
        upperCopyProduct (expandedUpperCopies copies (model.step n) (fun i => drawDifference (pairs i))) V
          ((state.fix (model.current n) ((y (model.current n)).val : ℤ)).eval (upperPoolInput model.length x)))‖)
  have hdist :
      (drawProductLaw (List.ofFn family)).real (fun draw =>
        (upperUniformLaw model.length model.length_pos).real (fun y =>
          ‖(upperUniformLaw model.length model.length_pos).complex (fun x =>
            upperCopyProduct (expandedUpperCopies copies (state.coefficient (model.current n)) (drawVector draw)) V
              ((state.fix (model.current n) ((y (model.current n)).val : ℤ)).eval (upperPoolInput model.length x)))‖)) =
        (FiniteLaw.independent (fun i => (family i).prod (family i))).real f := by
    have href := drawProductLaw_ofFn_real family f
    rw [← href]
    apply congrArg (FiniteLaw.real _)
    funext draw
    apply congrArg (FiniteLaw.real _)
    funext y
    congr 1
    apply congrArg (FiniteLaw.complex _)
    funext x
    rw [expandedUpperCopies_reindex hlen, drawVector_eq_pairVector]
    change upperCopyProduct (expandedUpperCopies copies (state.coefficient (model.current n)) _) V _ = _
    rw [hcoefficient]
  have hkernel : (model.kernel n d u).real (fun draw => (model.uniforms n).real (fun y =>
        model.value (n + 1) ((d,draw),(u,y)))) =
      (FiniteLaw.independent (fun i => (family i).prod (family i))).real f := by
    rw [kernel, dif_pos hn, upperStagePoolLaw_real]
    apply congrArg (FiniteLaw.real _)
    funext pairs
    apply congrArg (FiniteLaw.real _)
    funext y
    simp only [value, stageTwist, if_neg (by omega : n + 1 ≠ 0), Polynomial.eval_zero, e_zero, one_mul]
    congr 1
    apply congrArg (FiniteLaw.complex _)
    funext x
    simp only [copies, UpperIterationModel.copies, upperHistoryCopies, state, UpperIterationModel.state,
      upperHistoryState, readDraw, upperDrawPoolVector_current]
    rfl
  rw [hkernel]
  dsimp only [family, UpperIterationModel.family, copies, state, assigned, V, window] at hdist h
  with_unfolding_all rw [hdist] at h
  simpa only [List.length_ofFn, stageError, family, UpperIterationModel.family, copies, state,
    assigned, V, window, value, add_assoc] using h

end UpperIterationModel
end GelfondSarnak.Local
