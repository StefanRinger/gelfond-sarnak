module

public import GelfondSarnak.Transfer.PolynomialOriginalFloors

@[expose] public section

/-! # The actual original signed polynomial phase is the local window summand -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators
noncomputable section

namespace GelfondSarnak.Transfer

open Classical Polynomial Parameters Targets Filter

/-- The actual signed polynomial-input phase with the original common zero extension. -/
def originalPolynomialPhase (shape : LocalShape) (P : ℝ[X]) (weights : LocalWeights shape)
    (multiplier : Fin shape.groups → ℝ) (position : LocalLabel shape → ℝ)
    (twist : ℝ[X]) (n : ℝ) : ℂ :=
  if ∀ label : LocalLabel shape,
      0 ≤ Int.floor (P.eval (multiplier label.1 * n + position label)) then
    e (∑ group, (-1 : ℝ) ^ group.val * twist.eval (multiplier group * n)) *
      ∏ label : LocalLabel shape, conjugatePow label.1.val
        (digitCharacter (shape.base label.2.1) (weights label.2.1 label.2.2)
          (Int.floor (P.eval (multiplier label.1 * n + position label))).toNat)
  else 0

/-- Paper: b:sp-inner, b:sp-trans. The original signed phase has modulus at most one before any
insertion or translation. -/
theorem norm_originalPolynomialPhase_le_one (shape : LocalShape) (P : ℝ[X])
    (weights : LocalWeights shape) (multiplier : Fin shape.groups → ℝ)
    (position : LocalLabel shape → ℝ) (twist : ℝ[X]) (n : ℝ) :
    ‖originalPolynomialPhase shape P weights multiplier position twist n‖ ≤ 1 := by
  unfold originalPolynomialPhase
  split_ifs
  · simp only [norm_mul, norm_e, norm_prod, Local.norm_conjugatePow, norm_digitCharacter,
      Finset.prod_const_one, mul_one, le_refl]
  · simp

/-- Paper: b:sp-pol, b:sp-trans. The actual translated local summand is exactly the original
polynomial phase whenever the proven floor range applies. -/
theorem polynomialLocalDatum_summand_eq_originalPhase {shape : LocalShape}
    (fixed : LocalFixed shape) (epsilon N : ℝ) (P : ℝ[X])
    (hP : P.natDegree = shape.degree) (weights : LocalWeights shape)
    (multiplier : Fin shape.groups → ℝ) (hmultiplier : ∀ i, multiplier i ≠ 0)
    (position : LocalLabel shape → ℝ) (center : ℝ) (step returnModulus : ℕ)
    (hstep : 1 ≤ step) (hreturn : 1 ≤ returnModulus)
    (twist : ℝ[X]) (htwist : twist.natDegree ≤ shape.twistDegree) (x t : ℕ)
    (hQ : ∀ a, 2 ≤ localBaseRadix fixed epsilon N a)
    (hw : ∀ a j, weights a j 0 = 0)
    (hnonneg : ∀ label : LocalLabel shape,
      0 ≤ Int.floor (P.eval (multiplier label.1 * (center + ((x : ℝ) + (step : ℝ) * (t : ℝ))) + position label)))
    (hupper : ∀ label : LocalLabel shape,
      Int.floor (P.eval (multiplier label.1 * (center + ((x : ℝ) + (step : ℝ) * (t : ℝ))) + position label)) <
        (localBaseRadix fixed epsilon N label.2.1 : ℤ) ^ localUpperHeight fixed epsilon N label.2.1) :
    let datum := polynomialLocalDatum shape P hP multiplier hmultiplier position center
      step returnModulus hstep hreturn twist htwist
    e (datum.twist.eval ((x : ℝ) + (step : ℝ) * (t : ℝ))) *
      localWindowProduct fixed epsilon N weights datum x t =
        originalPolynomialPhase shape P weights multiplier position twist
          (center + ((x : ℝ) + (step : ℝ) * (t : ℝ))) := by
  dsimp only
  rw [localWindowProduct_eq_floorCharacters fixed epsilon N weights _ x t hQ hw
    (fun label => by
      rw [polynomialLocalDatum_eval]
      change 0 ≤ Int.floor (P.eval (multiplier label.1 *
        (center + ((x : ℝ) + (step : ℝ) * (t : ℝ))) + position label))
      exact hnonneg label)
    (fun label => by
      rw [polynomialLocalDatum_eval]
      change Int.floor (P.eval (multiplier label.1 *
        (center + ((x : ℝ) + (step : ℝ) * (t : ℝ))) + position label)) < _
      exact hupper label)]
  rw [originalPolynomialPhase, if_pos hnonneg]
  simp only [polynomialLocalDatum_eval]
  congr 1
  exact congrArg e (signedInputTwist_eval shape twist multiplier center _)

/-- Paper: b:sp-pol, b:sp-trans. The full actual local mean equals the original translated
two-variable mean, with every floor channel retained inside the norm. -/
theorem polynomialLocalDatum_innerMean_eq_originalPhase {shape : LocalShape}
    (fixed : LocalFixed shape) (epsilon N : ℝ) (P : ℝ[X])
    (hP : P.natDegree = shape.degree) (weights : LocalWeights shape)
    (multiplier : Fin shape.groups → ℝ) (hmultiplier : ∀ i, multiplier i ≠ 0)
    (position : LocalLabel shape → ℝ) (center : ℝ) (step returnModulus : ℕ)
    (hstep : 1 ≤ step) (hreturn : 1 ≤ returnModulus)
    (twist : ℝ[X]) (htwist : twist.natDegree ≤ shape.twistDegree)
    (hQ : ∀ a, 2 ≤ localBaseRadix fixed epsilon N a)
    (hw : ∀ a j, weights a j 0 = 0)
    (hnonneg : ∀ (x : Fin (localOuterLength N)) (t : Fin (localInnerLength fixed epsilon N))
      (label : LocalLabel shape),
      0 ≤ Int.floor (P.eval (multiplier label.1 *
        (center + ((x.val : ℝ) + (step : ℝ) * (t.val : ℝ))) + position label)))
    (hupper : ∀ (x : Fin (localOuterLength N)) (t : Fin (localInnerLength fixed epsilon N))
      (label : LocalLabel shape),
      Int.floor (P.eval (multiplier label.1 *
        (center + ((x.val : ℝ) + (step : ℝ) * (t.val : ℝ))) + position label)) <
        (localBaseRadix fixed epsilon N label.2.1 : ℤ) ^ localUpperHeight fixed epsilon N label.2.1) :
    localInnerMean fixed epsilon N weights
      (polynomialLocalDatum shape P hP multiplier hmultiplier position center
        step returnModulus hstep hreturn twist htwist) =
      (∑ x : Fin (localOuterLength N), ∑ t : Fin (localInnerLength fixed epsilon N),
        originalPolynomialPhase shape P weights multiplier position twist
          (center + ((x.val : ℝ) + (step : ℝ) * (t.val : ℝ)))) /
        ((localOuterLength N : ℂ) * (localInnerLength fixed epsilon N : ℂ)) := by
  unfold localInnerMean
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro t _
  exact polynomialLocalDatum_summand_eq_originalPhase fixed epsilon N P hP weights
    multiplier hmultiplier position center step returnModulus hstep hreturn twist htwist
    x.val t.val hQ hw (hnonneg x t) (hupper x t)

end GelfondSarnak.Transfer
