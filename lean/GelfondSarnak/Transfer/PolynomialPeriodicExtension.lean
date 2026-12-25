module

public import GelfondSarnak.Transfer.PolynomialOriginalWindows
public import GelfondSarnak.Transfer.PolynomialPairData

@[expose] public section

/-! # The original periodic extension before weighted translation

The polynomial verification may use the complete periodic window product
outside the original interval. Translated points then need no sign condition.
Only the original interval must agree with the digital sequence. This is the
extension specified by the coefficient-uniformity argument, and it keeps every
original label, height, polynomial coefficient and inner variable.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Polynomial Targets Parameters

/-- Paper: b:sp-trans, b:glob-coefficient-uniformity.
The complete original periodic window product, used as the bounded extension
outside a nonnegative original summation interval. -/
def periodicPolynomialPhase {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) (P : ℝ[X]) (weights : LocalWeights shape)
    (multiplier : Fin shape.groups → ℝ) (position : LocalLabel shape → ℝ)
    (twist : ℝ[X]) (n : ℝ) : ℂ :=
  e (∑ group, (-1 : ℝ) ^ group.val * twist.eval (multiplier group * n)) *
    ∏ label : LocalLabel shape,
      ∏ height ∈ Finset.Icc 1 (localUpperHeight fixed epsilon N label.2.1),
        digitWindow (shape.base label.2.1) (localBaseRadix fixed epsilon N label.2.1)
          (fun digit => (-1 : ℝ) ^ label.1.val * weights label.2.1 label.2.2 digit)
          (P.eval (multiplier label.1 * n + position label) /
            (localBaseRadix fixed epsilon N label.2.1 : ℝ) ^ height)

/-- Paper: b:sp-trans, b:glob-coefficient-uniformity. The exact
periodic extension has modulus one on every real argument, including
negative polynomial values and translated points outside the original set. -/
theorem norm_periodicPolynomialPhase {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) (P : ℝ[X]) (weights : LocalWeights shape)
    (multiplier : Fin shape.groups → ℝ) (position : LocalLabel shape → ℝ)
    (twist : ℝ[X]) (n : ℝ) :
    ‖periodicPolynomialPhase fixed epsilon N P weights multiplier position twist n‖ = 1 := by
  simp only [periodicPolynomialPhase, norm_mul, norm_e, norm_prod,
    norm_digitWindow, Finset.prod_const_one, mul_one]

/-- Paper: b:sp-trans, b:glob-coefficient-uniformity. The original
polynomial datum reads exactly the same complete periodic product at its
translated real argument. No approximation occurs inside any floor. -/
theorem polynomialLocalDatum_summand_eq_periodicPhase {shape : LocalShape}
    (fixed : LocalFixed shape) (epsilon N : ℝ) (P : ℝ[X])
    (hP : P.natDegree = shape.degree) (weights : LocalWeights shape)
    (multiplier : Fin shape.groups → ℝ) (hmultiplier : ∀ i, multiplier i ≠ 0)
    (position : LocalLabel shape → ℝ) (center : ℝ) (step returnModulus : ℕ)
    (hstep : 1 ≤ step) (hreturn : 1 ≤ returnModulus)
    (twist : ℝ[X]) (htwist : twist.natDegree ≤ shape.twistDegree) (x t : ℕ) :
    let datum := polynomialLocalDatum shape P hP multiplier hmultiplier position center
      step returnModulus hstep hreturn twist htwist
    e (datum.twist.eval ((x : ℝ) + (step : ℝ) * (t : ℝ))) *
      localWindowProduct fixed epsilon N weights datum x t =
        periodicPolynomialPhase fixed epsilon N P weights multiplier position twist
          (center + ((x : ℝ) + (step : ℝ) * (t : ℝ))) := by
  dsimp only
  simp only [localWindowProduct, periodicPolynomialPhase, polynomialLocalDatum_eval]
  congr 1
  exact congrArg e (signedInputTwist_eval shape twist multiplier center _)

/-- Paper: b:sp-trans, b:glob-coefficient-uniformity. The inner
complex mean equals the original translated periodic mean, before taking
its norm and with all lower polynomial coefficients unrestricted. -/
theorem polynomialLocalDatum_innerMean_eq_periodicPhase {shape : LocalShape}
    (fixed : LocalFixed shape) (epsilon N : ℝ) (P : ℝ[X])
    (hP : P.natDegree = shape.degree) (weights : LocalWeights shape)
    (multiplier : Fin shape.groups → ℝ) (hmultiplier : ∀ i, multiplier i ≠ 0)
    (position : LocalLabel shape → ℝ) (center : ℝ) (step returnModulus : ℕ)
    (hstep : 1 ≤ step) (hreturn : 1 ≤ returnModulus)
    (twist : ℝ[X]) (htwist : twist.natDegree ≤ shape.twistDegree) :
    localInnerMean fixed epsilon N weights
      (polynomialLocalDatum shape P hP multiplier hmultiplier position center
        step returnModulus hstep hreturn twist htwist) =
      (∑ x : Fin (localOuterLength N), ∑ t : Fin (localInnerLength fixed epsilon N),
        periodicPolynomialPhase fixed epsilon N P weights multiplier position twist
          (center + ((x.val : ℝ) + (step : ℝ) * (t.val : ℝ)))) /
        ((localOuterLength N : ℂ) * (localInnerLength fixed epsilon N : ℂ)) := by
  unfold localInnerMean
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro t _
  exact polynomialLocalDatum_summand_eq_periodicPhase fixed epsilon N P hP weights
    multiplier hmultiplier position center step returnModulus hstep hreturn twist htwist x.val t.val

/-- Paper: b:sp-trans, b:glob-coefficient-uniformity. The exact
original independent two-variable law has the same complex mean as the
local datum. This identity is before the norm and needs no floor range
at any translated point. -/
theorem polynomialLocalDatum_uniform_inner_eq_periodicPhase {shape : LocalShape}
    (fixed : LocalFixed shape) (epsilon N : ℝ) (P : ℝ[X])
    (hP : P.natDegree = shape.degree) (weights : LocalWeights shape)
    (multiplier : Fin shape.groups → ℝ) (hmultiplier : ∀ i, multiplier i ≠ 0)
    (position : LocalLabel shape → ℝ) (center : ℝ) (step returnModulus : ℕ)
    (hstep : 1 ≤ step) (hreturn : 1 ≤ returnModulus)
    (twist : ℝ[X]) (htwist : twist.natDegree ≤ shape.twistDegree)
    [Nonempty (Fin (localOuterLength N))]
    [Nonempty (Fin (localInnerLength fixed epsilon N))] :
    ((FiniteLaw.uniform (Fin (localOuterLength N))).prod
      (FiniteLaw.uniform (Fin (localInnerLength fixed epsilon N)))).complex
      (fun point => periodicPolynomialPhase fixed epsilon N P weights multiplier position twist
        (center + ((point.1.val : ℝ) + (step : ℝ) * (point.2.val : ℝ)))) =
      localInnerMean fixed epsilon N weights
        (polynomialLocalDatum shape P hP multiplier hmultiplier position center
          step returnModulus hstep hreturn twist htwist) := by
  rw [FiniteLaw.prod_complex, FiniteLaw.uniform_complex,
    polynomialLocalDatum_innerMean_eq_periodicPhase]
  simp_rw [FiniteLaw.uniform_complex]
  simp only [Fintype.card_fin, ← Finset.mul_sum]
  rw [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Paper: b:glob-coefficient-uniformity. On the original
nonnegative interval below the actual top moduli, the periodic extension
is exactly the signed digital phase. No sign requirement is imposed at
points subsequently reached by translation. -/
theorem periodicPolynomialPhase_eq_originalPhase {shape : LocalShape}
    (fixed : LocalFixed shape) (epsilon N : ℝ) (P : ℝ[X])
    (hP : P.natDegree = shape.degree) (weights : LocalWeights shape)
    (multiplier : Fin shape.groups → ℝ) (hmultiplier : ∀ i, multiplier i ≠ 0)
    (position : LocalLabel shape → ℝ) (twist : ℝ[X])
    (htwist : twist.natDegree ≤ shape.twistDegree) (n : ℝ)
    (hQ : ∀ a, 2 ≤ localBaseRadix fixed epsilon N a)
    (hw : ∀ a j, weights a j 0 = 0)
    (hnonneg : ∀ label : LocalLabel shape,
      0 ≤ Int.floor (P.eval (multiplier label.1 * n + position label)))
    (hupper : ∀ label : LocalLabel shape,
      Int.floor (P.eval (multiplier label.1 * n + position label)) <
        (localBaseRadix fixed epsilon N label.2.1 : ℤ) ^ localUpperHeight fixed epsilon N label.2.1) :
    periodicPolynomialPhase fixed epsilon N P weights multiplier position twist n =
      originalPolynomialPhase shape P weights multiplier position twist n := by
  have hperiodic := polynomialLocalDatum_summand_eq_periodicPhase fixed epsilon N P hP weights
    multiplier hmultiplier position n 1 1 (by norm_num) (by norm_num) twist htwist 0 0
  have horiginal := polynomialLocalDatum_summand_eq_originalPhase fixed epsilon N P hP weights
    multiplier hmultiplier position n 1 1 (by norm_num) (by norm_num) twist htwist 0 0 hQ hw
    (by simpa only [Nat.cast_zero, mul_zero, zero_add, add_zero] using hnonneg)
    (by simpa only [Nat.cast_zero, mul_zero, zero_add, add_zero] using hupper)
  simpa only [Nat.cast_zero, mul_zero, zero_add, add_zero] using hperiodic.symm.trans horiginal

end GelfondSarnak.Transfer
