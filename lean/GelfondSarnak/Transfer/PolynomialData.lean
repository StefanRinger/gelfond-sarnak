module

public import GelfondSarnak.Transfer.PolynomialRows.Avoidance.ConstantRows
public import GelfondSarnak.Targets.Local

@[expose] public section

/-! # The actual translated polynomial data supplied to the local theorem -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Polynomial PolynomialRows Targets Parameters

/-- Paper: b:sp-rows, b:sp-trans. A nonzero original multiplier
preserves the exact input degree, independently of every original position. -/
theorem scaledInputPolynomial_exactDegree (P : ℝ[X]) {degree : ℕ}
    (hdegree : 1 ≤ degree) (hP : P.natDegree = degree) (m j : ℝ) (hm : m ≠ 0) :
    (scaledInputPolynomial P m j).natDegree = degree := by
  have hP0 : P ≠ 0 := by intro h; rw [h, natDegree_zero] at hP; omega
  apply natDegree_eq_of_le_of_coeff_ne_zero (scaledInputPolynomial_natDegree P hP.le m j)
  rw [scaledInputPolynomial_top P hP.le]
  apply mul_ne_zero _ (pow_ne_zero _ hm)
  rw [← hP, coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr hP0

/-- Paper: b:sp-avoid. The true leading coefficient of every
original position is exactly the original group coefficient A m^s. -/
theorem scaledInputPolynomial_leading (P : ℝ[X]) {degree : ℕ}
    (hdegree : 1 ≤ degree) (hP : P.natDegree = degree) (m j : ℝ) (hm : m ≠ 0) :
    (scaledInputPolynomial P m j).leadingCoeff = P.leadingCoeff * m ^ degree := by
  rw [leadingCoeff, scaledInputPolynomial_exactDegree P hdegree hP m j hm,
    scaledInputPolynomial_top P hP.le, ← hP, coeff_natDegree]

/-- The original signed polynomial twist in the translated local variable. -/
def signedInputTwist (shape : LocalShape) (twist : ℝ[X])
    (multiplier : Fin shape.groups → ℝ) (center : ℝ) : ℝ[X] :=
  ∑ group, C ((-1 : ℝ) ^ group.val) *
    scaledInputPolynomial twist (multiplier group) (multiplier group * center)

/-- Paper: b:sp-trans. Absorbing the original group signs and
the original center does not increase the prescribed twist degree. -/
theorem signedInputTwist_degree (shape : LocalShape) (twist : ℝ[X])
    (htwist : twist.natDegree ≤ shape.twistDegree)
    (multiplier : Fin shape.groups → ℝ) (center : ℝ) :
    (signedInputTwist shape twist multiplier center).natDegree ≤ shape.twistDegree := by
  apply natDegree_sum_le_of_forall_le
  intro group _
  exact (natDegree_C_mul_le _ _).trans
    (scaledInputPolynomial_natDegree twist htwist _ _)

/-- Paper: b:sp-trans. The local twist reads exactly the
original signed input twists at m_i(n+z). -/
theorem signedInputTwist_eval (shape : LocalShape) (twist : ℝ[X])
    (multiplier : Fin shape.groups → ℝ) (center z : ℝ) :
    (signedInputTwist shape twist multiplier center).eval z =
      ∑ group, (-1 : ℝ) ^ group.val * twist.eval (multiplier group * (center + z)) := by
  simp only [signedInputTwist, eval_finset_sum, eval_mul, eval_C,
    scaledInputPolynomial, eval_comp, eval_add, eval_X]
  apply Finset.sum_congr rfl
  intro group _
  congr 2
  ring

/-- The actual local data from the original multiplier, positions,
center, integer step and return modulus. No synthetic polynomial is used. -/
def polynomialLocalDatum (shape : LocalShape) (P : ℝ[X])
    (hP : P.natDegree = shape.degree) (multiplier : Fin shape.groups → ℝ)
    (hmultiplier : ∀ i, multiplier i ≠ 0) (position : LocalLabel shape → ℝ)
    (center : ℝ) (step returnModulus : ℕ) (hstep : 1 ≤ step) (hreturn : 1 ≤ returnModulus)
    (twist : ℝ[X]) (htwist : twist.natDegree ≤ shape.twistDegree) : LocalDatum shape where
  polynomial label := taylor center (scaledInputPolynomial P (multiplier label.1) (position label))
  exactDegree label := by
    rw [natDegree_taylor]
    exact scaledInputPolynomial_exactDegree P shape.degree_pos hP _ _ (hmultiplier label.1)
  leading group := P.leadingCoeff * multiplier group ^ shape.degree
  leading_eq label := by
    rw [leadingCoeff_taylor]
    exact scaledInputPolynomial_leading P shape.degree_pos hP _ _ (hmultiplier label.1)
  step := step
  step_pos := hstep
  returnModulus := returnModulus
  returnModulus_pos := hreturn
  twist := signedInputTwist shape twist multiplier center
  twistDegree_le := signedInputTwist_degree shape twist htwist multiplier center

/-- Paper: b:sp-trans. The constructed local polynomial is
exactly the original polynomial at m_i(n+z)+j for every real z. -/
theorem polynomialLocalDatum_eval (shape : LocalShape) (P : ℝ[X])
    (hP : P.natDegree = shape.degree) (multiplier : Fin shape.groups → ℝ)
    (hmultiplier : ∀ i, multiplier i ≠ 0) (position : LocalLabel shape → ℝ)
    (center : ℝ) (step returnModulus : ℕ) (hstep : 1 ≤ step) (hreturn : 1 ≤ returnModulus)
    (twist : ℝ[X]) (htwist : twist.natDegree ≤ shape.twistDegree)
    (label : LocalLabel shape) (z : ℝ) :
    ((polynomialLocalDatum shape P hP multiplier hmultiplier position center step returnModulus hstep hreturn
      twist htwist).polynomial label).eval z =
      P.eval (multiplier label.1 * (center + z) + position label) := by
  simp only [polynomialLocalDatum, taylor_eval, scaledInputPolynomial, eval_comp,
    eval_add, eval_mul, eval_C, eval_X, add_comm z center]

/-- Paper: b:sp-avoid, b:sp-root. The actual original datum keeps
the exact leading coefficient for every group and every original position. -/
theorem polynomialLocalDatum_leading (shape : LocalShape) (P : ℝ[X])
    (hP : P.natDegree = shape.degree) (multiplier : Fin shape.groups → ℝ)
    (hmultiplier : ∀ i, multiplier i ≠ 0) (position : LocalLabel shape → ℝ)
    (center : ℝ) (step returnModulus : ℕ) (hstep : 1 ≤ step) (hreturn : 1 ≤ returnModulus)
    (twist : ℝ[X]) (htwist : twist.natDegree ≤ shape.twistDegree) (group : Fin shape.groups) :
    (polynomialLocalDatum shape P hP multiplier hmultiplier position center step returnModulus hstep hreturn
      twist htwist).leading group = P.leadingCoeff * multiplier group ^ shape.degree := rfl

end GelfondSarnak.Transfer
