module

public import GelfondSarnak.Transfer.OriginalPairSupport
public import GelfondSarnak.Transfer.PolynomialRows.Slopes.SelectedLeading

@[expose] public section

/-! # The original center and positive-draw pairs are the actual polynomial data -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Polynomial PolynomialRows Targets Parameters

/-- The original positive drawing coordinate has the literal integer step b D (1+u). -/
def polynomialPairDatum (shape : LocalShape) (P : ℝ[X])
    (hP : P.natDegree = shape.degree) (multiplier : Fin shape.groups → ℝ)
    (hmultiplier : ∀ i, multiplier i ≠ 0) (position : LocalLabel shape → ℝ)
    {K U : ℕ} (center : Fin K → ℤ) (b D R : ℕ) (hb : 1 ≤ b) (hD : 1 ≤ D) (hR : 1 ≤ R)
    (twist : ℝ[X]) (htwist : twist.natDegree ≤ shape.twistDegree)
    (n : Fin K) (u : Fin U) : LocalDatum shape :=
  polynomialLocalDatum shape P hP multiplier hmultiplier position (center n : ℝ)
    (b * D * (u.val + 1)) R (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.succ_pos _)) hR twist htwist

/-- The original derivative slope at the unchanged outer sample. -/
def polynomialPairSlope (shape : LocalShape) (P : ℝ[X])
    (multiplier : Fin shape.groups → ℝ) (position : LocalLabel shape → ℝ)
    {K U : ℕ} (center : Fin K → ℤ) (b D : ℕ) (N : ℝ)
    (n : Fin K) (u : Fin U) (x : Fin (localOuterLength N)) (label : LocalLabel shape) : ℝ :=
  ((b * D * (u.val + 1) : ℕ) : ℝ) *
    (scaledInputPolynomial P (multiplier label.1) (position label)).derivative.eval
      ((center n : ℝ) + (x.val : ℝ))

/-- Paper: b:sp-trans. Enumerating the original center and draw atoms gives exactly the polynomial
local data, including every original mass and step. -/
theorem polynomialPairData_eq (shape : LocalShape) (P : ℝ[X])
    (hP : P.natDegree = shape.degree) (multiplier : Fin shape.groups → ℝ)
    (hmultiplier : ∀ i, multiplier i ≠ 0) (position : LocalLabel shape → ℝ)
    {K U : ℕ} (outer : Fin K → ℝ) (houter : ∀ n, 0 ≤ outer n)
    (weight : Fin K → Fin U → ℝ) (hweight : ∀ n u, 0 ≤ weight n u)
    (center : Fin K → ℤ) (b D R : ℕ) (hb : 1 ≤ b) (hD : 1 ≤ D) (hR : 1 ≤ R)
    (twist : ℝ[X]) (htwist : twist.natDegree ≤ shape.twistDegree) :
    originalPairData outer houter weight hweight
      (polynomialPairDatum shape P hP multiplier hmultiplier position center b D R hb hD hR twist htwist) =
      polynomialLocalData shape P hP multiplier hmultiplier position
        (fun i => outer (originalPairEnumeration K U i).1 *
          weight (originalPairEnumeration K U i).1 (originalPairEnumeration K U i).2 / U)
        (fun i => div_nonneg (mul_nonneg (houter _) (hweight _ _)) (Nat.cast_nonneg _))
        (fun i => center (originalPairEnumeration K U i).1)
        (fun i => b * D * ((originalPairEnumeration K U i).2.val + 1))
        (fun _ => Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.succ_pos _)) R hR twist htwist := rfl

/-- Paper: b:sp-lowform. Finite enumeration does not change any original derivative slope. -/
theorem polynomialPairSlopes_eq (shape : LocalShape) (P : ℝ[X])
    (multiplier : Fin shape.groups → ℝ) (position : LocalLabel shape → ℝ)
    {K U : ℕ} (center : Fin K → ℤ) (b D : ℕ) (N : ℝ) :
    originalPairSlopes N (polynomialPairSlope shape P multiplier position (U := U) center b D N) =
      polynomialLocalSlopes shape P multiplier position
        (fun i => center (originalPairEnumeration K U i).1)
        (fun i => b * D * ((originalPairEnumeration K U i).2.val + 1)) N := rfl

/-- Paper: b:sp-marg, b:sp-mix, b:mb-slopeleading. The original selected-leading slope polynomial at
origin zero is exactly the slope of the same original center and positive draw pair. -/
theorem polynomialPairSlope_original_eval (shape : LocalShape) (P : ℝ[X])
    (multiplier : Fin shape.groups → ℝ) (position : LocalLabel shape → ℝ)
    {K U : ℕ} (center : Fin K → ℤ) (b D : ℕ) (N : ℝ)
    (n : Fin K) (u : Fin U) (x : Fin (localOuterLength N)) (label : LocalLabel shape) :
    (originalSlopePolynomial P (fun label : LocalLabel shape => multiplier label.1) position
      (center n : ℝ) b D (((1 : ℤ) + u.val : ℤ) : ℝ) label).eval
        (((0 : ℤ) + x.val : ℤ) : ℝ) =
      polynomialPairSlope shape P multiplier position center b D N n u x label := by
  rw [originalSlopePolynomial_eval]
  simp only [polynomialPairSlope, Int.cast_add, Int.cast_one, Int.cast_zero, Int.cast_natCast,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, zero_add]
  congr 1
  ring

end GelfondSarnak.Transfer
