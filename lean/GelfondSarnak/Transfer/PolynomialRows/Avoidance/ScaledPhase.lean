module

public import GelfondSarnak.Transfer.PolynomialRows.Avoidance.IntegerBounds

@[expose] public section

/-! Multiplying a failed original avoidance test gives a controlled integer combination after exact
row substitution. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters

/-- The selected enlarged denominator bounds the actual original linear multiplier. -/
theorem linearConstraintMultiplier_le_scale {degree denominator order : ℕ} (hdegree : 1 ≤ degree)
    {N : ℝ} (hN : 1 ≤ N) (hdenominator : (denominator : ℝ) ≤ N ^ (rowOmega degree ^ 4)) :
    (linearConstraintMultiplier degree denominator order : ℝ) ≤ N := by
  apply le_trans ?_ (constraintDenominator_le_scale hdegree hN hdenominator)
  exact_mod_cast (Nat.div_le_self (constraintDenominator degree denominator) (denominator ^ order))

/-- The actual integer coefficient after scaling the failed test and substituting its original
integer row combination. -/
def RowRepresentation.combinedAvoidanceCoefficient {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ}
    (representation : RowRepresentation rows order active) (degree : ℕ) (h : κ → ℤ)
    (w : ℕ) (linear : active → ℕ) (f : active → ℤ) (v : active) : ℤ :=
  representation.rationalCoefficient degree h v + (w : ℤ) * f v * (linear v : ℤ)

/-- Paper: b:sp-rows, b:sp-avoid.
The true scaled original phase differs from the reconstructed surviving
phase by exactly an integer and the actual original substitution error. -/
theorem RowRepresentation.scaled_avoidance_identity {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ}
    (representation : RowRepresentation rows order active) (degree : ℕ) (h : κ → ℤ)
    (w : ℕ) (linear : active → ℕ) (f : active → ℤ) (n : ℤ) {twist beta : ℝ}
    (hrelation : (w : ℝ) * twist - beta = representation.originalRationalScalar degree 1 h n) :
    beta + (∑ v : active, (representation.combinedAvoidanceCoefficient degree h w linear f v : ℝ) * (rows v).eval (n : ℝ)) =
      (w : ℝ) * (twist + ∑ v : active, (f v : ℝ) * (linear v : ℝ) * (rows v).eval (n : ℝ)) -
        (representation.rationalConstant degree h n : ℝ) - representation.rationalError degree 1 h n := by
  have hid := representation.rational_combination_identity_survivors degree 1 h n
  simp only [Nat.cast_one, div_one] at hid
  have hsum : (∑ v : active, (representation.combinedAvoidanceCoefficient degree h w linear f v : ℝ) * (rows v).eval (n : ℝ)) =
      (∑ v : active, (representation.rationalCoefficient degree h v : ℝ) * (rows v).eval (n : ℝ)) +
        (w : ℝ) * (∑ v : active, (f v : ℝ) * (linear v : ℝ) * (rows v).eval (n : ℝ)) := by
    simp only [combinedAvoidanceCoefficient, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_mul, Finset.sum_add_distrib]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro v hv
    ring
  rw [hsum]
  linear_combination -hrelation -hid

/-- The actual scaled phase pays only the scaling factor and the actual
substitution error; its unrestricted integer constant contributes zero. -/
theorem RowRepresentation.scaled_avoidance_circle_bound {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ}
    (representation : RowRepresentation rows order active) (degree : ℕ) (h : κ → ℤ)
    (w : ℕ) (linear : active → ℕ) (f : active → ℤ) (n : ℤ) {twist beta : ℝ}
    (hrelation : (w : ℝ) * twist - beta = representation.originalRationalScalar degree 1 h n) :
    circleNorm (beta + ∑ v : active, (representation.combinedAvoidanceCoefficient degree h w linear f v : ℝ) * (rows v).eval (n : ℝ)) ≤
      (w : ℝ) * circleNorm (twist + ∑ v : active, (f v : ℝ) * (linear v : ℝ) * (rows v).eval (n : ℝ)) +
        |representation.rationalError degree 1 h n| := by
  rw [representation.scaled_avoidance_identity degree h w linear f n hrelation]
  rw [show (w : ℝ) * (twist + ∑ v : active, (f v : ℝ) * (linear v : ℝ) * (rows v).eval (n : ℝ)) -
      (representation.rationalConstant degree h n : ℝ) - representation.rationalError degree 1 h n =
      ((w : ℝ) * (twist + ∑ v : active, (f v : ℝ) * (linear v : ℝ) * (rows v).eval (n : ℝ)) -
        representation.rationalError degree 1 h n) - (representation.rationalConstant degree h n : ℝ) by ring,
    circleNorm_sub_int]
  exact (circleNorm_sub_le _ _).trans
    (add_le_add (circleNorm_nat_mul_le w _) (circleNorm_le_abs _))

/-- The paper's enlarged avoidance exponent absorbs both integer contributions. -/
theorem eventually_combined_avoidance_height {degree B : ℕ}
    (hdegree : 1 ≤ degree) (hB : degree + 10 ≤ B) :
    ∀ᶠ N : ℝ in atTop, ∀ (w linear : ℕ) (f a : ℤ),
      (w : ℝ) ≤ N → (linear : ℝ) ≤ N → |(f : ℝ)| ≤ N ^ (40 * (weightG degree B : ℝ)) →
      |(a : ℝ)| ≤ (B : ℝ) * N ^ (2 * (weightC degree : ℝ) + 1) →
      |((a + (w : ℤ) * f * (linear : ℤ) : ℤ) : ℝ)| ≤ N ^ (50 * (weightG degree B : ℝ)) := by
  have hp := weight_parameters_pos hdegree hB
  have hB1 : 1 ≤ B := by omega
  have hG : 100000 * weightC degree ≤ weightG degree B := by
    unfold weightG
    norm_num only [Nat.reducePow]
    nlinarith [Nat.mul_le_mul_right (100000 * weightC degree) (Nat.one_le_pow 3 B (by omega : 0 < B))]
  have he1 : 40 * (weightG degree B : ℝ) + 2 < 50 * weightG degree B := by
    have hh : (1 : ℝ) ≤ weightG degree B := by exact_mod_cast (show 1 ≤ weightG degree B by omega)
    linarith
  have he2 : 2 * (weightC degree : ℝ) + 1 < 50 * weightG degree B := by
    have hGr : 100000 * (weightC degree : ℝ) ≤ weightG degree B := by exact_mod_cast hG
    have hCr : (1 : ℝ) ≤ weightC degree := by exact_mod_cast (show 1 ≤ weightC degree by omega)
    linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_const_mul_rpow_le 2 he1, eventually_const_mul_rpow_le (2 * (B : ℝ)) he2]
    with N hN h1 h2
  intro w linear f a hw hlinear hf ha
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hterm : |(((w : ℤ) * f * (linear : ℤ) : ℤ) : ℝ)| ≤ N ^ (40 * (weightG degree B : ℝ) + 2) := by
    simp only [Int.cast_mul, Int.cast_natCast, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg w : (0 : ℝ) ≤ w), abs_of_nonneg (Nat.cast_nonneg linear : (0 : ℝ) ≤ linear)]
    calc
      _ ≤ N * N ^ (40 * (weightG degree B : ℝ)) * N :=
        mul_le_mul (mul_le_mul hw hf (abs_nonneg _) hNpos.le) hlinear (Nat.cast_nonneg _) (by positivity)
      _ = _ := by
        rw [show 40 * (weightG degree B : ℝ) + 2 = (40 * (weightG degree B : ℝ) + 1) + 1 by ring,
          Real.rpow_add hNpos, Real.rpow_add hNpos, Real.rpow_one]
        ring
  rw [Int.cast_add]
  apply (abs_add_le _ _).trans
  linarith

end
end GelfondSarnak.Transfer.PolynomialRows
