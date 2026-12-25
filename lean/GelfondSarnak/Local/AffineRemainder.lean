module

public import GelfondSarnak.Transfer.PolynomialRows.IntegerApproximation
public import GelfondSarnak.Transfer.PolynomialRows.ErrorEvaluation

@[expose] public section

/-! # Exact affine parts and nearest-integer higher coefficients -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Local

open Classical Polynomial Transfer.PolynomialRows

/-- Remove only the constant and linear coefficients, leaving all higher coefficients unchanged. -/
def nonlinearPart {R : Type*} [Ring R] (P : R[X]) : R[X] :=
  P - C (P.coeff 0) - monomial 1 (P.coeff 1)

/-- Paper: `b:sp-aff`, the nonlinear part has zero constant coefficient. -/
theorem nonlinearPart_coeff_zero {R : Type*} [Ring R] (P : R[X]) : (nonlinearPart P).coeff 0 = 0 := by
  simp [nonlinearPart]

/-- Paper: `b:sp-aff`, the nonlinear part has zero linear coefficient. -/
theorem nonlinearPart_coeff_one {R : Type*} [Ring R] (P : R[X]) : (nonlinearPart P).coeff 1 = 0 := by
  simp [nonlinearPart]

/-- Paper: `b:sp-aff`, every coefficient of order at least two is retained exactly. -/
theorem nonlinearPart_coeff {R : Type*} [Ring R] (P : R[X]) {i : ℕ} (hi : 2 ≤ i) :
    (nonlinearPart P).coeff i = P.coeff i := by
  simp [nonlinearPart, coeff_C, coeff_monomial, show i ≠ 0 by omega, show 1 ≠ i by omega]

/-- Paper: `b:sp-aff`, deleting the affine terms preserves every upper degree bound at least one. -/
theorem nonlinearPart_natDegree {R : Type*} [Ring R] (P : R[X]) {s : ℕ}
    (hs : 1 ≤ s) (hP : P.natDegree ≤ s) : (nonlinearPart P).natDegree ≤ s := by
  apply (natDegree_sub_le _ _).trans
  exact max_le ((natDegree_sub_le _ _).trans (max_le hP (by simpa using Nat.zero_le s)))
    ((natDegree_monomial_le _).trans hs)

/-- Paper: `b:sp-aff`, extraction of higher terms commutes with coefficient ring maps. -/
theorem nonlinearPart_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (P : R[X]) :
    (nonlinearPart P).map f = nonlinearPart (P.map f) := by
  simp [nonlinearPart]

/-- Paper: `b:sp-aff`, extraction of higher terms commutes with subtraction. -/
theorem nonlinearPart_sub {R : Type*} [Ring R] (P Q : R[X]) :
    nonlinearPart (P - Q) = nonlinearPart P - nonlinearPart Q := by
  simp only [nonlinearPart, coeff_sub, map_sub, Polynomial.C_sub, map_sub]
  abel

/-- The higher integer coefficients, with no change made to the original real affine part. -/
def affineIntegerPart (s : ℕ) (P : ℝ[X]) : ℤ[X] := nonlinearPart (nearestIntegerPolynomial s P)

/-- The higher coefficient errors after nearest-integer subtraction. -/
def affineRemainder (s : ℕ) (P : ℝ[X]) : ℝ[X] := nonlinearPart (integerApproximationError s P)

/-- Paper: `b:sp-aff`, the decomposition leaves the exact original constant and linear coefficients
untouched. -/
theorem affineRemainder_identity (s : ℕ) (P : ℝ[X]) :
    P = C (P.coeff 0) + monomial 1 (P.coeff 1) +
      (affineIntegerPart s P).map (Int.castRingHom ℝ) + affineRemainder s P := by
  simp only [affineRemainder, affineIntegerPart, integerApproximationError, nonlinearPart_sub,
    nonlinearPart_map]
  unfold nonlinearPart
  abel

/-- Paper: `b:sp-aff`, the residual has zero affine part and the exact circle distances at higher
orders. -/
theorem affineRemainder_coeff (s : ℕ) (P : ℝ[X]) {i : ℕ} (hi : i ≤ s) :
    |(affineRemainder s P).coeff i| = if 2 ≤ i then circleNorm (P.coeff i) else 0 := by
  by_cases htwo : 2 ≤ i
  · simp only [affineRemainder, nonlinearPart_coeff _ htwo,
      integerApproximationError_coeff s P hi, if_pos htwo]
  · have cases : i = 0 ∨ i = 1 := by omega
    rcases cases with rfl | rfl <;> simp [affineRemainder, nonlinearPart_coeff_zero, nonlinearPart_coeff_one]

/-- Paper: `b:sp-aff`, both the integer higher part and the real remainder have degree at most the
original upper bound. -/
theorem affineRemainder_degrees (P : ℝ[X]) {s : ℕ} (hs : 1 ≤ s) (hP : P.natDegree ≤ s) :
    (affineIntegerPart s P).natDegree ≤ s ∧ (affineRemainder s P).natDegree ≤ s := by
  exact ⟨nonlinearPart_natDegree _ hs (nearestIntegerPolynomial_natDegree s P),
    nonlinearPart_natDegree _ hs (integerApproximationError_natDegree s P hP)⟩

/-- Paper: `b:sp-aff`, at every integer argument the affine decomposition differs only by an actual
integer. -/
theorem affineRemainder_eval_integer (s : ℕ) (P : ℝ[X]) (y : ℤ) :
    ∃ z : ℤ, P.eval (y : ℝ) = P.coeff 0 + P.coeff 1 * (y : ℝ) +
      (affineRemainder s P).eval (y : ℝ) + (z : ℝ) := by
  refine ⟨(affineIntegerPart s P).eval y, ?_⟩
  have hh := congrArg (fun Q : ℝ[X] => Q.eval (y : ℝ)) (affineRemainder_identity s P)
  have hmap : eval₂ (Int.castRingHom ℝ) (y : ℝ) (affineIntegerPart s P) =
      (((affineIntegerPart s P).eval y : ℤ) : ℝ) := eval₂_at_apply (Int.castRingHom ℝ) y
  simp only [eval_add, eval_C, eval_monomial, pow_one, eval_map, hmap] at hh
  linarith

/-- Paper: `b:sp-aff`, a uniform high-coefficient circle bound gives a uniform remainder bound on
the full real interval. -/
theorem affineRemainder_eval_le (P : ℝ[X]) {s : ℕ} (hs : 1 ≤ s) (hP : P.natDegree ≤ s)
    {delta radius x : ℝ} (hdelta : 0 ≤ delta) (hradius : 1 ≤ radius)
    (hcoeff : ∀ i, 2 ≤ i → i ≤ s → circleNorm (P.coeff i) ≤ delta) (hx : |x| ≤ radius) :
    |(affineRemainder s P).eval x| ≤ ((s : ℝ) + 1) * radius ^ s * delta := by
  apply polynomial_error_eval_le _ s (affineRemainder_degrees P hs hP).2
    (by norm_num : (0 : ℝ) < 1) hdelta hradius
  · intro i hi
    rw [affineRemainder_coeff s P hi]
    simp only [one_pow, div_one]
    split_ifs with htwo
    · exact hcoeff i htwo hi
    · exact hdelta
  · simpa only [mul_one] using hx

end GelfondSarnak.Local
