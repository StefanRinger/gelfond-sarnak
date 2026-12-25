module

public import GelfondSarnak.Transfer.OriginalExceptions
public import GelfondSarnak.Inverse.Induction

@[expose] public section

/-! Simultaneous coefficient approximation produces a genuine integer polynomial and a small
remainder. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial

/-- Round every coefficient through the actual upper degree bound. -/
def nearestIntegerPolynomial (d : ℕ) (P : ℝ[X]) : ℤ[X] :=
  ∑ i ∈ Finset.range (d + 1), monomial i (round (P.coeff i))

/-- The selected polynomial has exactly the rounded original coefficients. -/
theorem nearestIntegerPolynomial_coeff (d : ℕ) (P : ℝ[X]) {i : ℕ} (hi : i ≤ d) :
    (nearestIntegerPolynomial d P).coeff i = round (P.coeff i) := by
  simp only [nearestIntegerPolynomial, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp [Finset.mem_range, show i < d + 1 by omega]

/-- Rounding introduces no coefficient beyond the original upper degree bound. -/
theorem nearestIntegerPolynomial_natDegree (d : ℕ) (P : ℝ[X]) :
    (nearestIntegerPolynomial d P).natDegree ≤ d := by
  apply Polynomial.natDegree_sum_le_of_forall_le (Finset.range (d + 1))
  intro i hi
  exact (Polynomial.natDegree_monomial_le _).trans (by have := Finset.mem_range.mp hi; omega)

/-- The exact real polynomial left after subtracting the rounded integer polynomial. -/
def integerApproximationError (d : ℕ) (P : ℝ[X]) : ℝ[X] :=
  P - (nearestIntegerPolynomial d P).map (Int.castRingHom ℝ)

/-- The remainder coefficients have exactly the circle distance of the original coefficients. -/
theorem integerApproximationError_coeff (d : ℕ) (P : ℝ[X]) {i : ℕ} (hi : i ≤ d) :
    |(integerApproximationError d P).coeff i| = circleNorm (P.coeff i) := by
  simp only [integerApproximationError, Polynomial.coeff_sub, Polynomial.coeff_map,
    nearestIntegerPolynomial_coeff d P hi, Int.coe_castRingHom, circleNorm_eq_abs_sub_round]

/-- The error keeps the same upper degree bound as the original real polynomial. -/
theorem integerApproximationError_natDegree (d : ℕ) (P : ℝ[X]) (hP : P.natDegree ≤ d) :
    (integerApproximationError d P).natDegree ≤ d := by
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le hP
    (Polynomial.natDegree_map_le.trans (nearestIntegerPolynomial_natDegree d P)))

/-- Paper: b:sp-rows.
The proved simultaneous inverse lemma gives an actual integer polynomial,
a positive common denominator, and coefficientwise error at every order.
This is the input used when solving for an original participating row. -/
theorem integer_polynomial_approximation (d : ℕ) (delta Y eta : ℝ)
    (hdelta : 0 < delta) (hdeltaSmall : delta ≤ 1 / 8)
    (hY : (delta ^ inverseExponent d)⁻¹ ≤ Y)
    (heta : 0 ≤ eta) (hetaUpper : eta ≤ delta ^ inverseExponent d)
    (P : ℝ[X]) (hP : P.natDegree ≤ d) (sample : Finset ℤ)
    (hdense : delta * Y ≤ sample.card)
    (hsample : ∀ n ∈ sample, 0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y)
    (hnear : ∀ n ∈ sample, circleNorm (P.eval (n : ℝ)) ≤ eta) :
    ∃ (q : ℕ) (J : ℤ[X]) (E : ℝ[X]),
      1 ≤ q ∧ (q : ℝ) ≤ (delta ^ inverseExponent d)⁻¹ ∧
      C (q : ℝ) * P = J.map (Int.castRingHom ℝ) + E ∧
      J.natDegree ≤ d ∧ E.natDegree ≤ d ∧
      ∀ i ≤ d, |E.coeff i| ≤ eta * (delta ^ inverseExponent d)⁻¹ / Y ^ i := by
  obtain ⟨q, hq, hqbound, happrox⟩ := simultaneous_inverse d delta Y eta hdelta hdeltaSmall hY
    heta hetaUpper P hP sample hdense hsample hnear
  let Q : ℝ[X] := C (q : ℝ) * P
  have hQ : Q.natDegree ≤ d := (Polynomial.natDegree_C_mul_le _ _).trans hP
  refine ⟨q, nearestIntegerPolynomial d Q, integerApproximationError d Q,
    hq, hqbound, ?_, nearestIntegerPolynomial_natDegree d Q,
    integerApproximationError_natDegree d Q hQ, ?_⟩
  · dsimp [integerApproximationError, Q]
    ring
  · intro i hi
    rw [integerApproximationError_coeff d Q hi]
    simpa only [Q, Polynomial.coeff_C_mul] using happrox i hi

end
end GelfondSarnak.Transfer.PolynomialRows
