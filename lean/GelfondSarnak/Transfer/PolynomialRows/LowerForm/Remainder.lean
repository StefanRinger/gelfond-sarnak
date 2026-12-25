module

public import GelfondSarnak.Transfer.PolynomialRows.LowerForm.Coefficients

@[expose] public section

/-! A genuinely rounded integer polynomial gives the local affine congruence and a real-interval
remainder. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial

/-- The actual local remainder after rounding all coefficients to the common modulus lattice. -/
def lowerAffineRemainder (degree : ℕ) (P : ℝ[X]) (d x z : ℝ) (M : ℕ) : ℝ[X] :=
  C (M : ℝ) * integerApproximationError degree (C ((M : ℝ)⁻¹) * lowerAffineDifference P d x z)

/-- The constructed local remainder has the original polynomial degree bound. -/
theorem lowerAffineRemainder_natDegree (P : ℝ[X]) {degree : ℕ} (hdegree : 1 ≤ degree)
    (hP : P.natDegree ≤ degree) (d x z : ℝ) (M : ℕ) :
    (lowerAffineRemainder degree P d x z M).natDegree ≤ degree :=
  (natDegree_C_mul_le _ _).trans (integerApproximationError_natDegree degree _
    ((natDegree_C_mul_le _ _).trans (lowerAffineDifference_natDegree P hdegree hP d x z)))

/-- Paper: b:sp-lowform.
The rounded remainder gives an exact congruence modulo the original integer
modulus for every integer local time, not only an approximate circle identity. -/
theorem lowerAffineRemainder_congruence (P : ℝ[X]) (degree : ℕ) (d x z : ℝ)
    (M : ℕ) (hM : 1 ≤ M) (t : ℤ) :
    ∃ multiple : ℤ, P.eval (z + d * t) = P.eval (z : ℝ) + d * P.derivative.eval (x : ℝ) * t +
      (lowerAffineRemainder degree P d x z M).eval (t : ℝ) + (multiple : ℝ) * M := by
  let H := lowerAffineDifference P d x z
  let J := nearestIntegerPolynomial degree (C ((M : ℝ)⁻¹) * H)
  refine ⟨J.eval t, ?_⟩
  have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  have he : (lowerAffineRemainder degree P d x z M).eval (t : ℝ) =
      H.eval (t : ℝ) - (M : ℝ) * ((J.eval t : ℤ) : ℝ) := by
    simp only [lowerAffineRemainder, integerApproximationError, eval_mul, eval_C, eval_sub,
      integer_polynomial_eval_cast]
    dsimp only [H, J]
    field_simp
  rw [he]
  change _ = _ + _ + ((lowerAffineDifference P d x z).eval (t : ℝ) - _) + _
  rw [lowerAffineDifference_eval]
  ring

/-- A coefficient circle bound gives a bound for the constructed remainder
on the entire real interval, including noninteger local times. -/
theorem lowerAffineRemainder_eval_le (P : ℝ[X]) {degree : ℕ} (hdegree : 1 ≤ degree)
    (hP : P.natDegree ≤ degree) (d x z : ℝ) (M : ℕ)
    {E U : ℝ} (hE : 0 ≤ E) (hU : 1 ≤ U)
    (hcoefficient : ∀ k ≤ degree, circleNorm ((lowerAffineDifference P d x z).coeff k / M) ≤ E)
    {t : ℝ} (ht : |t| ≤ U) :
    |(lowerAffineRemainder degree P d x z M).eval t| ≤ (M : ℝ) * ((degree : ℝ) + 1) * U ^ degree * E := by
  let H := C ((M : ℝ)⁻¹) * lowerAffineDifference P d x z
  let error := integerApproximationError degree H
  have herror : error.natDegree ≤ degree := integerApproximationError_natDegree degree H
    ((natDegree_C_mul_le _ _).trans (lowerAffineDifference_natDegree P hdegree hP d x z))
  have hc : ∀ k ≤ degree, |error.coeff k| ≤ E / (1 : ℝ) ^ k := by
    intro k hk
    simp only [error, integerApproximationError_coeff degree H hk, H, coeff_C_mul, one_pow, div_one]
    simpa only [div_eq_mul_inv, mul_comm] using hcoefficient k hk
  have heval := polynomial_error_eval_le error degree herror (by norm_num : (0 : ℝ) < 1)
    hE hU hc (by simpa using ht)
  change |(C (M : ℝ) * error).eval t| ≤ _
  rw [eval_mul, eval_C, abs_mul, abs_of_nonneg (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
  convert mul_le_mul_of_nonneg_left heval (Nat.cast_nonneg M) using 1 <;> ring

/-- Paper: b:sp-lowform.
The actual original return constraints construct a single real remainder
polynomial, exact at every integer time and uniformly small on all real times. -/
theorem lower_affine_form_from_returns (P : ℝ[X]) (degree : ℕ) (hdegree : 1 ≤ degree)
    (hP : P.natDegree ≤ degree) (linear d M R : ℕ) (hM : 1 ≤ M) (hR : 1 ≤ R)
    (hrelation : linear * M = R * d) (x z : ℤ) (hcongruent : Int.ModEq (R : ℤ) z x)
    {V delta U : ℝ} (hV : 1 ≤ V) (hdelta : 0 ≤ delta) (hU : 1 ≤ U)
    (hx : |(x : ℝ)| ≤ V) (hz : |(z : ℝ)| ≤ V)
    (linearReturns : ∀ j, 2 ≤ j → j ≤ degree → circleNorm ((linear : ℝ) * P.coeff j) ≤ delta)
    (higherReturns : ∀ j, 2 ≤ j → j ≤ degree → ∀ k, 2 ≤ k → k ≤ j →
      circleNorm ((d : ℝ) ^ k * P.coeff j / M) ≤ delta) :
    ∃ remainder : ℝ[X], remainder.natDegree ≤ degree ∧
      (∀ t : ℤ, ∃ multiple : ℤ, P.eval ((z : ℝ) + (d : ℝ) * t) = P.eval (z : ℝ) +
        (d : ℝ) * P.derivative.eval (x : ℝ) * t + remainder.eval (t : ℝ) + (multiple : ℝ) * M) ∧
      (∀ t : ℝ, |t| ≤ U → |remainder.eval (t : ℝ)| ≤
        (M : ℝ) * ((degree : ℝ) + 1) * U ^ degree *
          (((degree : ℝ) + 1) * (2 * degree + (2 : ℝ) ^ degree) * V ^ degree * delta)) := by
  refine ⟨lowerAffineRemainder degree P d x z M,
    lowerAffineRemainder_natDegree P hdegree hP d x z M,
    lowerAffineRemainder_congruence P degree d x z M hM, ?_⟩
  intro t ht
  exact lowerAffineRemainder_eval_le P hdegree hP d x z M (by positivity) hU
    (fun k _ => lower_affine_coefficients P degree hP linear d M R hM hR hrelation x z hcongruent
      hV hdelta hx hz linearReturns higherReturns k) ht

end
end GelfondSarnak.Transfer.PolynomialRows
