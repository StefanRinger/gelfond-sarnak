module

public import GelfondSarnak.Transfer.PolynomialRows.Avoidance.PhaseCoefficientBounds

@[expose] public section

/-! Exact cancellation of the highest multibase slope coefficient leaves
the position-difference coefficient, including the quadratic constant case. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial

/-- The nonzero leading factors can be cancelled before any reduction
modulo one, leaving an exact relation between the two lower moduli. -/
theorem multibaseSlopeLeading_same_group_zero {degree : ℕ} (hdegree : 1 ≤ degree)
    {leading m b D T target : ℝ} {k l : ℤ}
    (hleading : leading ≠ 0) (hm : m ≠ 0) (hb : b ≠ 0) (hD : D ≠ 0)
    (hzero : multibaseSlopeLeading degree leading m m b D T target k l = 0) :
    (k : ℝ) / T + (l : ℝ) / target = 0 := by
  have hd : (degree : ℝ) ≠ 0 := by exact_mod_cast (show degree ≠ 0 by omega)
  have heq : multibaseSlopeLeading degree leading m m b D T target k l =
      ((degree : ℝ) * b * leading * m ^ degree * D) * ((k : ℝ) / T + (l : ℝ) / target) := by
    unfold multibaseSlopeLeading
    ring
  rw [heq] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left (by positivity)

/-- Exact rational cancellation removes the complete leading degree in
the actual multibase mixed slope polynomial. -/
theorem multibaseSlopePolynomial_cancelled_degree (P : ℝ[X]) {degree : ℕ}
    (hdegree : 2 ≤ degree) (hP : P.natDegree ≤ degree)
    (m position referencePosition n b u D T target : ℝ) (k l : ℤ)
    (hcancel : (k : ℝ) / T + (l : ℝ) / target = 0) :
    (multibaseSlopePolynomial P m position m referencePosition n b u D T target k l).natDegree ≤ degree - 2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro index hindex
  by_cases hi : index = degree - 1
  · subst index
    rw [multibaseSlopePolynomial_top (by omega) hP]
    have heq : multibaseSlopeLeading degree (P.coeff degree) m m b D T target k l =
        ((degree : ℝ) * b * P.coeff degree * m ^ degree * D) *
          ((k : ℝ) / T + (l : ℝ) / target) := by
      unfold multibaseSlopeLeading
      ring
    rw [heq, hcancel, mul_zero, mul_zero]
  · exact coeff_eq_zero_of_natDegree_lt
      ((multibaseSlopePolynomial_degree hP m position m referencePosition n b u D T target k l).trans_lt (by omega))

/-- Paper: b:mb-slopedifference.
The next original coefficient and the interval origin cancel completely;
the actual next slope coefficient is the announced position difference. -/
theorem multibaseSlopePolynomial_cancelled_next (P : ℝ[X]) {degree : ℕ}
    (hdegree : 2 ≤ degree) (hP : P.natDegree ≤ degree)
    (m position referencePosition n b u D T target : ℝ) (k l : ℤ)
    (hcancel : (k : ℝ) / T + (l : ℝ) / target = 0) :
    (multibaseSlopePolynomial P m position m referencePosition n b u D T target k l).coeff (degree - 2) =
      u * multibaseDifferenceLeading degree (P.coeff degree) m position referencePosition b D target l := by
  have hscale : (k : ℝ) / T = -((l : ℝ) / target) := by linarith
  simp only [multibaseSlopePolynomial, coeff_C_mul, coeff_add]
  rw [hscale]
  have heq : b * u * D * (-((l : ℝ) / target) * (inputSlopePolynomial P m position n).coeff (degree - 2) +
      (l : ℝ) / target * (inputSlopePolynomial P m referencePosition n).coeff (degree - 2)) =
      b * u * D * ((l : ℝ) / target) * ((inputSlopePolynomial P m referencePosition n).coeff (degree - 2) -
        (inputSlopePolynomial P m position n).coeff (degree - 2)) := by ring
  rw [heq, inputSlopePolynomial_next_difference P hdegree hP]
  unfold multibaseDifferenceLeading
  ring

/-- Paper: b:mb-slopedifference.
For quadratic input the mixed phase under exact same-group cancellation
is constant in the local variable, with its exact retained coefficient. -/
theorem multibase_quadratic_cancelled_slope (P : ℝ[X]) (hP : P.natDegree ≤ 2)
    (m position referencePosition n b u D T target x : ℝ) (k l : ℤ)
    (hcancel : (k : ℝ) / T + (l : ℝ) / target = 0) :
    (multibaseSlopePolynomial P m position m referencePosition n b u D T target k l).eval x =
      u * multibaseDifferenceLeading 2 (P.coeff 2) m position referencePosition b D target l := by
  have hdeg := multibaseSlopePolynomial_cancelled_degree P (by norm_num : 2 ≤ 2) hP
    m position referencePosition n b u D T target k l hcancel
  have hcoeff := multibaseSlopePolynomial_cancelled_next P (by norm_num : 2 ≤ 2) hP
    m position referencePosition n b u D T target k l hcancel
  norm_num only [Nat.reduceSub] at hdeg hcoeff
  rw [eq_C_of_natDegree_le_zero hdeg, eval_C, hcoeff]

/-- Nonzero real monomials of positive degree are injective on the original
natural multiplier interval, even when the interval starts at zero. -/
theorem nat_monomial_injective {degree : ℕ} (hdegree : 1 ≤ degree)
    {a c : ℝ} (ha : a ≠ 0) : Function.Injective (fun n : ℕ => a * (n : ℝ) ^ degree + c) := by
  intro n m hnm
  have hpow : (n : ℝ) ^ degree = (m : ℝ) ^ degree := by
    apply mul_left_cancel₀ ha
    linarith
  have hreal := (pow_left_inj₀ (Nat.cast_nonneg n : (0 : ℝ) ≤ _) (Nat.cast_nonneg m)
    (show degree ≠ 0 by omega)).mp hpow
  exact_mod_cast hreal

/-- Paper: b:sp-avoid, b:mb-slopeleading.
For every fixed first multiplier a nontrivial exact cancellation excludes
at most one second multiplier per test on the original finite interval. -/
theorem exact_scalar_cancellation_count {degree : ℕ} (hdegree : 1 ≤ degree)
    {a c : ℝ} (ha : a ≠ 0) (indices : Finset ℕ) :
    ((indices.filter fun n : ℕ => a * (n : ℝ) ^ degree + c = 0).card : ℕ) ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro n hn m hm
  exact nat_monomial_injective hdegree ha
    ((Finset.mem_filter.mp hn).2.trans (Finset.mem_filter.mp hm).2.symm)

end
end GelfondSarnak.Transfer.PolynomialRows
