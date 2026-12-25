module

public import GelfondSarnak.Transfer.PolynomialRows.Avoidance.ScalarCoefficients
public import GelfondSarnak.Geometry.Residues

@[expose] public section

/-! Actual mixed slope polynomials on arbitrary lower moduli, with the
same constant-row labels used before the multibase congruence reductions. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial

/-- The actual multibase mixed slope before reduction modulo one. -/
def multibaseSlopePolynomial (P : ℝ[X]) (m position referenceMultiplier referencePosition n b u D T target : ℝ)
    (k l : ℤ) : ℝ[X] :=
  C (b * u * D) * (C ((k : ℝ) / T) * inputSlopePolynomial P m position n +
    C ((l : ℝ) / target) * inputSlopePolynomial P referenceMultiplier referencePosition n)

/-- Paper: b:mb-slopeleading. -/
def multibaseSlopeLeading (degree : ℕ) (leading m referenceMultiplier b D T target : ℝ)
    (k l : ℤ) : ℝ :=
  degree * b * ((k : ℝ) * (leading * m ^ degree) * D / T +
    (l : ℝ) * (leading * referenceMultiplier ^ degree) * D / target)

/-- Paper: b:mb-slopedifference. -/
def multibaseDifferenceLeading (degree : ℕ) (leading m position referencePosition b D target : ℝ)
    (l : ℤ) : ℝ :=
  -(degree : ℝ) * (degree - 1 : ℕ) * b * l * leading * m ^ (degree - 1) *
    (position - referencePosition) * D / target

/-- The polynomial is exactly the mixed test of the two actual derivatives. -/
theorem multibaseSlopePolynomial_eval (P : ℝ[X])
    (m position referenceMultiplier referencePosition n b u D T target x : ℝ) (k l : ℤ) :
    (multibaseSlopePolynomial P m position referenceMultiplier referencePosition n b u D T target k l).eval x =
      (k : ℝ) * (b * D * u) * (scaledInputPolynomial P m position).derivative.eval (n + x) / T +
      (l : ℝ) * (b * D * u) * (scaledInputPolynomial P referenceMultiplier referencePosition).derivative.eval (n + x) / target := by
  simp only [multibaseSlopePolynomial, eval_mul, eval_add, eval_C,
    inputSlopePolynomial_eval]
  ring

/-- Paper: b:mb-slopeleading.
The highest coefficient is the announced actual `u β'`, with arbitrary
lower polynomial coefficients, origins, positions and lower moduli. -/
theorem multibaseSlopePolynomial_top {P : ℝ[X]} {degree : ℕ} (hdegree : 1 ≤ degree)
    (hP : P.natDegree ≤ degree)
    (m position referenceMultiplier referencePosition n b u D T target : ℝ) (k l : ℤ) :
    (multibaseSlopePolynomial P m position referenceMultiplier referencePosition n b u D T target k l).coeff
      (degree - 1) = u * multibaseSlopeLeading degree (P.coeff degree)
        m referenceMultiplier b D T target k l := by
  simp only [multibaseSlopePolynomial, coeff_C_mul, coeff_add,
    inputSlopePolynomial_top P hdegree hP, multibaseSlopeLeading]
  ring

/-- The exact derivative degree does not grow under the mixed test. -/
theorem multibaseSlopePolynomial_degree {P : ℝ[X]} {degree : ℕ}
    (hP : P.natDegree ≤ degree)
    (m position referenceMultiplier referencePosition n b u D T target : ℝ) (k l : ℤ) :
    (multibaseSlopePolynomial P m position referenceMultiplier referencePosition n b u D T target k l).natDegree ≤ degree - 1 := by
  apply (natDegree_C_mul_le _ _).trans
  apply natDegree_add_le_of_degree_le
  · exact (natDegree_C_mul_le _ _).trans (inputSlopePolynomial_natDegree P hP _ _ _)
  · exact (natDegree_C_mul_le _ _).trans (inputSlopePolynomial_natDegree P hP _ _ _)

/-- The selected common denominator provides an exact integral lift of
any of the residue identities from `b:mb-residue`. -/
theorem exists_step_residue_integer {D T R Delta : ℕ}
    (hresidue : circleNorm ((D : ℝ) / T - (Delta : ℝ) / R) = 0) :
    ∃ c : ℤ, (D : ℝ) / T = (c : ℝ) + (Delta : ℝ) / R := by
  obtain ⟨c, hc⟩ := (circleNorm_eq_zero_iff _).mp hresidue
  exact ⟨c, by linarith⟩

end
end GelfondSarnak.Transfer.PolynomialRows
