import GelfondSarnak.GRH.LinearMinorTransfer
import GelfondSarnak.GRH.LinearMinorTypeII
import GelfondSarnak.Automata.ProofInputs

/-! # The proved linear minor-arc estimate -/

set_option autoImplicit false

namespace GelfondSarnak.GRH

noncomputable section

open scoped BigOperators

/-- Paper: a:linear-minor. The actual signed linear minor-arc estimate
with the printed exponent `1/32`, arbitrary constant phase and endpoints,
and an explicit absolute constant. It has no GRH hypothesis. -/
theorem linear_minor_signed_polynomial {X : ℕ} (hX : 3 ≤ X)
    {R : ℝ} (hR : 2 ≤ R) (polynomial : Polynomial ℝ)
    (hdegree : polynomial.natDegree ≤ 1)
    (minor : ∀ (numerator : ℤ) (modulus : ℕ), 1 ≤ modulus → (modulus : ℝ) ≤ R →
      R < |polynomial.coeff 1 - (numerator : ℝ) / (modulus : ℝ)| * (X : ℝ))
    (lower upper : ℕ) (hlower : X ≤ lower) (hupper : upper < 2 * X)
    (weight : Targets.ArithmeticWeight) (hweight : IsSignedWeight weight) :
    ‖∑ n ∈ Finset.Icc lower upper, (weight.value n : ℂ) *
        e (polynomial.eval (n : ℝ))‖ ≤
      41943040 * (X : ℝ) * Real.log (2 * (X : ℝ)) ^ 8 * R ^ (-1 / 32 : ℝ) := by
  have htypeII := linear_minor_typeII (beta := polynomial.coeff 0)
    (by exact_mod_cast hX) hR minor
  convert linear_minor_polynomial_of_typeII hX (by linarith) (by norm_num : (1 : ℝ) ≤ 2048)
    polynomial hdegree minor htypeII lower upper hlower hupper weight hweight using 1 <;> ring

/-- Paper: a:linear-minor. Degree one of the precise local minor-arc
interface is discharged, independently of GRH and of every higher-degree
minor-arc input. The interface uses the weaker saving `1/128`. -/
theorem polynomialMinorArcInput_one :
    ∃ C : ℝ, 0 < C ∧ ∃ logPower : ℕ,
      ∀ X : ℕ, 3 ≤ X → ∀ R : ℝ, 2 ≤ R →
        ∀ polynomial : Polynomial ℝ, polynomial.natDegree ≤ 1 →
          (∀ (numerator : ℤ) (modulus : ℕ), 1 ≤ modulus → (modulus : ℝ) ≤ R →
            R < |polynomial.coeff 1 - (numerator : ℝ) / (modulus : ℝ)| * (X : ℝ) ^ 1) →
          ∀ lower upper : ℕ, X ≤ lower → upper < 2 * X →
            ∀ weight : Targets.ArithmeticWeight, IsSignedWeight weight →
              ‖∑ n ∈ Finset.Icc lower upper, (weight.value n : ℂ) *
                e (polynomial.eval (n : ℝ))‖ ≤
                C * (X : ℝ) * Real.log (2 * (X : ℝ)) ^ logPower *
                  R ^ (-polynomialMinorExponent 1) := by
  refine ⟨41943040, by norm_num, 8, ?_⟩
  intro X hX R hR polynomial hdegree minor lower upper hlower hupper weight hweight
  have hminor : ∀ (numerator : ℤ) (modulus : ℕ), 1 ≤ modulus → (modulus : ℝ) ≤ R →
      R < |polynomial.coeff 1 - (numerator : ℝ) / (modulus : ℝ)| * (X : ℝ) := by
    simpa only [pow_one] using minor
  apply (linear_minor_signed_polynomial hX hR polynomial hdegree hminor
    lower upper hlower hupper weight hweight).trans
  apply mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ R)
  norm_num [polynomialMinorExponent]

end

end GelfondSarnak.GRH
