import GelfondSarnak.GRH.PolynomialHigherTypeI
import GelfondSarnak.GRH.PolynomialHigherTransfer
import GelfondSarnak.GRH.LinearPolynomialTwist

/-!
# Higher minor arcs and the complete real-polynomial twist

The genuine higher Type-I and norm Type-II estimates enter the unchanged
arithmetic-weight transfer with one fixed-degree constant. The resulting
local theorem covers all three original weights. Its signed specialization
discharges the last input of the original fixed-degree induction.
-/

set_option autoImplicit false

namespace GelfondSarnak.GRH

noncomputable section

open scoped BigOperators

/-- The common fixed-degree constant for both original arithmetic inputs. -/
def higherMinorTransferConstant (degree : ℕ) : ℝ :=
  max (higherTypeIConstant degree) (higherTypeIINormConstant degree ^ 2)

/-- Paper: a:classical-prime-minor-leading. The common transfer
constant is chosen before all scales and meets the original lower bound. -/
theorem higherMinorTransferConstant_ge_one (degree : ℕ) :
    1 ≤ higherMinorTransferConstant degree :=
  (higherTypeIConstant_ge_one degree).trans (le_max_left _ _)

/-- Paper: a:classical-prime-minor-leading. The proved original
Type-I estimate is valid for every larger common transfer constant. -/
theorem higher_minor_typeI_common (degree : ℕ) (hdegree : 2 ≤ degree)
    {scale cutoff constant : ℝ} (hscale : 3 ≤ scale) (hcutoff : 2 ≤ cutoff)
    (hconstant : higherTypeIConstant degree ≤ constant)
    (polynomial : Polynomial ℝ) (hpolynomial : polynomial.natDegree ≤ degree)
    (minor : ∀ (numerator : ℤ) (modulus : ℕ), 1 ≤ modulus → (modulus : ℝ) ≤ cutoff →
      cutoff < |polynomial.coeff degree - (numerator : ℝ) / (modulus : ℝ)| * scale ^ degree) :
    Arithmetic.TypeIEstimate scale (cutoff ^ higherTypeIBeta degree)
      (higherMinorError degree scale cutoff) constant
      (fun n => e (polynomial.eval (n : ℝ))) := by
  have hbase := higher_minor_typeI degree hdegree hscale hcutoff polynomial hpolynomial minor
  have herror := higherMinorError_nonneg degree hscale (by linarith : 1 ≤ cutoff)
  intro interval multiplier hmultiplier hmultiplierUpper
  apply (hbase interval multiplier hmultiplier hmultiplierUpper).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hconstant
      (div_nonneg (by linarith : 0 ≤ scale) (Nat.cast_nonneg multiplier))) herror

/-- Paper: a:classical-prime-minor-leading. The complete higher
local minor-arc theorem for Möbius, Liouville and von Mangoldt has no GRH
premise and no analytic input beyond its original rational exclusion. -/
theorem higher_minor_core_interval (degree : ℕ) (hdegree : 2 ≤ degree)
    {scale cutoff : ℝ} (hscale : 3 ≤ scale) (hcutoff : 2 ≤ cutoff)
    (polynomial : Polynomial ℝ) (hpolynomial : polynomial.natDegree ≤ degree)
    (minor : ∀ (numerator : ℤ) (modulus : ℕ), 1 ≤ modulus → (modulus : ℝ) ≤ cutoff →
      cutoff < |polynomial.coeff degree - (numerator : ℝ) / (modulus : ℝ)| * scale ^ degree)
    (interval : Arithmetic.SummationInterval scale)
    (weight : Targets.ArithmeticWeight) (hweight : IsProgressionWeight weight) :
    ‖∑ n ∈ interval.indices, (weight.value n : ℂ) * e (polynomial.eval (n : ℝ))‖ ≤
      20480 * higherMinorTransferConstant degree * scale *
        Real.log (2 * scale) ^ (4 * degree ^ 2 + 8) *
          cutoff ^ (-polynomialMinorExponent degree) := by
  have htypeI := higher_minor_typeI_common degree hdegree hscale hcutoff
    (le_max_left (higherTypeIConstant degree) (higherTypeIINormConstant degree ^ 2))
    polynomial hpolynomial minor
  exact higher_minor_core_interval_of_typeI degree hdegree hscale hcutoff
    (higherMinorTransferConstant_ge_one degree) (le_max_right _ _)
    polynomial hpolynomial minor htypeI interval weight hweight

/-- Paper: a:classical-prime-minor-leading. The complete local
minor-arc estimate holds on every original closed natural subinterval,
uniformly for all three arithmetic weights. -/
theorem higher_minor_core_polynomial (degree : ℕ) (hdegree : 2 ≤ degree)
    {scale : ℕ} (hscale : 3 ≤ scale) {cutoff : ℝ} (hcutoff : 2 ≤ cutoff)
    (polynomial : Polynomial ℝ) (hpolynomial : polynomial.natDegree ≤ degree)
    (minor : ∀ (numerator : ℤ) (modulus : ℕ), 1 ≤ modulus → (modulus : ℝ) ≤ cutoff →
      cutoff < |polynomial.coeff degree - (numerator : ℝ) / (modulus : ℝ)| * (scale : ℝ) ^ degree)
    (lower upper : ℕ) (hlower : scale ≤ lower) (hupper : upper < 2 * scale)
    (weight : Targets.ArithmeticWeight) (hweight : IsProgressionWeight weight) :
    ‖∑ n ∈ Finset.Icc lower upper, (weight.value n : ℂ) * e (polynomial.eval (n : ℝ))‖ ≤
      20480 * higherMinorTransferConstant degree * (scale : ℝ) *
        Real.log (2 * (scale : ℝ)) ^ (4 * degree ^ 2 + 8) *
          cutoff ^ (-polynomialMinorExponent degree) := by
  have htypeI := higher_minor_typeI_common degree hdegree
    (by exact_mod_cast hscale) hcutoff
    (le_max_left (higherTypeIConstant degree) (higherTypeIINormConstant degree ^ 2))
    polynomial hpolynomial minor
  exact higher_minor_core_polynomial_of_typeI degree hdegree hscale hcutoff
    (higherMinorTransferConstant_ge_one degree) (le_max_right _ _)
    polynomial hpolynomial minor htypeI lower upper hlower hupper weight hweight

/-- Paper: a:classical-prime-minor-leading. The complete signed
minor-arc statement has the exact original degree-dependent power and
all original interval endpoints. -/
theorem higher_minor_signed_polynomial (degree : ℕ) (hdegree : 2 ≤ degree)
    {scale : ℕ} (hscale : 3 ≤ scale) {cutoff : ℝ} (hcutoff : 2 ≤ cutoff)
    (polynomial : Polynomial ℝ) (hpolynomial : polynomial.natDegree ≤ degree)
    (minor : ∀ (numerator : ℤ) (modulus : ℕ), 1 ≤ modulus → (modulus : ℝ) ≤ cutoff →
      cutoff < |polynomial.coeff degree - (numerator : ℝ) / (modulus : ℝ)| * (scale : ℝ) ^ degree)
    (lower upper : ℕ) (hlower : scale ≤ lower) (hupper : upper < 2 * scale)
    (weight : Targets.ArithmeticWeight) (hweight : IsSignedWeight weight) :
    ‖∑ n ∈ Finset.Icc lower upper, (weight.value n : ℂ) * e (polynomial.eval (n : ℝ))‖ ≤
      20480 * higherMinorTransferConstant degree * (scale : ℝ) *
        Real.log (2 * (scale : ℝ)) ^ (4 * degree ^ 2 + 8) *
          cutoff ^ (-polynomialMinorExponent degree) :=
  higher_minor_core_polynomial degree hdegree hscale hcutoff polynomial hpolynomial
    minor lower upper hlower hupper weight (Or.inl hweight)

/-- Paper: a:classical-prime-minor-leading. Every higher-degree minor-arc estimate follows
from the Type-I/II bounds and the convolution transfer. -/
theorem higherPolynomialMinorArcInput : ProofInputs.HigherPolynomialMinorArcInput := by
  intro degree hdegree
  have hconstant : 0 < higherMinorTransferConstant degree :=
    lt_of_lt_of_le zero_lt_one (higherMinorTransferConstant_ge_one degree)
  refine ⟨20480 * higherMinorTransferConstant degree, by positivity, 4 * degree ^ 2 + 8, ?_⟩
  intro scale hscale cutoff hcutoff polynomial hpolynomial minor lower upper hlower hupper weight hweight
  exact higher_minor_signed_polynomial degree hdegree hscale hcutoff polynomial hpolynomial
    minor lower upper hlower hupper weight hweight

/-- Paper: a:polynomial-twist. Under the unchanged Dirichlet-GRH
parameter, every real polynomial of every fixed degree has the original
uniform progression power saving. All higher minor arcs are proved. -/
theorem grh_polynomialTwistEstimate_all_degrees
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet) (degree : ℕ) :
    PolynomialTwistEstimate degree :=
  grh_polynomialTwistEstimate_of_higherMinor hGRH higherPolynomialMinorArcInput degree

end

end GelfondSarnak.GRH
