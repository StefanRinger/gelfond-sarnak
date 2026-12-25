import GelfondSarnak.GRH.PolynomialHigherTypeII
import GelfondSarnak.Arithmetic.WeightTransfer

/-!
# Arithmetic-weight transfer after the higher Type-II proof

The true higher Type-II estimate is supplied by its proved kernel chain. The Type-I estimate is an
explicit premise of the assembly lemmas, rather than an assumed weighted minor-arc conclusion.
-/

set_option autoImplicit false

namespace GelfondSarnak.GRH

noncomputable section

open scoped BigOperators

/-- Paper: a:classical-prime-minor-leading. The genuine higher
Type-II estimate enters any larger common arithmetic-transfer constant. -/
theorem higher_minor_typeII_common (degree : ℕ) (hdegree : 2 ≤ degree)
    {scale cutoff constant : ℝ} (hscale : 3 ≤ scale) (hcutoff : 2 ≤ cutoff)
    (hconstant : higherTypeIINormConstant degree ^ 2 ≤ constant)
    (polynomial : Polynomial ℝ) (hpolynomial : polynomial.natDegree ≤ degree)
    (minor : ∀ (numerator : ℤ) (modulus : ℕ), 1 ≤ modulus → (modulus : ℝ) ≤ cutoff →
      cutoff < |polynomial.coeff degree - (numerator : ℝ) / (modulus : ℝ)| * scale ^ degree) :
    Arithmetic.TypeIIEstimate scale (cutoff ^ higherTypeIBeta degree)
      (higherMinorError degree scale cutoff) constant
      (fun n => e (polynomial.eval (n : ℝ))) := by
  have hbase := higher_minor_typeII degree hdegree hscale hcutoff polynomial hpolynomial minor
  have hsqrt := Real.sqrt_le_sqrt hconstant
  have herror := higherMinorError_nonneg degree hscale (by linarith : 1 ≤ cutoff)
  intro interval M Y hM hY hMCutoff hYCutoff hproductLower hproductUpper a b ha
  apply (hbase interval M Y hM hY hMCutoff hYCutoff hproductLower hproductUpper a b ha).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsqrt (Nat.cast_nonneg M)) (Real.sqrt_nonneg _))
      herror) (Real.sqrt_nonneg _)

/-- Paper: a:classical-prime-minor-leading. The actual common
convolution transfer turns a local higher Type-I estimate and the proved
higher norm Type II into the original local minor-arc bound for all
three arithmetic weights. -/
theorem higher_minor_core_interval_of_typeI (degree : ℕ) (hdegree : 2 ≤ degree)
    {scale cutoff constant : ℝ} (hscale : 3 ≤ scale) (hcutoff : 2 ≤ cutoff)
    (hconstant : 1 ≤ constant)
    (hconstantII : higherTypeIINormConstant degree ^ 2 ≤ constant)
    (polynomial : Polynomial ℝ) (hpolynomial : polynomial.natDegree ≤ degree)
    (minor : ∀ (numerator : ℤ) (modulus : ℕ), 1 ≤ modulus → (modulus : ℝ) ≤ cutoff →
      cutoff < |polynomial.coeff degree - (numerator : ℝ) / (modulus : ℝ)| * scale ^ degree)
    (typeI : Arithmetic.TypeIEstimate scale (cutoff ^ higherTypeIBeta degree)
      (higherMinorError degree scale cutoff) constant
      (fun n => e (polynomial.eval (n : ℝ))))
    (interval : Arithmetic.SummationInterval scale)
    (weight : Targets.ArithmeticWeight) (hweight : IsProgressionWeight weight) :
    ‖∑ n ∈ interval.indices, (weight.value n : ℂ) * e (polynomial.eval (n : ℝ))‖ ≤
      20480 * constant * scale * Real.log (2 * scale) ^ (4 * degree ^ 2 + 8) *
        cutoff ^ (-polynomialMinorExponent degree) := by
  have hs : 0 < scale := by linarith
  have hr : 0 < cutoff := by linarith
  have hminorScale := higher_minor_cutoff_lt_scale degree hs.le (by linarith) minor
  have hparameters := higher_minor_parameter_bounds degree (by omega)
    hscale (by linarith) hminorScale.le
  have htypeII := higher_minor_typeII_common degree hdegree hscale hcutoff hconstantII
    polynomial hpolynomial minor
  have hcore : weight = .moebius ∨ weight = .liouville ∨ weight = .vonMangoldt := by
    rcases hweight with hsigned | hvonMangoldt
    · rcases hsigned with hmoebius | hliouville
      · exact Or.inl hmoebius
      · exact Or.inr (Or.inl hliouville)
    · exact Or.inr (Or.inr hvonMangoldt)
  have h := Arithmetic.core_weight_transfer hscale hparameters.1 hparameters.2.1
    hparameters.2.2 hconstant (fun n => (norm_e _).le) typeI htypeII interval weight hcore
  change ‖∑ n ∈ interval.indices, (weight.value n : ℂ) * e (polynomial.eval (n : ℝ))‖ ≤ _ at h
  have hlog := linear_minor_log_one_le hscale
  have htransferNonnegative : 0 ≤ Arithmetic.transferLog scale :=
    zero_le_one.trans (Arithmetic.transferLog_one_le (by linarith))
  have htransferPower := pow_le_pow_left₀ htransferNonnegative
    (Arithmetic.transferLog_le_four_log (by linarith : 1 ≤ scale)) 5
  have herror := higherMinorError_nonneg degree hscale (by linarith : 1 ≤ cutoff)
  have hlogs : Real.log (2 * scale) ^ (4 * degree ^ 2 + 5) ≤
      Real.log (2 * scale) ^ (4 * degree ^ 2 + 8) :=
    pow_le_pow_right₀ hlog (by omega)
  have hgamma : 0 ≤ polynomialMinorExponent degree := by
    unfold polynomialMinorExponent
    positivity
  have hcutoffPower : cutoff ^ (-2 * polynomialMinorExponent degree) ≤
      cutoff ^ (-polynomialMinorExponent degree) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
  calc
    _ ≤ 20 * constant * scale * higherMinorError degree scale cutoff * Arithmetic.transferLog scale ^ 5 := h
    _ ≤ 20 * constant * scale * higherMinorError degree scale cutoff * (4 * Real.log (2 * scale)) ^ 5 :=
      mul_le_mul_of_nonneg_left htransferPower (by positivity)
    _ = 20480 * constant * scale * Real.log (2 * scale) ^ (4 * degree ^ 2 + 5) *
        cutoff ^ (-2 * polynomialMinorExponent degree) := by
      rw [pow_add, higherMinorError]
      ring
    _ ≤ 20480 * constant * scale * Real.log (2 * scale) ^ (4 * degree ^ 2 + 8) *
        cutoff ^ (-2 * polynomialMinorExponent degree) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlogs (by positivity)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hcutoffPower (by positivity)

/-- Paper: a:classical-prime-minor-leading. Restricting the original
three-weight interval theorem to the two signed weights gives the precise
input used by the polynomial-twist induction. -/
theorem higher_minor_signed_interval_of_typeI (degree : ℕ) (hdegree : 2 ≤ degree)
    {scale cutoff constant : ℝ} (hscale : 3 ≤ scale) (hcutoff : 2 ≤ cutoff)
    (hconstant : 1 ≤ constant)
    (hconstantII : higherTypeIINormConstant degree ^ 2 ≤ constant)
    (polynomial : Polynomial ℝ) (hpolynomial : polynomial.natDegree ≤ degree)
    (minor : ∀ (numerator : ℤ) (modulus : ℕ), 1 ≤ modulus → (modulus : ℝ) ≤ cutoff →
      cutoff < |polynomial.coeff degree - (numerator : ℝ) / (modulus : ℝ)| * scale ^ degree)
    (typeI : Arithmetic.TypeIEstimate scale (cutoff ^ higherTypeIBeta degree)
      (higherMinorError degree scale cutoff) constant
      (fun n => e (polynomial.eval (n : ℝ))))
    (interval : Arithmetic.SummationInterval scale)
    (weight : Targets.ArithmeticWeight) (hweight : IsSignedWeight weight) :
    ‖∑ n ∈ interval.indices, (weight.value n : ℂ) * e (polynomial.eval (n : ℝ))‖ ≤
      20480 * constant * scale * Real.log (2 * scale) ^ (4 * degree ^ 2 + 8) *
        cutoff ^ (-polynomialMinorExponent degree) :=
  higher_minor_core_interval_of_typeI degree hdegree hscale hcutoff hconstant
    hconstantII polynomial hpolynomial minor typeI interval weight (Or.inl hweight)

/-- Paper: a:classical-prime-minor-leading. The original closed
natural interval endpoints fit the completed higher Type-II transfer,
with only the displayed local Type-I premise remaining. -/
theorem higher_minor_core_polynomial_of_typeI (degree : ℕ) (hdegree : 2 ≤ degree)
    {scale : ℕ} (hscale : 3 ≤ scale) {cutoff constant : ℝ} (hcutoff : 2 ≤ cutoff)
    (hconstant : 1 ≤ constant)
    (hconstantII : higherTypeIINormConstant degree ^ 2 ≤ constant)
    (polynomial : Polynomial ℝ) (hpolynomial : polynomial.natDegree ≤ degree)
    (minor : ∀ (numerator : ℤ) (modulus : ℕ), 1 ≤ modulus → (modulus : ℝ) ≤ cutoff →
      cutoff < |polynomial.coeff degree - (numerator : ℝ) / (modulus : ℝ)| * (scale : ℝ) ^ degree)
    (typeI : Arithmetic.TypeIEstimate (scale : ℝ) (cutoff ^ higherTypeIBeta degree)
      (higherMinorError degree scale cutoff) constant
      (fun n => e (polynomial.eval (n : ℝ))))
    (lower upper : ℕ) (hlower : scale ≤ lower) (hupper : upper < 2 * scale)
    (weight : Targets.ArithmeticWeight) (hweight : IsProgressionWeight weight) :
    ‖∑ n ∈ Finset.Icc lower upper, (weight.value n : ℂ) * e (polynomial.eval (n : ℝ))‖ ≤
      20480 * constant * (scale : ℝ) * Real.log (2 * (scale : ℝ)) ^ (4 * degree ^ 2 + 8) *
        cutoff ^ (-polynomialMinorExponent degree) := by
  let interval : Arithmetic.SummationInterval (scale : ℝ) :=
    { indices := Finset.Icc lower upper
      orderConnected := by simpa using (Set.ordConnected_Icc : Set.OrdConnected (Set.Icc lower upper))
      lower := by
        intro n hn
        exact_mod_cast hlower.trans (Finset.mem_Icc.mp hn).1
      upper := by
        intro n hn
        exact_mod_cast (Finset.mem_Icc.mp hn).2.trans_lt hupper }
  exact higher_minor_core_interval_of_typeI degree hdegree (by exact_mod_cast hscale)
    hcutoff hconstant hconstantII polynomial hpolynomial minor typeI interval weight hweight

/-- Paper: a:classical-prime-minor-leading. The signed-weight
specialization on the original closed natural interval is the exact
local statement required by the unchanged all-degree induction. -/
theorem higher_minor_signed_polynomial_of_typeI (degree : ℕ) (hdegree : 2 ≤ degree)
    {scale : ℕ} (hscale : 3 ≤ scale) {cutoff constant : ℝ} (hcutoff : 2 ≤ cutoff)
    (hconstant : 1 ≤ constant)
    (hconstantII : higherTypeIINormConstant degree ^ 2 ≤ constant)
    (polynomial : Polynomial ℝ) (hpolynomial : polynomial.natDegree ≤ degree)
    (minor : ∀ (numerator : ℤ) (modulus : ℕ), 1 ≤ modulus → (modulus : ℝ) ≤ cutoff →
      cutoff < |polynomial.coeff degree - (numerator : ℝ) / (modulus : ℝ)| * (scale : ℝ) ^ degree)
    (typeI : Arithmetic.TypeIEstimate (scale : ℝ) (cutoff ^ higherTypeIBeta degree)
      (higherMinorError degree scale cutoff) constant
      (fun n => e (polynomial.eval (n : ℝ))))
    (lower upper : ℕ) (hlower : scale ≤ lower) (hupper : upper < 2 * scale)
    (weight : Targets.ArithmeticWeight) (hweight : IsSignedWeight weight) :
    ‖∑ n ∈ Finset.Icc lower upper, (weight.value n : ℂ) * e (polynomial.eval (n : ℝ))‖ ≤
      20480 * constant * (scale : ℝ) * Real.log (2 * (scale : ℝ)) ^ (4 * degree ^ 2 + 8) *
        cutoff ^ (-polynomialMinorExponent degree) :=
  higher_minor_core_polynomial_of_typeI degree hdegree hscale hcutoff hconstant
    hconstantII polynomial hpolynomial minor typeI lower upper hlower hupper weight (Or.inl hweight)

end

end GelfondSarnak.GRH
