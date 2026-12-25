import GelfondSarnak.Automata.ProofInputs
import GelfondSarnak.GRH.PolynomialDecomposition
import GelfondSarnak.GRH.PolynomialLogBudget
import GelfondSarnak.GRH.PolynomialBase

/-!
# The exact local major/minor alternative

The global major-arc cutoff is evaluated at `2X`. The local minor-arc
cutoff is divided by the full factor `2^degree`, as required when the
interval lies in `[X,2X)`. Small scales and small cutoffs are handled
uniformly by the actual norm-one bound.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GelfondSarnak.GRH

noncomputable section

/-- Paper: a:polynomial-twist. On a closed integer interval strictly
below the dyadic upper endpoint, the signed twisted sum has the uniform
trivial bound `2X`. -/
theorem signed_polynomial_interval_trivial (polynomial : Polynomial ℝ)
    (weight : Targets.ArithmeticWeight) (hweight : IsSignedWeight weight)
    (X lower upper : ℕ) (hupper : upper < 2 * X) :
    ‖∑ n ∈ Finset.Icc lower upper, (weight.value n : ℂ) *
      e (polynomial.eval (n : ℝ))‖ ≤ 2 * (X : ℝ) := by
  have hcard : (Finset.Icc lower upper).card ≤ 2 * X := by
    apply (Finset.card_le_card ?_).trans (show (Finset.range (2 * X)).card ≤ 2 * X by simp)
    intro n hn
    exact Finset.mem_range.mpr ((Finset.mem_Icc.mp hn).2.trans_lt hupper)
  calc
    _ ≤ ∑ _n ∈ Finset.Icc lower upper, (1 : ℝ) := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro n _
      simpa only [norm_mul, norm_e, mul_one] using signedWeight_norm_le_one weight hweight n
    _ = ((Finset.Icc lower upper).card : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast hcard

/-- Paper: a:polynomial-twist. Failure of the major-arc approximation
at `2X` implies the exact local minor-arc condition at `X` after rescaling
the cutoff by `2^degree`. -/
theorem local_minorArc_condition_of_no_major (degree : ℕ) (alpha X R : ℝ)
    (hR : 0 ≤ R)
    (hnoMajor : ¬ ∃ (numerator : ℤ) (modulus : ℕ),
      1 ≤ modulus ∧ (modulus : ℝ) ≤ R ∧
        |alpha - (numerator : ℝ) / (modulus : ℝ)| * (2 * X) ^ degree ≤ R) :
    ∀ (numerator : ℤ) (modulus : ℕ), 1 ≤ modulus →
      (modulus : ℝ) ≤ R / (2 : ℝ) ^ degree →
      R / (2 : ℝ) ^ degree <
        |alpha - (numerator : ℝ) / (modulus : ℝ)| * X ^ degree := by
  intro numerator modulus hmodulus hlocalModulus
  apply lt_of_not_ge
  intro hlocalError
  have hpower : (0 : ℝ) < (2 : ℝ) ^ degree := by positivity
  have hlocalCutoff : R / (2 : ℝ) ^ degree ≤ R :=
    div_le_self hR (one_le_pow₀ (by norm_num))
  apply hnoMajor
  refine ⟨numerator, modulus, hmodulus, hlocalModulus.trans hlocalCutoff, ?_⟩
  calc
    _ = (2 : ℝ) ^ degree *
        (|alpha - (numerator : ℝ) / (modulus : ℝ)| * X ^ degree) := by
      rw [mul_pow]
      ring
    _ ≤ (2 : ℝ) ^ degree * (R / (2 : ℝ) ^ degree) :=
      mul_le_mul_of_nonneg_left hlocalError hpower.le
    _ = R := by field_simp [hpower.ne']

/-- The unprogressed local estimate, with its constant fixed before all
coefficients, scales and interval endpoints. -/
def DyadicPolynomialTwistEstimate (degree : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
    ∀ polynomial : Polynomial ℝ, polynomial.natDegree ≤ degree →
      ∀ lower upper : ℕ, X ≤ lower → upper < 2 * X →
        ∀ weight : Targets.ArithmeticWeight, IsSignedWeight weight →
          ‖∑ n ∈ Finset.Icc lower upper, (weight.value n : ℂ) *
            e (polynomial.eval (n : ℝ))‖ ≤
              C * (2 * (X : ℝ)) ^ (1 - polynomialExponent degree)

/-- Paper: a:polynomial-twist. The preceding full progression estimate
and only the actual local minor-arc input give the next dyadic degree
bound. The rational and irrational alternatives are kept explicit. -/
theorem dyadicPolynomialTwistEstimate_succ_of_minorArcEstimate (degree : ℕ)
    (minorArc : ProofInputs.PolynomialMinorArcEstimate (degree + 1))
    (lowerDegree : PolynomialTwistEstimate degree) :
    DyadicPolynomialTwistEstimate (degree + 1) := by
  obtain ⟨majorConstant, hmajorConstant, hmajor⟩ :=
    polynomial_majorArc_power_saving degree lowerDegree
  obtain ⟨minorCoefficient, hminorCoefficient, logPower, hminor⟩ :=
    minorArc
  obtain ⟨minorConstant, hminorConstant, hminorBudget⟩ :=
    local_minorArc_power_budget degree logPower minorCoefficient hminorCoefficient
  let totalConstant : ℝ := majorConstant + minorConstant + 4 + (2 : ℝ) ^ (degree + 2)
  have htotal : 0 < totalConstant := by dsimp [totalConstant]; positivity
  refine ⟨totalConstant, htotal, ?_⟩
  intro X hX polynomial hpolynomial lower upper hlower hupper weight hweight
  have hXreal : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hNpos : 0 < 2 * (X : ℝ) := by positivity
  have hNone : 1 ≤ 2 * (X : ℝ) := by linarith
  have hNnat : 2 ≤ 2 * X := by omega
  have hexponent : 0 ≤ 1 - polynomialExponent (degree + 1) := by
    linarith [polynomialExponent_lt_half (degree + 1)]
  have hpowerOne : 1 ≤ (2 * (X : ℝ)) ^ (1 - polynomialExponent (degree + 1)) :=
    Real.one_le_rpow hNone hexponent
  have hpowerNonneg : 0 ≤ (2 * (X : ℝ)) ^ (1 - polynomialExponent (degree + 1)) :=
    zero_le_one.trans hpowerOne
  have htrivial := signed_polynomial_interval_trivial polynomial weight hweight X lower upper hupper
  have hmajorLe : majorConstant ≤ totalConstant := by
    dsimp [totalConstant]
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (degree + 2) by positivity]
  have hminorLe : minorConstant ≤ totalConstant := by
    dsimp [totalConstant]
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (degree + 2) by positivity]
  by_cases hXlarge : 3 ≤ X
  swap
  · have hsmall : (2 * (X : ℝ)) ≤ 4 := by exact_mod_cast (show 2 * X ≤ 4 by omega)
    have hfour : (4 : ℝ) ≤ totalConstant := by
      dsimp [totalConstant]
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (degree + 2) by positivity]
    exact htrivial.trans (hsmall.trans ((by nlinarith : (4 : ℝ) ≤
      4 * (2 * (X : ℝ)) ^ (1 - polynomialExponent (degree + 1))).trans
        (mul_le_mul_of_nonneg_right hfour hpowerNonneg)))
  let R : ℝ := (2 * (X : ℝ)) ^ (polynomialExponent degree / 4)
  have hR : 0 < R := Real.rpow_pos_of_pos hNpos _
  have hdenominator : (0 : ℝ) < (2 : ℝ) ^ (degree + 1) := by positivity
  by_cases hRlarge : 2 ≤ R / (2 : ℝ) ^ (degree + 1)
  swap
  · have hRupper : R < 2 * (2 : ℝ) ^ (degree + 1) :=
      (div_lt_iff₀ hdenominator).mp (lt_of_not_ge hRlarge)
    have hsmallPower : (2 * (X : ℝ)) ^ polynomialExponent (degree + 1) ≤
        (2 : ℝ) ^ (degree + 2) := by
      calc
        _ ≤ R := Real.rpow_le_rpow_of_exponent_le hNone
          (polynomialExponent_succ_le_quarter degree)
        _ ≤ 2 * (2 : ℝ) ^ (degree + 1) := hRupper.le
        _ = _ := by rw [show degree + 2 = (degree + 1) + 1 by omega, pow_succ]; ring
    have hidentity : 2 * (X : ℝ) =
        (2 * (X : ℝ)) ^ polynomialExponent (degree + 1) *
          (2 * (X : ℝ)) ^ (1 - polynomialExponent (degree + 1)) := by
      rw [← Real.rpow_add hNpos]
      simp
    have hconstantLe : (2 : ℝ) ^ (degree + 2) ≤ totalConstant := by
      dsimp [totalConstant]
      linarith
    calc
      _ ≤ 2 * (X : ℝ) := htrivial
      _ = _ := hidentity
      _ ≤ _ := mul_le_mul_of_nonneg_right (hsmallPower.trans hconstantLe) hpowerNonneg
  by_cases hhasMajor : ∃ (numerator : ℤ) (modulus : ℕ),
      1 ≤ modulus ∧ (modulus : ℝ) ≤ R ∧
        |polynomial.coeff (degree + 1) - (numerator : ℝ) / (modulus : ℝ)| *
          (2 * (X : ℝ)) ^ (degree + 1) ≤ R
  · obtain ⟨numerator, modulus, hmodulus, hmodulusR, herror⟩ := hhasMajor
    have hbound := hmajor (2 * X) hNnat (polynomialLowerPart polynomial degree)
      (natDegree_polynomialLowerPart_le polynomial degree hpolynomial)
      modulus hmodulus (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hmodulusR)
      numerator (polynomial.coeff (degree + 1) - (numerator : ℝ) / (modulus : ℝ))
      (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using herror)
      lower upper (by omega) (by omega) weight hweight
    have hconverted : ‖∑ n ∈ Finset.Icc lower upper, (weight.value n : ℂ) *
        e (polynomial.eval (n : ℝ))‖ ≤
        majorConstant * (2 * (X : ℝ)) ^ (1 - polynomialExponent (degree + 1)) := by
      simpa only [← polynomial_eval_rational_split polynomial degree numerator modulus,
        Nat.cast_mul, Nat.cast_ofNat] using hbound
    exact hconverted.trans (mul_le_mul_of_nonneg_right hmajorLe hpowerNonneg)
  · have hcondition := local_minorArc_condition_of_no_major (degree + 1)
      (polynomial.coeff (degree + 1)) (X : ℝ) R hR.le hhasMajor
    have hbound := hminor X hXlarge (R / (2 : ℝ) ^ (degree + 1)) hRlarge
      polynomial hpolynomial hcondition lower upper hlower hupper weight hweight
    have hbudget := hminorBudget (X : ℝ) hXreal
    exact (hbound.trans hbudget).trans
      (mul_le_mul_of_nonneg_right hminorLe hpowerNonneg)

/-- Paper: a:polynomial-twist. The dyadic successor step; the proof uses only the indicated
degree. -/
theorem dyadicPolynomialTwistEstimate_succ
    (minorArc : ProofInputs.PolynomialMinorArcInput) (degree : ℕ)
    (lowerDegree : PolynomialTwistEstimate degree) :
    DyadicPolynomialTwistEstimate (degree + 1) :=
  dyadicPolynomialTwistEstimate_succ_of_minorArcEstimate degree
    (minorArc (degree + 1) (by omega)) lowerDegree

end
end GelfondSarnak.GRH
