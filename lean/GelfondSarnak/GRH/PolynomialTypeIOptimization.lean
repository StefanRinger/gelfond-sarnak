import GelfondSarnak.GRH.PolynomialTypeIKernel
import GelfondSarnak.GRH.PolynomialWindowChoice
import GelfondSarnak.GRH.Exponents

/-!
# Short-cutoff separation for the higher Type I estimate

The original product cutoff may be much shorter than its ambient scale.
This file separates that case before optimizing a differencing window.
For a long cutoff the rational grid and boundary budgets are monotone in
its actual length, so they can be evaluated at the chosen lower threshold.

The choice of the exponents is made in the files that use these bounds.
-/

set_option autoImplicit false

namespace GelfondSarnak.GRH

noncomputable section

/-- Paper: a:classical-product-grid.
The original rational-grid budget is nonnegative at positive integer
scales. The logarithms are kept at their actual arguments. -/
theorem rationalProductGridBudget_nonneg
    (denominator multiplier range degree : ℕ)
    (hdenominator : 1 ≤ denominator) (hrange : 1 ≤ range)
    (height : ℝ) (hheight : 0 ≤ height) :
    0 ≤ rationalProductGridBudget denominator multiplier range degree height := by
  have hrangeReal : (1 : ℝ) ≤ range := by exact_mod_cast hrange
  have hdenominatorReal : (1 : ℝ) ≤ denominator := by exact_mod_cast hdenominator
  have hrangeLog := Real.log_nonneg hrangeReal
  have hdenominatorLog := Real.log_nonneg hdenominatorReal
  unfold rationalProductGridBudget
  positivity

/-- Paper: a:classical-product-grid.
Increasing the geometric-sum length decreases the normalized rational
grid budget. This applies to the actual product cutoff before replacing
its length by an ambient scale. -/
theorem rationalProductGridBudget_height_antitone
    (denominator multiplier range degree : ℕ)
    (hdenominator : 1 ≤ denominator) (hrange : 1 ≤ range)
    {lower upper : ℝ} (hlower : 0 < lower) (horder : lower ≤ upper) :
    rationalProductGridBudget denominator multiplier range degree upper ≤
      rationalProductGridBudget denominator multiplier range degree lower := by
  have hrangeReal : (1 : ℝ) ≤ range := by exact_mod_cast hrange
  have hdenominatorReal : (1 : ℝ) ≤ denominator := by exact_mod_cast hdenominator
  have hrangePositive : (0 : ℝ) < range := by linarith
  have hrangeLog := Real.log_nonneg hrangeReal
  have hdenominatorLog := Real.log_nonneg hdenominatorReal
  have hsecond : (multiplier : ℝ) / upper ≤ (multiplier : ℝ) / lower :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hlower horder
  have hfourth : (denominator : ℝ) / ((range : ℝ) * upper) ≤
      (denominator : ℝ) / ((range : ℝ) * lower) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (mul_pos hrangePositive hlower)
      (mul_le_mul_of_nonneg_left horder hrangePositive.le)
  unfold rationalProductGridBudget
  apply mul_le_mul_of_nonneg_left
  · linarith
  · positivity

/-- Paper: a:classical-weyl-log.
The original finite-interval boundary budget decreases with its length.
No boundary error is removed when a shorter cutoff is separated. -/
theorem vdError_length_antitone (count bound : ℕ) {lower upper : ℕ}
    (hlower : 0 < lower) (horder : lower ≤ upper) :
    vdError count bound upper ≤ vdError count bound lower := by
  have hlowerReal : (0 : ℝ) < lower := by exact_mod_cast hlower
  have horderReal : (lower : ℝ) ≤ upper := by exact_mod_cast horder
  have hpower : (1 : ℝ) ≤ (2 : ℝ) ^ count := one_le_pow₀ (by norm_num)
  unfold vdError
  exact div_le_div_of_nonneg_left (by positivity) hlowerReal horderReal

/-- Paper: a:classical-prime-minor-leading.
A positive real lower threshold for the actual cutoff controls both
the boundary error and the rational grid, without rounding that threshold. -/
theorem polynomial_typeI_rational_window_long
    (approximation : ℚ) (hdenominator : 2 ≤ approximation.den)
    (alpha : ℝ)
    (happroximation : |alpha - (approximation : ℝ)| ≤
      1 / (approximation.den : ℝ) ^ 2)
    (bound count multiplier : ℕ) (hbound : 2 ≤ bound)
    (hmultiplier : 1 ≤ multiplier)
    (polynomial : Polynomial ℝ) (hdegree : polynomial.natDegree ≤ count + 2)
    (hcoefficient : polynomial.coeff (count + 2) = alpha)
    {scale : ℝ} (interval : Arithmetic.SummationInterval scale)
    (threshold : ℝ) (hthreshold : 0 < threshold)
    (hlength : threshold ≤ ((polynomialTypeIIndices interval multiplier).card : ℝ)) :
    ‖Arithmetic.typeISum (fun n => e (polynomial.eval (n : ℝ))) interval multiplier‖ ^
        (2 ^ (count + 1)) ≤
      ((polynomialTypeIIndices interval multiplier).card : ℝ) ^ (2 ^ (count + 1)) *
        (((count + 1 : ℕ) : ℝ) / (bound : ℝ) +
          6 * ((2 : ℝ) ^ (count + 1) - 1) * (bound : ℝ) / threshold +
          (2 : ℝ) ^ (count + 1) *
            Real.sqrt (rationalProductGridBudget approximation.den
              ((count + 2).factorial * multiplier ^ (count + 2))
              (bound ^ (count + 1)) (count + 1) threshold)) := by
  have hrange : 1 ≤ bound ^ (count + 1) := one_le_pow₀ (by omega)
  have hpower : (1 : ℝ) ≤ (2 : ℝ) ^ (count + 1) := one_le_pow₀ (by norm_num)
  have hboundary : vdError (count + 1) bound
      (polynomialTypeIIndices interval multiplier).card ≤
      6 * ((2 : ℝ) ^ (count + 1) - 1) * (bound : ℝ) / threshold := by
    unfold vdError
    exact div_le_div_of_nonneg_left (by positivity) hthreshold hlength
  have hgrid := rationalProductGridBudget_height_antitone
    approximation.den ((count + 2).factorial * multiplier ^ (count + 2))
    (bound ^ (count + 1)) (count + 1) (by omega) hrange hthreshold hlength
  have hroot := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hgrid)
    (by positivity : 0 ≤ (2 : ℝ) ^ (count + 1))
  apply (polynomial_typeI_rational_window approximation hdenominator alpha happroximation
    bound count multiplier hbound hmultiplier polynomial hdegree hcoefficient interval).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

/-- Paper: a:classical-prime-minor-leading.
The exact short-or-long cutoff estimate for the actual Type I sum.
The cutoff is bounded trivially below a chosen threshold; otherwise the
original rational Weyl kernel is used at that positive threshold. This
retains all intervals and does not assume a lower bound for their lengths. -/
theorem polynomial_typeI_short_or_long
    (approximation : ℚ) (hdenominator : 2 ≤ approximation.den)
    (alpha : ℝ)
    (happroximation : |alpha - (approximation : ℝ)| ≤
      1 / (approximation.den : ℝ) ^ 2)
    (bound count multiplier : ℕ) (hbound : 2 ≤ bound)
    (hmultiplier : 1 ≤ multiplier)
    (polynomial : Polynomial ℝ) (hdegree : polynomial.natDegree ≤ count + 2)
    (hcoefficient : polynomial.coeff (count + 2) = alpha)
    {scale : ℝ} (hscale : 0 ≤ scale)
    (interval : Arithmetic.SummationInterval scale)
    (threshold : ℝ) (hthreshold : 0 < threshold) :
    ‖Arithmetic.typeISum (fun n => e (polynomial.eval (n : ℝ))) interval multiplier‖ ^
        (2 ^ (count + 1)) ≤
      max (threshold ^ (2 ^ (count + 1)))
        ((2 * scale / (multiplier : ℝ)) ^ (2 ^ (count + 1)) *
          (((count + 1 : ℕ) : ℝ) / (bound : ℝ) +
            6 * ((2 : ℝ) ^ (count + 1) - 1) * (bound : ℝ) / threshold +
            (2 : ℝ) ^ (count + 1) *
              Real.sqrt (rationalProductGridBudget approximation.den
                ((count + 2).factorial * multiplier ^ (count + 2))
                (bound ^ (count + 1)) (count + 1) threshold))) := by
  by_cases hshort : ((polynomialTypeIIndices interval multiplier).card : ℝ) ≤ threshold
  · apply (pow_le_pow_left₀ (norm_nonneg _)
      ((polynomial_typeISum_norm_le_card interval multiplier polynomial).trans hshort)
      (2 ^ (count + 1))).trans
    exact le_max_left _ _
  · have hlong := polynomial_typeI_rational_window_long approximation hdenominator
      alpha happroximation bound count multiplier hbound hmultiplier
      polynomial hdegree hcoefficient interval threshold hthreshold (le_of_not_ge hshort)
    have hcard := polynomialTypeIIndices_card_le interval hscale multiplier hmultiplier
    have hpower : (1 : ℝ) ≤ (2 : ℝ) ^ (count + 1) := one_le_pow₀ (by norm_num)
    have hnonnegative : 0 ≤
        ((count + 1 : ℕ) : ℝ) / (bound : ℝ) +
          6 * ((2 : ℝ) ^ (count + 1) - 1) * (bound : ℝ) / threshold +
          (2 : ℝ) ^ (count + 1) *
            Real.sqrt (rationalProductGridBudget approximation.den
              ((count + 2).factorial * multiplier ^ (count + 2))
              (bound ^ (count + 1)) (count + 1) threshold) := by positivity
    apply (hlong.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard (2 ^ (count + 1)))
      hnonnegative)).trans
    exact le_max_right _ _

/-- Paper: a:classical-prime-minor-leading.
The printed Type I and Type II exponent reserve is strictly positive.
This numerical identity preserves the paper's final minor-arc exponent. -/
theorem higherTypeIBeta_minor_exponent (degree : ℕ) :
    higherTypeIBeta degree / (2 * (4 : ℝ) ^ degree) =
      polynomialMinorExponent degree := by
  unfold higherTypeIBeta polynomialMinorExponent
  ring

/-- Paper: a:classical-prime-minor-leading.
The higher-degree splitting parameter is positive at every allowed degree. -/
theorem higherTypeIBeta_pos (degree : ℕ) (hdegree : 1 ≤ degree) :
    0 < higherTypeIBeta degree := by
  have hd : (0 : ℝ) < degree := by exact_mod_cast (show 0 < degree by omega)
  unfold higherTypeIBeta
  positivity

/-- Paper: a:classical-prime-minor-leading.
All exponent reserves needed by the short-or-long Type I choice hold
simultaneously. The third inequality pays for the smaller long-interval
threshold, so a boundary error is not suppressed by an ambient-length
substitution. -/
theorem higher_typeI_exponent_reserves (degree : ℕ) (hdegree : 2 ≤ degree) :
    (2 * (degree : ℝ) + 1) * higherTypeIBeta degree ≤ 1 ∧
    (3 * (degree : ℝ) + 1 / 2) * higherTypeIBeta degree ≤ 1 ∧
    (2 * (degree : ℝ) * ((degree : ℝ) + 1) + (degree : ℝ) / 2) *
      higherTypeIBeta degree ≤ 1 / 4 ∧
    (degree : ℝ) * higherTypeIBeta degree ≤ 3 / 4 := by
  have hd : (2 : ℝ) ≤ degree := by exact_mod_cast hdegree
  have hdenominator : 0 < 16 * (degree : ℝ) ^ 2 := by positivity
  unfold higherTypeIBeta
  constructor
  · rw [mul_one_div]
    apply (div_le_iff₀ hdenominator).mpr
    nlinarith
  constructor
  · rw [mul_one_div]
    apply (div_le_iff₀ hdenominator).mpr
    nlinarith
  constructor
  · rw [mul_one_div]
    apply (div_le_iff₀ hdenominator).mpr
    nlinarith
  · rw [mul_one_div]
    apply (div_le_iff₀ hdenominator).mpr
    nlinarith

/-- Paper: a:classical-prime-minor-leading.
The genuine chosen window divided by the long-cutoff threshold has
exactly the remaining half-beta saving. -/
theorem higher_typeI_width_threshold_ratio
    (degree : ℕ) {scale cutoff : ℝ} (hscale : 0 < scale) (hcutoff : 0 < cutoff)
    {multiplier : ℕ} (hmultiplier : 1 ≤ multiplier) :
    (scale / (multiplier : ℝ) * cutoff ^ (-higherTypeIBeta degree)) /
        (scale / (multiplier : ℝ) * cutoff ^ (-higherTypeIBeta degree / 2)) =
      cutoff ^ (-higherTypeIBeta degree / 2) := by
  have hm : (0 : ℝ) < multiplier := by exact_mod_cast hmultiplier
  have hpower : 0 < cutoff ^ (-higherTypeIBeta degree / 2) :=
    Real.rpow_pos_of_pos hcutoff _
  have hsplit : cutoff ^ (-higherTypeIBeta degree) =
      cutoff ^ (-higherTypeIBeta degree / 2) *
        cutoff ^ (-higherTypeIBeta degree / 2) := by
    rw [← Real.rpow_add hcutoff]
    congr 1
    ring
  rw [hsplit]
  field_simp [hscale.ne', hm.ne', hpower.ne']

/-- Paper: a:classical-prime-minor-leading.
On a genuinely long actual cutoff, the floor-window boundary term has
a half-beta power saving, with its original differencing constant. -/
theorem higher_typeI_floor_boundary_bound
    (degree count : ℕ) {scale cutoff : ℝ}
    (hscale : 0 < scale) (hcutoff : 0 < cutoff)
    {multiplier length : ℕ} (hmultiplier : 1 ≤ multiplier)
    (hlength : scale / (multiplier : ℝ) *
      cutoff ^ (-higherTypeIBeta degree / 2) ≤ (length : ℝ)) :
    vdError count
        ⌊scale / (multiplier : ℝ) * cutoff ^ (-higherTypeIBeta degree)⌋₊ length ≤
      6 * ((2 : ℝ) ^ count - 1) * cutoff ^ (-higherTypeIBeta degree / 2) := by
  have hm : (0 : ℝ) < multiplier := by exact_mod_cast hmultiplier
  have hthreshold : 0 < scale / (multiplier : ℝ) *
      cutoff ^ (-higherTypeIBeta degree / 2) := by positivity
  have hlengthPositive : (0 : ℝ) < length := hthreshold.trans_le hlength
  have hwidth : 0 ≤ scale / (multiplier : ℝ) *
      cutoff ^ (-higherTypeIBeta degree) := by positivity
  have hfloor := Nat.floor_le hwidth
  have hratio :
      (⌊scale / (multiplier : ℝ) * cutoff ^ (-higherTypeIBeta degree)⌋₊ : ℝ) /
        (length : ℝ) ≤ cutoff ^ (-higherTypeIBeta degree / 2) := by
    calc
      _ ≤ (scale / (multiplier : ℝ) * cutoff ^ (-higherTypeIBeta degree)) /
          (length : ℝ) :=
        div_le_div_of_nonneg_right hfloor hlengthPositive.le
      _ ≤ (scale / (multiplier : ℝ) * cutoff ^ (-higherTypeIBeta degree)) /
          (scale / (multiplier : ℝ) * cutoff ^ (-higherTypeIBeta degree / 2)) :=
        div_le_div_of_nonneg_left hwidth hthreshold hlength
      _ = _ := higher_typeI_width_threshold_ratio degree hscale hcutoff hmultiplier
  have hpower : (1 : ℝ) ≤ (2 : ℝ) ^ count := one_le_pow₀ (by norm_num)
  have hcoefficient : 0 ≤ 6 * ((2 : ℝ) ^ count - 1) := by positivity
  unfold vdError
  calc
    _ = (6 * ((2 : ℝ) ^ count - 1)) *
        ((⌊scale / (multiplier : ℝ) * cutoff ^ (-higherTypeIBeta degree)⌋₊ : ℝ) /
          (length : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hratio hcoefficient

end

end GelfondSarnak.GRH
