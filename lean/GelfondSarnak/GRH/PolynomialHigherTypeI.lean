import GelfondSarnak.GRH.PolynomialTypeINormBudget

/-! # The actual higher Type I minor-arc estimate

The free Weyl window is chosen at the original dyadic scale, while
short product cutoffs use their genuine cardinality. Every multiplier,
interval endpoint and real lower coefficient remains unrestricted.
-/

set_option autoImplicit false

namespace GelfondSarnak.GRH

noncomputable section

/-- The fixed-degree constant in the unchanged Type I transfer input. -/
def higherTypeIConstant (degree : ℕ) : ℝ := 2 * higherTypeIPowerConstant degree

/-- Paper: a:classical-prime-minor-leading.
The common Type I constant is admissible at every fixed degree. -/
theorem higherTypeIConstant_ge_one (degree : ℕ) : 1 ≤ higherTypeIConstant degree := by
  have h := higherTypeIPowerConstant_ge_one degree
  unfold higherTypeIConstant
  linarith

/-- Paper: a:classical-prime-minor-leading.
The complete higher Type I estimate holds on all original product
cutoffs, with the printed splitting exponent and common Type I/II error.
 GRH is not used. -/
theorem higher_minor_typeI (degree : ℕ) (hdegree : 2 ≤ degree)
    {scale cutoff : ℝ} (hscale : 3 ≤ scale) (hcutoff : 2 ≤ cutoff)
    (polynomial : Polynomial ℝ) (hpolynomial : polynomial.natDegree ≤ degree)
    (minor : ∀ (numerator : ℤ) (modulus : ℕ), 1 ≤ modulus → (modulus : ℝ) ≤ cutoff →
      cutoff < |polynomial.coeff degree - (numerator : ℝ) / (modulus : ℝ)| * scale ^ degree) :
    Arithmetic.TypeIEstimate scale (cutoff ^ higherTypeIBeta degree)
      (higherMinorError degree scale cutoff) (higherTypeIConstant degree)
      (fun n => e (polynomial.eval (n : ℝ))) := by
  have hs : 0 < scale := by linarith
  have hr : 0 < cutoff := by linarith
  have hrOne : 1 ≤ cutoff := by linarith
  have hcutoffScale := higher_minor_cutoff_lt_scale degree hs.le hrOne minor
  obtain ⟨approximation, hdenominatorLower, hdenominatorUpper, happroximation⟩ :=
    higher_minor_exists_approximation degree hs hrOne minor
  have hdenominator : 2 ≤ approximation.den := by
    exact_mod_cast (show (2 : ℝ) ≤ approximation.den by linarith)
  intro interval multiplier hmultiplier hmultiplierU
  have hm : (0 : ℝ) < multiplier := by exact_mod_cast (show 0 < multiplier by omega)
  have hmultiplierCutoff : (multiplier : ℝ) ≤ cutoff ^ (2 * higherTypeIBeta degree) := by
    have heq : (cutoff ^ higherTypeIBeta degree) ^ 2 =
        cutoff ^ (2 * higherTypeIBeta degree) := by
      rw [← Real.rpow_mul_natCast hr.le]
      norm_num
      congr 1
      ring
    rwa [heq] at hmultiplierU
  let window := ⌊scale / (multiplier : ℝ) * cutoff ^ (-higherTypeIBeta degree)⌋₊
  let threshold := scale / (multiplier : ℝ) * cutoff ^ (-higherTypeIBeta degree / 2)
  have hwindow := higher_typeI_window_parameters degree (by omega) scale cutoff
    hscale hrOne hcutoffScale.le multiplier hmultiplier hmultiplierCutoff
  change 2 ≤ window ∧ _ at hwindow
  have hthreshold : 0 < threshold := by dsimp only [threshold]; positivity
  let count := degree - 2
  have hcount : count + 2 = degree := by dsimp only [count]; omega
  have hcountOne : count + 1 = degree - 1 := by dsimp only [count]; omega
  have hsum := polynomial_typeI_short_or_long approximation hdenominator
    (polynomial.coeff degree) happroximation window count multiplier hwindow.1 hmultiplier
    polynomial (by simpa only [hcount] using hpolynomial) (by rw [hcount])
    hs.le interval threshold hthreshold
  rw [hcount, hcountOne] at hsum
  have hkernel := higher_typeI_kernel_budget degree multiplier approximation.den
    hdegree hmultiplier hscale hrOne hcutoffScale.le hmultiplierCutoff
    hdenominatorLower.le hdenominatorUpper
  have hsumPower :
      ‖Arithmetic.typeISum (fun n => e (polynomial.eval (n : ℝ))) interval multiplier‖ ^
          (2 ^ (degree - 1)) ≤
        (2 * scale / (multiplier : ℝ)) ^ (2 ^ (degree - 1)) *
          (higherTypeIPowerConstant degree * Real.log (2 * scale) ^ (4 * degree ^ 2) *
            cutoff ^ (-higherTypeIBeta degree / 2)) := by
    apply hsum.trans
    apply max_le
    · exact higher_typeI_short_power_budget degree (by omega) hscale hrOne hmultiplier
    · exact mul_le_mul_of_nonneg_left hkernel (by positivity)
  have htrivial := (polynomial_typeISum_norm_le_card interval multiplier polynomial).trans
    (polynomialTypeIIndices_card_le interval hs.le multiplier hmultiplier)
  have hroot := higher_typeI_root_from_power degree (by omega) hscale hrOne
    (higherTypeIPowerConstant_ge_one degree) (norm_nonneg _) (by positivity)
    htrivial hsumPower
  unfold higherTypeIConstant
  convert hroot using 1 <;> ring

end

end GelfondSarnak.GRH
