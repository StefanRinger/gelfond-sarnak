module

public import GelfondSarnak.Transfer.PolynomialRows.Multibase.StaticScalarFamily
public import GelfondSarnak.Transfer.PolynomialRows.Multibase.ActualTestBudgets

@[expose] public section

/-! The defined original scalar numerators have the numerical size required
by the common original-pair counting theorem. -/
set_option autoImplicit false
open scoped BigOperators
universe u
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters TestGeometry

/-- Paper: b:mb-slopeleading, b:mb-slopedifference. All three defined
numerator branches satisfy the original counting budget simultaneously.
Only their actual elementary residue and position bounds are used. -/
theorem eventually_staticScalar_bounds {degree : ℕ} (hdegree : 2 ≤ degree)
    {lambda separation : ℝ} (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1)
    (hsep : 0 < separation) :
    ∀ᶠ N : ℝ in atTop, ∀ (Label : Type u) [Fintype Label] (H Q R Deltastar : ℕ),
      1 ≤ Q → (Q : ℝ) ≤ N ^ (testOmega degree lambda separation ^ 4) →
      ∀ (lowerHeight : Label → ℕ) (near : Label → ℕ → Prop)
        (sameGroup : Label → Bool) (position : Label → ℤ) (reference : Label)
        (modulus : Label → ℕ → ℝ) (target rho : ℝ) (Delta : Label → ℕ → ℕ),
      |(Deltastar : ℝ) / R| ≤ N ^ (-(3 * testAlpha degree lambda)) →
      ∀ (i : lowerTestFamily H Q lowerHeight near) (z : ℤ),
      |(z : ℝ)| ≤ N ^ (10 * testOmega degree lambda separation) →
      |((position i.val.label - position reference : ℤ) : ℝ)| ≤
        N ^ (testOmega degree lambda separation ^ 4) →
      ((Delta i.val.label i.val.height : ℝ) ≤ N ^ (rho / 2) →
        |(Delta i.val.label i.val.height : ℝ) / R| ≤ N ^ (-(3 * testAlpha degree lambda))) →
      (¬ (Delta i.val.label i.val.height : ℝ) ≤ N ^ (rho / 2) →
        |((R / Nat.gcd R (Delta i.val.label i.val.height) : ℕ) : ℝ) * Deltastar / R| ≤
          Q * N ^ (-(3 * testAlpha degree lambda))) →
      |(staticScalarLeft degree sameGroup position reference modulus target N rho R Deltastar Delta i.val z : ℝ) / R| ≤
        N ^ (-(5 * testAlpha degree lambda / 2)) ∧
      |(staticScalarRight degree sameGroup modulus target N rho Deltastar Delta i.val z : ℝ) / R| ≤
        N ^ (-(5 * testAlpha degree lambda / 2)) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_multibase_rational_phase_size hdegree hlambda hlambda1 hsep (degree : ℝ),
    eventually_multibase_rational_phase_size hdegree hlambda hlambda1 hsep
      (-(degree : ℝ) * ((degree - 1 : ℕ) : ℝ))] with N hN hrat hdiff
  intro Label _ H Q R Deltastar hQ hQheight lowerHeight near sameGroup position reference
    modulus target rho Delta hstar i z hz hposition hsmall hlarge
  have hf := lowerTestFamily_real_frequency_budget hN hQ hQheight lowerHeight near i
  have hlo : N ^ (-(3 * testAlpha degree lambda)) ≤
      N ^ (testOmega degree lambda separation ^ 4 - 3 * testAlpha degree lambda) :=
    Real.rpow_le_rpow_of_exponent_le hN (by nlinarith [sq_nonneg (testOmega degree lambda separation ^ 2)])
  have hzero : |((0 : ℤ) : ℝ) / R| ≤ N ^ (-(5 * testAlpha degree lambda / 2)) := by
    simp only [Int.cast_zero, zero_div, abs_zero]
    exact Real.rpow_nonneg (zero_le_one.trans hN) _
  by_cases hc : staticSlopeCancellation sameGroup modulus target i.val
  · simp only [staticScalarLeft, staticScalarRight, if_pos hc]
    refine ⟨?_, hzero⟩
    have hp := (multibase_residue_factors hN Q R Deltastar 0
      (position i.val.label - position reference) hQheight hstar
      (by simp only [Nat.cast_zero, zero_mul, zero_div, abs_zero]; positivity) hposition).2
    convert hdiff z i.val.targetFrequency
      (((position i.val.label - position reference : ℤ) : ℝ) * Deltastar / R) hz hf.2 hp using 1
    congr 1
    push_cast
    ring
  · simp only [staticScalarLeft, staticScalarRight, if_neg hc]
    by_cases hs : (Delta i.val.label i.val.height : ℝ) ≤ N ^ (rho / 2)
    · simp only [if_pos hs]
      constructor
      · convert hrat z i.val.frequency ((Delta i.val.label i.val.height : ℝ) / R)
          hz hf.1 ((hsmall hs).trans hlo) using 1
        congr 1
        push_cast
        ring
      · convert hrat z i.val.targetFrequency ((Deltastar : ℝ) / R)
          hz hf.2 (hstar.trans hlo) using 1
        congr 1
        push_cast
        ring
    · simp only [if_neg hs]
      refine ⟨?_, hzero⟩
      have hp := (multibase_residue_factors hN Q R Deltastar
        (R / Nat.gcd R (Delta i.val.label i.val.height))
        (position i.val.label - position reference) hQheight hstar (hlarge hs) hposition).1
      convert hrat z i.val.targetFrequency
        (((R / Nat.gcd R (Delta i.val.label i.val.height) : ℕ) : ℝ) * Deltastar / R)
        hz hf.2 hp using 1
      congr 1
      simp only [Int.cast_mul, Int.cast_natCast]
      ring

end
end GelfondSarnak.Transfer.PolynomialRows
