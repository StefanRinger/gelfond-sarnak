module

public import GelfondSarnak.Transfer.PolynomialRows.Multibase.NumeratorBounds

@[expose] public section

/-! Coarse original-modulus bounds pay every exact integral residue
complement, including the actual gcd multiplier and position difference. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters TestGeometry

/-- Paper: b:mb-slopeleading, b:mb-slopedifference. The common
modulus height and original return modulus pay all three actual integral
complements. -/
theorem multibase_integral_factors {N C1 omega : ℝ} (hN : 2 ≤ N)
    (M R Delta : ℕ) (c cstar positionDifference : ℤ)
    (hM : (M : ℝ) ≤ N ^ C1) (hR : (R : ℝ) ≤ N) (hDelta : Delta ≤ M)
    (hc : |(c : ℝ)| ≤ M) (hcstar : |(cstar : ℝ)| ≤ M)
    (hposition : |(positionDifference : ℝ)| ≤ N ^ (omega ^ 4)) :
    let w := R / Nat.gcd R Delta
    |(c : ℝ)| ≤ N ^ (C1 + 3 + omega ^ 4) ∧
    |(cstar : ℝ)| ≤ N ^ (C1 + 3 + omega ^ 4) ∧
    |((w : ℤ) * c + (Delta / Nat.gcd R Delta : ℕ) : ℝ)| ≤ N ^ (C1 + 3 + omega ^ 4) ∧
    |(w : ℝ) * cstar| ≤ N ^ (C1 + 3 + omega ^ 4) ∧
    |(positionDifference : ℝ) * cstar| ≤ N ^ (C1 + 3 + omega ^ 4) := by
  intro w
  have hNpos : 0 < N := by linarith
  have hNOne : 1 ≤ N := by linarith
  have hfour : 0 ≤ omega ^ 4 := by positivity
  have hwR : (w : ℝ) ≤ R := by exact_mod_cast Nat.div_le_self R (Nat.gcd R Delta)
  have hw : (w : ℝ) ≤ N := hwR.trans hR
  have hqM : ((Delta / Nat.gcd R Delta : ℕ) : ℝ) ≤ M := by
    exact_mod_cast (Nat.div_le_self Delta (Nat.gcd R Delta)).trans hDelta
  have hq : ((Delta / Nat.gcd R Delta : ℕ) : ℝ) ≤ N ^ C1 := hqM.trans hM
  have hc' := hc.trans hM
  have hcstar' := hcstar.trans hM
  have hcPower : N ^ C1 ≤ N ^ (C1 + 3 + omega ^ 4) :=
    Real.rpow_le_rpow_of_exponent_le hNOne (by linarith)
  have hproduct (a : ℤ) (ha : |(a : ℝ)| ≤ N ^ C1) :
      |(w : ℝ) * a| ≤ N ^ (C1 + 1) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg w)]
    calc
      _ ≤ N * N ^ C1 := mul_le_mul hw ha (abs_nonneg _) hNpos.le
      _ = _ := by rw [Real.rpow_add hNpos, Real.rpow_one]; ring
  refine ⟨hc'.trans hcPower, hcstar'.trans hcPower, ?_, ?_, ?_⟩
  · have hsum : |((w : ℤ) * c + (Delta / Nat.gcd R Delta : ℕ) : ℝ)| ≤
        N ^ (C1 + 1) + N ^ C1 := by
      apply (abs_add_le _ _).trans
      exact add_le_add (by simpa only [Int.cast_natCast] using hproduct c hc')
        (by simpa only [abs_of_nonneg (show (0 : ℝ) ≤ (Delta / Nat.gcd R Delta : ℕ) from Nat.cast_nonneg _)] using hq)
    have hCOne : N ^ C1 ≤ N ^ (C1 + 1) := Real.rpow_le_rpow_of_exponent_le hNOne (by linarith)
    calc
      _ ≤ 2 * N ^ (C1 + 1) := hsum.trans (by linarith)
      _ ≤ N * N ^ (C1 + 1) := mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg hNpos.le _)
      _ = N ^ (C1 + 2) := by
        calc
          _ = N ^ (1 : ℝ) * N ^ (C1 + 1) := by rw [Real.rpow_one]
          _ = N ^ (1 + (C1 + 1)) := (Real.rpow_add hNpos _ _).symm
          _ = _ := by congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hNOne (by linarith)
  · exact (hproduct cstar hcstar').trans (Real.rpow_le_rpow_of_exponent_le hNOne (by linarith))
  · rw [abs_mul]
    calc
      _ ≤ N ^ (omega ^ 4) * N ^ C1 := mul_le_mul hposition hcstar'
        (abs_nonneg _) (Real.rpow_nonneg hNpos.le _)
      _ = N ^ (C1 + omega ^ 4) := by rw [Real.rpow_add hNpos]; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hNOne (by linarith)

/-- The original position and actual radix bounds provide precisely the
extra fourth-power reserve used in the two non-small rational numerators. -/
theorem multibase_residue_factors {N alpha omega : ℝ} (hN : 1 ≤ N)
    (Q R Deltastar w : ℕ) (positionDifference : ℤ)
    (hQ : (Q : ℝ) ≤ N ^ (omega ^ 4))
    (hstar : |(Deltastar : ℝ) / R| ≤ N ^ (-(3 * alpha)))
    (hlarge : |(w : ℝ) * Deltastar / R| ≤ Q * N ^ (-(3 * alpha)))
    (hposition : |(positionDifference : ℝ)| ≤ N ^ (omega ^ 4)) :
    |(w : ℝ) * Deltastar / R| ≤ N ^ (omega ^ 4 - 3 * alpha) ∧
    |(positionDifference : ℝ) * Deltastar / R| ≤ N ^ (omega ^ 4 - 3 * alpha) := by
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hproduct : N ^ (omega ^ 4) * N ^ (-(3 * alpha)) = N ^ (omega ^ 4 - 3 * alpha) := by
    simpa only [sub_eq_add_neg] using (Real.rpow_add hNpos (omega ^ 4) (-(3 * alpha))).symm
  constructor
  · exact hlarge.trans ((mul_le_mul_of_nonneg_right hQ (Real.rpow_nonneg hNpos.le _)).trans_eq hproduct)
  · rw [mul_div_assoc, abs_mul]
    exact (mul_le_mul hposition hstar (abs_nonneg _) (Real.rpow_nonneg hNpos.le _)).trans_eq hproduct

end
end GelfondSarnak.Transfer.PolynomialRows
