module

public import GelfondSarnak.Transfer.PolynomialRows.Slopes.Exponents

@[expose] public section

/-! The exact polynomial slope has its full interval Weyl bound, with every
leading multiplier certified by the original small-multiple separation. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters

/-- Interval Weyl includes degree one through the exact geometric estimate. -/
theorem interval_polynomial_weyl_all_degrees {k B L : ℕ} (hk : 1 ≤ k)
    (hB : 0 < B) (hL : 0 < L) (P : ℝ[X]) (hP : P.natDegree ≤ k) (A : ℤ)
    {gap : ℝ} (hgap : 0 < gap)
    (hsep : ∀ h : Fin (k - 1) → ℕ, (∀ i, 1 ≤ h i ∧ h i ≤ B) →
      gap ≤ circleNorm ((k.factorial : ℝ) * P.coeff k * ∏ i, (h i : ℝ))) :
    ‖intervalMean A L (fun y => e (P.eval (y : ℝ)))‖ ^ (2 ^ (k - 1)) ≤
      weylBudget k B L gap := by
  by_cases hk2 : 2 ≤ k
  · exact interval_weyl hk2 hB hL P hP A gap hgap hsep
  · have hk1 : k = 1 := by omega
    subst k
    have hs := hsep (fun _ => 1) (fun _ => ⟨le_rfl, hB⟩)
    have hs' : gap ≤ circleNorm (P.coeff 1) := by simpa using hs
    simpa [weylBudget, vdError] using norm_intervalMean_polynomial_linear hL A P hP hgap hs'

/-- The exact integer leading multiplier is read from the original
positive tests, including the sign of the Fourier mode. -/
theorem slope_leading_separation {k B : ℕ} (h : Fin (k - 1) → ℕ)
    (hh : ∀ i, 1 ≤ h i ∧ h i ≤ B) {z : ℤ} (hz : z ≠ 0)
    {coefficient gap bound : ℝ}
    (tests : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ bound → gap ≤ circleNorm ((m : ℝ) * coefficient))
    (hfrequency : |(((differenceFactor k h : ℤ) * z : ℤ) : ℝ)| ≤ bound) :
    gap ≤ circleNorm ((k.factorial : ℝ) * ((z : ℝ) * coefficient) * ∏ i, (h i : ℝ)) := by
  let frequency : ℤ := (differenceFactor k h : ℤ) * z
  have hn : frequency ≠ 0 := mul_ne_zero (by exact_mod_cast (differenceFactor_pos k h (fun i => (hh i).1)).ne') hz
  have hf : (frequency.natAbs : ℝ) ≤ bound := by
    simpa only [Nat.cast_natAbs, Int.cast_abs] using hfrequency
  have hs := tests frequency.natAbs (by omega) hf
  rw [circleNorm_natAbs_mul] at hs
  convert hs using 1
  congr 1
  simp only [frequency, differenceFactor, Int.cast_mul, Int.cast_natCast, Nat.cast_mul,
    Nat.cast_prod, Int.cast_prod]
  ring

/-- Paper: a:weyl, b:sp-pol.
Every nonzero `Q^120` Fourier mode of a positive-degree slope has the
paper's full common power saving, uniformly in all lower coefficients,
the original interval origin and the actual tested leading coefficient. -/
theorem eventually_polynomial_slope_fourier {degree k : ℕ} (hdegree : 1 ≤ degree)
    (hk : 1 ≤ k) (hks : k < degree) :
    ∀ᶠ N : ℝ in atTop, ∀ Q : ℕ, (Q : ℝ) ≤ N ^ (rowOmega degree ^ 4) →
      ∀ P : ℝ[X], P.natDegree ≤ k →
      (∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ N ^ rowOmega degree →
        N ^ (-(1 / 2 : ℝ)) ≤ circleNorm ((m : ℝ) * P.coeff k)) →
      ∀ z : ℤ, z ≠ 0 → |(z : ℝ)| ≤ (Q : ℝ) ^ 120 → ∀ A : ℤ,
      ‖intervalMean A ⌊N ^ (2 : ℝ)⌋₊ (fun y => e ((z : ℝ) * P.eval (y : ℝ)))‖ ≤
        slopeWeylConstant k * N ^ (-slopeFourierExponent degree) := by
  have ha := slope_difference_exponent_bounds hdegree
  have hmargin := slope_difference_frequency_margin hdegree hks.le
  have hfreq := eventually_differenceFrequency_bound k
    (nu := rowOmega degree / (2 * degree)) (lambda := 1)
    (a := 120 * rowOmega degree ^ 4) (b := 0) (limit := rowOmega degree)
    (by simpa only [mul_one, add_zero] using hmargin)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_constant_le_rpow ha.1 2,
    eventually_constant_le_rpow (by norm_num : (0 : ℝ) < 2) 2,
    hfreq] with N hN hdiff hlength hfrequencies
  intro Q hQ P hP tests z hz hzQ A
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hB : 0 < ⌊N ^ (rowOmega degree / (2 * degree))⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hL : 0 < ⌊N ^ (2 : ℝ)⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hzN : |(z : ℝ)| ≤ N ^ (120 * rowOmega degree ^ 4) := by
    apply hzQ.trans
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ 120
    simpa only [rpow_nat_power hNpos.le, Nat.cast_ofNat, mul_comm (rowOmega degree ^ 4)] using hh
  let phase : ℝ[X] := C (z : ℝ) * P
  have hphase : phase.natDegree ≤ k := (natDegree_C_mul_le _ _).trans hP
  have hsep : ∀ h : Fin (k - 1) → ℕ,
      (∀ i, 1 ≤ h i ∧ h i ≤ ⌊N ^ (rowOmega degree / (2 * degree))⌋₊) →
      N ^ (-(1 / 2 : ℝ)) ≤ circleNorm ((k.factorial : ℝ) * phase.coeff k * ∏ i, (h i : ℝ)) := by
    intro h hh
    have hm := hfrequencies h (by simpa only [mul_one] using fun i => (hh i).2) z 1 hzN (by simp)
    simp only [Int.cast_one, mul_one] at hm
    simpa only [phase, coeff_C_mul] using slope_leading_separation h hh hz tests hm
  have hraw := interval_polynomial_weyl_all_degrees hk hB hL phase hphase A
    (Real.rpow_pos_of_pos hNpos _) hsep
  have hbudget := slope_weyl_budget_le k hN ha.2 hdiff hlength
  have hroot := slope_weyl_root hNpos (norm_nonneg _) (hraw.trans hbudget)
  have hexp := slopeFourierExponent_le_root hdegree hk hks
  have hC : 0 ≤ slopeWeylConstant k := (zero_le_one.trans (slopeWeylConstant_one_le k))
  have hlast := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg hexp)) hC
  apply (show ‖intervalMean A ⌊N ^ (2 : ℝ)⌋₊ (fun y => e ((z : ℝ) * P.eval (y : ℝ)))‖ ≤
      slopeWeylConstant k * N ^ (-(rowOmega degree / (2 * degree)) / ((2 ^ (k - 1) : ℕ) : ℝ)) from ?_).trans
      (by simpa only [neg_div] using hlast)
  simpa only [phase, eval_mul, eval_C] using hroot

end
end GelfondSarnak.Transfer.PolynomialRows
