module

public import GelfondSarnak.Transfer.PolynomialRows.Slopes.Weyl

@[expose] public section

/-! The second, unweighted local variable has actual arc discrepancy
`3/Q^60`, uniformly on the original interval and in all polynomial inputs. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters Drawing TestGeometry

/-- The square-root Fourier cutoff is exactly the sixtieth power. -/
theorem sqrt_slope_cutoff (Q : ℕ) : Real.sqrt ((Q ^ 120 : ℕ) : ℝ) = (Q : ℝ) ^ 60 := by
  rw [Nat.cast_pow, show 120 = 60 * 2 by norm_num, pow_mul, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (by positivity)]

/-- Paper: b:sp-pol, distribution of slopes.
The paper's strict exponent margin pays every Fourier term at cutoff
`Q^120` and leaves discrepancy `3/Q^60` with its exact leading exponent. -/
theorem eventually_slope_arc_budget {degree : ℕ} (hdegree : 1 ≤ degree) (constant : ℝ)
    (hconstant : 0 ≤ constant) :
    ∀ᶠ N : ℝ in atTop, ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) ≤ N ^ (rowOmega degree ^ 4) →
      2 / Real.sqrt ((Q ^ 120 : ℕ) : ℝ) +
        ((Q ^ 120 : ℕ) : ℝ) * (constant * N ^ (-slopeFourierExponent degree)) ≤
          3 / (Q : ℝ) ^ 60 := by
  have hmargin := slopeFourierExponent_margin hdegree
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_const_mul_rpow_le constant
      (show 180 * rowOmega degree ^ 4 - slopeFourierExponent degree < 0 by linarith)]
    with N hN hbudget Q hQ hQheight
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hpower : (Q : ℝ) ^ 180 ≤ N ^ (180 * rowOmega degree ^ 4) := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQheight 180
    simpa only [rpow_nat_power hNpos.le, Nat.cast_ofNat, mul_comm (rowOmega degree ^ 4)] using h
  have hmode : ((Q ^ 120 : ℕ) : ℝ) * (constant * N ^ (-slopeFourierExponent degree)) ≤
      1 / (Q : ℝ) ^ 60 := by
    apply (le_div_iff₀ (by positivity : 0 < (Q : ℝ) ^ 60)).mpr
    calc
      _ = constant * (Q : ℝ) ^ 180 * N ^ (-slopeFourierExponent degree) := by
        rw [Nat.cast_pow, show 180 = 120 + 60 by norm_num, pow_add]
        ring
      _ ≤ constant * N ^ (180 * rowOmega degree ^ 4) * N ^ (-slopeFourierExponent degree) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpower hconstant)
          (Real.rpow_nonneg hNpos.le _)
      _ = constant * N ^ (180 * rowOmega degree ^ 4 - slopeFourierExponent degree) := by
        rw [mul_assoc, ← Real.rpow_add hNpos]
        rfl
      _ ≤ 1 := by simpa only [Real.rpow_zero] using hbudget
  rw [sqrt_slope_cutoff]
  calc
    _ ≤ 2 / (Q : ℝ) ^ 60 + 1 / (Q : ℝ) ^ 60 := add_le_add le_rfl hmode
    _ = _ := by ring

/-- Paper: b:sp-pol, distribution of slopes.
Every admissible positive-degree slope polynomial has discrepancy
`3/Q^60` on the actual original local interval `A+[⌊N²⌋]`. The assertion
uses the original cardinalities, with no removal of arc endpoint atoms. -/
theorem eventually_polynomial_slope_discrepancy {degree k : ℕ} (hdegree : 1 ≤ degree)
    (hk : 1 ≤ k) (hks : k < degree) :
    ∀ᶠ N : ℝ in atTop, ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) ≤ N ^ (rowOmega degree ^ 4) →
      ∀ P : ℝ[X], P.natDegree ≤ k →
      (∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ N ^ rowOmega degree →
        N ^ (-(1 / 2 : ℝ)) ≤ circleNorm ((m : ℝ) * P.coeff k)) →
      ∀ (A : ℤ) (I : ArcSet),
      |((Finset.univ.filter (fun p : Fin ⌊N ^ (2 : ℝ)⌋₊ =>
          ((P.eval (((A + p.val : ℤ) : ℝ)) : ℝ) : UnitAddCircle) ∈ I.carrier)).card : ℝ) /
        ⌊N ^ (2 : ℝ)⌋₊ - I.length| ≤ 3 / (Q : ℝ) ^ 60 := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_floor_rpow_bounds (by norm_num : (0 : ℝ) < 2),
    eventually_polynomial_slope_fourier hdegree hk hks,
    eventually_slope_arc_budget hdegree (slopeWeylConstant k)
      (zero_le_one.trans (slopeWeylConstant_one_le k))]
    with N hN hlength hfourier hbudget
  intro Q hQ hQheight P hP tests A I
  let Z := ⌊N ^ (2 : ℝ)⌋₊
  letI : NeZero Z := ⟨hlength.1.ne'⟩
  have hQpos : 0 < Q := hQ
  have hcut : 0 < Q ^ 120 := pow_pos hQpos _
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hdisc := finiteLaw_arc_discrepancy (FiniteLaw.uniform (Fin Z))
    (fun p => ((P.eval (((A + p.val : ℤ) : ℝ)) : ℝ) : UnitAddCircle)) hcut I
    (mul_nonneg (zero_le_one.trans (slopeWeylConstant_one_le k))
      (Real.rpow_nonneg hNpos.le (-slopeFourierExponent degree))) ?_
  · rw [uniform_event_card, Fintype.card_fin] at hdisc
    exact hdisc.trans (hbudget Q hQ hQheight)
  · intro z hz hzcut
    simp_rw [fourier_real_eq_e]
    rw [uniform_interval_complex hlength.1 A (fun y => e ((z : ℝ) * P.eval (y : ℝ)))]
    apply hfourier Q hQheight P hP tests z hz
    exact_mod_cast hzcut.le

end
end GelfondSarnak.Transfer.PolynomialRows
