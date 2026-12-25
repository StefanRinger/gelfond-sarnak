module

public import GelfondSarnak.Transfer.PolynomialRows.Multibase.ScalarForms

@[expose] public section

/-! Zero tests for the actual integer scalar numerators, with exact
same-base residue cancellation and positive original clearing factors. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters TestGeometry

/-- The two original same-group contributions combine before any scalar
test is applied; the coefficient is an actual integer numerator. -/
theorem small_same_group_numerator (degree Delta Deltastar : ℕ) (z k l : ℤ) :
    referenceScalarNumerator true ((degree : ℤ) * z * k * Delta)
      ((degree : ℤ) * z * l * Deltastar) =
      (degree : ℤ) * z * (k * Delta + l * Deltastar) := by
  simp only [referenceScalarNumerator, if_true]
  ring

/-- Different-group small-residue scalars have a nonzero second
coefficient whenever the original mixed target frequency is nonzero. -/
theorem small_different_group_numerator_ne_zero {degree Deltastar : ℕ}
    (hdegree : 1 ≤ degree) (hDeltastar : 1 ≤ Deltastar) {z l : ℤ}
    (hz : z ≠ 0) (hl : l ≠ 0) (a : ℤ) :
    referenceScalarNumerator false a ((degree : ℤ) * z * l * Deltastar) ≠ 0 := by
  simp only [referenceScalarNumerator, Bool.false_eq_true, if_false]
  have hd : (degree : ℤ) ≠ 0 := by exact_mod_cast (show degree ≠ 0 by omega)
  have hD : (Deltastar : ℤ) ≠ 0 := by exact_mod_cast (show Deltastar ≠ 0 by omega)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hd hz) hl) hD

/-- The actual same-group integer numerator is nonzero exactly when its
two rational residue contributions fail to cancel. -/
theorem small_same_group_numerator_ne_zero {degree : ℕ} (hdegree : 1 ≤ degree)
    (Delta Deltastar : ℕ) {z : ℤ} (hz : z ≠ 0) (k l : ℤ)
    (hresidue : k * Delta + l * Deltastar ≠ 0) :
    referenceScalarNumerator true ((degree : ℤ) * z * k * Delta)
      ((degree : ℤ) * z * l * Deltastar) ≠ 0 := by
  rw [small_same_group_numerator]
  have hd : (degree : ℤ) ≠ 0 := by exact_mod_cast (show degree ≠ 0 by omega)
  exact mul_ne_zero (mul_ne_zero hd hz) hresidue

/-- The genuine gcd-cleared large-case scalar has nonzero numerator;
the positive gcd multiplier is proved from the original return modulus. -/
theorem large_scalar_numerator_ne_zero {degree R Deltastar : ℕ}
    (hdegree : 1 ≤ degree) (hR : 1 ≤ R) (hDeltastar : 1 ≤ Deltastar)
    (Delta : ℕ) {z l : ℤ} (hz : z ≠ 0) (hl : l ≠ 0) :
    (degree : ℤ) * z * (R / Nat.gcd R Delta : ℕ) * l * Deltastar ≠ 0 := by
  have hd : (degree : ℤ) ≠ 0 := by exact_mod_cast (show degree ≠ 0 by omega)
  have hD : (Deltastar : ℤ) ≠ 0 := by exact_mod_cast (show Deltastar ≠ 0 by omega)
  have hw : ((R / Nat.gcd R Delta : ℕ) : ℤ) ≠ 0 := by
    have hp := (gcd_residue_multiplier (Delta := Delta) hR).1
    exact_mod_cast (show R / Nat.gcd R Delta ≠ 0 by omega)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hd hz) hw) hl) hD

/-- Paper: b:mb-slopedifference. Distinct original positions make
the actual difference numerator nonzero, including input degree two. -/
theorem difference_scalar_numerator_ne_zero {degree Deltastar : ℕ}
    (hdegree : 2 ≤ degree) (hDeltastar : 1 ≤ Deltastar)
    {z l position referencePosition : ℤ} (hz : z ≠ 0) (hl : l ≠ 0)
    (hposition : position ≠ referencePosition) :
    -(degree : ℤ) * ((degree - 1 : ℕ) : ℤ) * z * l *
      (position - referencePosition) * Deltastar ≠ 0 := by
  have hd : (degree : ℤ) ≠ 0 := by exact_mod_cast (show degree ≠ 0 by omega)
  have hd' : ((degree - 1 : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (show degree - 1 ≠ 0 by omega)
  have hD : (Deltastar : ℤ) ≠ 0 := by exact_mod_cast (show Deltastar ≠ 0 by omega)
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hd) hd') hz) hl)
      (sub_ne_zero.mpr hposition)) hD

/-- Paper: b:mb-slopeleading, b:mb-slopedifference. For the actual
selected-base divisors the two integer residues cancel exactly when the
original rational test cancels, before any reduction modulo one. -/
theorem same_base_residue_cancellation_iff {M T target : ℕ}
    (hM : 1 ≤ M) (hT : 1 ≤ T) (htarget : 1 ≤ target)
    (hTM : T ∣ M) (htargetM : target ∣ M) (k l : ℤ) :
    k * (M / T : ℕ) + l * (M / target : ℕ) = 0 ↔
      (k : ℝ) / T + (l : ℝ) / target = 0 := by
  have hTne : (T : ℝ) ≠ 0 := by exact_mod_cast (show T ≠ 0 by omega)
  have htargetNe : (target : ℝ) ≠ 0 := by exact_mod_cast (show target ≠ 0 by omega)
  have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  have heq : (((k * (M / T : ℕ) + l * (M / target : ℕ) : ℤ) : ℝ)) =
      (M : ℝ) * ((k : ℝ) / T + (l : ℝ) / target) := by
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    rw [Nat.cast_div hTM hTne, Nat.cast_div htargetM htargetNe]
    ring
  constructor
  · intro hzero
    have hz : (M : ℝ) * ((k : ℝ) / T + (l : ℝ) / target) = 0 := by
      rw [← heq, hzero, Int.cast_zero]
    exact (mul_eq_zero.mp hz).resolve_left hMne
  · intro hzero
    have hz : (((k * (M / T : ℕ) + l * (M / target : ℕ) : ℤ) : ℝ)) = 0 := by rw [heq, hzero, mul_zero]
    exact_mod_cast hz

/-- A simultaneous scalar-good event already excludes a different-group
pair with equal multipliers and exact cancellation of its two original
integer contributions. -/
theorem scalar_separation_excludes_equal_cancelled_multipliers
    {N leading firstMultiplier secondMultiplier : ℝ} (hN : 0 < N)
    (a b : ℤ) (R clearing degree : ℕ) (hab : a + b = 0)
    (hm : firstMultiplier = secondMultiplier)
    (hscalar : N ^ (-2 : ℝ) ≤
      circleNorm (twoTermScalar false a b R clearing leading firstMultiplier secondMultiplier degree)) : False := by
  have ha : a = -b := by omega
  have hz : twoTermScalar false a b R clearing leading firstMultiplier secondMultiplier degree = 0 := by
    simp only [twoTermScalar, Bool.false_eq_true, if_false, hm, ha, Int.cast_neg]
    ring
  rw [hz, circleNorm_zero] at hscalar
  exact (not_le_of_gt (Real.rpow_pos_of_pos hN (-2 : ℝ))) hscalar

end
end GelfondSarnak.Transfer.PolynomialRows
