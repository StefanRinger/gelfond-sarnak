module

public import GelfondSarnak.Transfer.PolynomialRows.Avoidance.ScalarReduction

@[expose] public section

/-! Integer original-row substitutions have explicit coefficient heights and negligible real errors.
-/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters

/-- The selected denominator reserve is at most one local-scale power. -/
theorem rowClearingFactor_le_scale {degree denominator : ℕ} (hdegree : 1 ≤ degree)
    {N : ℝ} (hN : 1 ≤ N) (hdenominator : (denominator : ℝ) ≤ N ^ (rowOmega degree ^ 4)) :
    (rowClearingFactor degree denominator : ℝ) ≤ N := by
  apply (rowClearingFactor_bound hdegree hN hdenominator).trans
  have hh : rowOmega degree ^ 3 ≤ 1 :=
    ((rowOmega_cube_le hdegree).trans (rowOmega_le_small hdegree)).trans (by norm_num)
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN hh

/-- The original integer coefficient mass is bounded before any weighting or conditioning. -/
theorem integer_original_mass_bound {κ : Type*} [Fintype κ] {B : ℕ}
    (hcard : Fintype.card κ ≤ B) (h : κ → ℤ) {H : ℝ} (hH : 0 ≤ H)
    (hheight : ∀ a, |(h a : ℝ)| ≤ H) : (∑ a, |(h a : ℝ)|) ≤ (B : ℝ) * H := by
  calc
    _ ≤ ∑ _a : κ, H := Finset.sum_le_sum (fun a _ => hheight a)
    _ = (Fintype.card κ : ℝ) * H := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hH

/-- Exact substitution of the original integer combination fits the explicit coarse coefficient
height. -/
theorem RowRepresentation.integerCoefficient_bound {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ}
    (representation : RowRepresentation rows order active) {degree B : ℕ} (hdegree : 1 ≤ degree)
    (hcard : Fintype.card κ ≤ B) (h : κ → ℤ) {N : ℝ} (hN : 1 ≤ N)
    (hheight : HeightBound representation (N ^ (rowOmega degree ^ 4)))
    (hh : ∀ a, |(h a : ℝ)| ≤ N ^ (2 * (weightC degree : ℝ))) (v : κ) :
    |(representation.rationalCoefficient degree h v : ℝ)| ≤ (B : ℝ) * N ^ (2 * (weightC degree : ℝ) + 1) := by
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hmass := integer_original_mass_bound hcard h (Real.rpow_nonneg hNpos.le _) hh
  have hc := representation.rationalCoefficient_bound degree 1 h v (fun a => hheight.2 a v)
  simp only [Nat.cast_one, div_one] at hc
  apply hc.trans
  calc
    _ = ((rowClearingFactor degree representation.denominator : ℝ) * N ^ (rowOmega degree ^ 4)) *
        (∑ a, |(h a : ℝ)|) := by ring
    _ ≤ N ^ (rowOmega degree ^ 3) * ((B : ℝ) * N ^ (2 * (weightC degree : ℝ))) :=
      mul_le_mul (rowClearingFactor_height_bound hdegree hN hheight.1) hmass
        (Finset.sum_nonneg (fun a _ => abs_nonneg _)) (Real.rpow_nonneg hNpos.le _)
    _ ≤ N * ((B : ℝ) * N ^ (2 * (weightC degree : ℝ))) := by
      apply mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hh' : rowOmega degree ^ 3 ≤ 1 :=
        ((rowOmega_cube_le hdegree).trans (rowOmega_le_small hdegree)).trans (by norm_num)
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN hh'
    _ = _ := by rw [Real.rpow_add hNpos, Real.rpow_one]; ring

/-- Paper: b:sp-rows, b:sp-avoid.
The true integer original-row combination has negligible accumulated
real error after all selected identities are substituted. The threshold
is uniform in the integer coefficient vector and original integer point. -/
theorem eventually_integer_reconstruction_error {κ : Type*} [Fintype κ]
    (degree B : ℕ) (hdegree : 1 ≤ degree) (hB : degree + 10 ≤ B)
    (hcard : Fintype.card κ ≤ B)
    {tau zeta : ℝ} (htau : 0 < tau) (hzeta : 0 < zeta)
    (hsmall : zeta ≤ tau / (1000 * B * weightF degree B)) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (rows : κ → ℝ[X]) (order : κ → ℕ) (active : Finset κ)
        (representation : RowRepresentation rows order active),
        RepresentationControl representation degree Y ((Y ^ zeta) ^ (rowOmega degree ^ 4))
          (Y ^ (-40 * degree * tau)) →
      ∀ h : κ → ℤ, (∀ a, |(h a : ℝ)| ≤ (Y ^ zeta) ^ (2 * (weightC degree : ℝ))) →
      ∀ n : ℤ, Y / 2 ≤ (n : ℝ) → (n : ℝ) ≤ 3 * Y →
        |representation.rationalError degree 1 h n| ≤ Y ^ (-30 * degree * tau) := by
  have hreserve := shift_scale_margin hdegree hB hzeta hsmall
  have hC : (0 : ℝ) ≤ weightC degree := Nat.cast_nonneg _
  have hd : (1 : ℝ) ≤ degree := by exact_mod_cast hdegree
  have hexp : zeta * (2 * (weightC degree : ℝ) + 1) - 40 * degree * tau < -30 * degree * tau := by nlinarith
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_const_mul_rpow_le ((B : ℝ) * ((degree : ℝ) + 1) * (3 : ℝ) ^ degree) hexp]
    with Y hY hbudget
  intro rows order active representation control h hh n hnLow hnHigh
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hN : 1 ≤ Y ^ zeta := Real.one_le_rpow hY hzeta.le
  have hNpos : 0 < Y ^ zeta := Real.rpow_pos_of_pos hYpos _
  have hmass := integer_original_mass_bound hcard h (Real.rpow_nonneg hNpos.le _) hh
  have herr := representation.rationalError_bound degree 1 h n
    (fun a => control.error_eval_le hYpos (Real.rpow_nonneg hYpos.le _) a ⟨hnLow, hnHigh⟩)
  simp only [Nat.cast_one, div_one] at herr
  apply herr.trans
  calc
    _ ≤ (Y ^ zeta) * ((B : ℝ) * (Y ^ zeta) ^ (2 * (weightC degree : ℝ))) *
        (((degree : ℝ) + 1) * (3 : ℝ) ^ degree * Y ^ (-40 * degree * tau)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (rowClearingFactor_le_scale hdegree hN control.height.1) hmass
          (Finset.sum_nonneg (fun a _ => abs_nonneg _)) hNpos.le) (by positivity)
    _ = ((B : ℝ) * ((degree : ℝ) + 1) * (3 : ℝ) ^ degree) *
        Y ^ (zeta * (2 * (weightC degree : ℝ) + 1) - 40 * degree * tau) := by
      calc
        _ = ((B : ℝ) * ((degree : ℝ) + 1) * (3 : ℝ) ^ degree) *
          (((Y ^ zeta) ^ (2 * (weightC degree : ℝ)) * Y ^ zeta) * Y ^ (-40 * degree * tau)) := by ring
        _ = _ := by
          conv_lhs => arg 2; lhs; rhs; rw [← Real.rpow_one (Y ^ zeta)]
          rw [← Real.rpow_add hNpos, ← Real.rpow_mul hYpos.le, ← Real.rpow_add hYpos]
          congr 2
          ring
    _ ≤ _ := hbudget

end
end GelfondSarnak.Transfer.PolynomialRows
