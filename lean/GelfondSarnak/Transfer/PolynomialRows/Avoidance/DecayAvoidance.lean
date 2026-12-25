module

public import GelfondSarnak.Transfer.PolynomialRows.Avoidance.ScaledPhase

@[expose] public section

/-! Rational reconstruction and scalar avoidance for arbitrary fixed decay.
This removes the numerical `0.08` specialization from the original proof. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters

/-- Every rational decay exponent is preserved through the exact original reconstruction. -/
theorem RowRepresentation.rationalCoefficient_decay_bound {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ}
    (representation : RowRepresentation rows order active) {degree : ℕ} (hdegree : 1 ≤ degree)
    {decay : ℝ} (R : ℕ) (q : κ → ℤ) (v : κ) {N : ℝ} (hN : 1 ≤ N)
    (hheight : HeightBound representation (N ^ (rowOmega degree ^ 4)))
    (hq : (∑ a, |(q a : ℝ) / R|) ≤ 2 * N ^ (-decay)) :
    |(representation.rationalCoefficient degree q v : ℝ) / R| ≤ 2 * N ^ (rowOmega degree ^ 3 - decay) := by
  apply (representation.rationalCoefficient_bound degree R q v (fun a => hheight.2 a v)).trans
  calc
    _ = ((rowClearingFactor degree representation.denominator : ℝ) * N ^ (rowOmega degree ^ 4)) *
        (∑ a, |(q a : ℝ) / R|) := by ring
    _ ≤ N ^ (rowOmega degree ^ 3) * (2 * N ^ (-decay)) :=
      mul_le_mul (rowClearingFactor_height_bound hdegree hN hheight.1) hq
        (Finset.sum_nonneg (fun a _ => abs_nonneg _)) (Real.rpow_nonneg (zero_le_one.trans hN) _)
    _ = _ := by
      rw [← mul_assoc, mul_comm _ 2, mul_assoc, ← Real.rpow_add (zero_lt_one.trans_le hN)]
      congr 2

/-- The actual clearing factor pays every rational mass whose decay exceeds its reserve. -/
theorem clearingFactor_rational_mass_decay_le_two {degree denominator : ℕ} (hdegree : 1 ≤ degree)
    {decay : ℝ} (hdecay : rowOmega degree ^ 3 < decay)
    {N mass : ℝ} (hN : 1 ≤ N) (hmass : 0 ≤ mass)
    (hdenominator : (denominator : ℝ) ≤ N ^ (rowOmega degree ^ 4))
    (hsmall : mass ≤ 2 * N ^ (-decay)) :
    (rowClearingFactor degree denominator : ℝ) * mass ≤ 2 := by
  calc
    _ ≤ N ^ (rowOmega degree ^ 3) * (2 * N ^ (-decay)) :=
      mul_le_mul (rowClearingFactor_bound hdegree hN hdenominator) hsmall hmass (Real.rpow_nonneg (zero_le_one.trans hN) _)
    _ = 2 * N ^ (rowOmega degree ^ 3 - decay) := by
      rw [← mul_assoc, mul_comm _ 2, mul_assoc, ← Real.rpow_add (zero_lt_one.trans_le hN)]
      congr 2
    _ ≤ 2 := by
      have hh := Real.rpow_le_rpow_of_exponent_le hN (by linarith : rowOmega degree ^ 3 - decay ≤ 0)
      rw [Real.rpow_zero] at hh
      linarith

/-- Paper: b:sp-rows, b:sp-scalar, b:mb-slopeleading. Rational reconstruction uses the actual decay
margin, including arbitrarily small fixed multibase decay. -/
theorem eventually_rational_reconstruction_decay {κ : Type*} [Fintype κ]
    (degree : ℕ) (hdegree : 1 ≤ degree) {decay : ℝ}
    (hdecay : rowOmega degree ^ 3 < decay) {tau zeta : ℝ} (htau : 0 < tau) (hzeta : 0 < zeta) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (rows : κ → ℝ[X]) (order : κ → ℕ) (active : Finset κ)
        (representation : RowRepresentation rows order active),
        RepresentationControl representation degree Y ((Y ^ zeta) ^ (rowOmega degree ^ 4))
          (Y ^ (-40 * degree * tau)) →
      ∀ (R : ℕ) (q : κ → ℤ),
        (∑ a, |(q a : ℝ) / R|) ≤ 2 * (Y ^ zeta) ^ (-decay) →
        (∀ v, |(representation.rationalCoefficient degree q v : ℝ) / R| < 1 / 2) ∧
        ∀ n : ℤ, Y / 2 ≤ (n : ℝ) → (n : ℝ) ≤ 3 * Y →
          |representation.rationalError degree R q n| ≤ Y ^ (-30 * degree * tau) := by
  have hd : (0 : ℝ) < degree := by exact_mod_cast (show 0 < degree by omega)
  have he : -40 * (degree : ℝ) * tau < -30 * degree * tau := by nlinarith
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop hzeta).eventually
      (eventually_const_mul_rpow_le 8 (by linarith : rowOmega degree ^ 3 - decay < 0)),
    eventually_const_mul_rpow_le (2 * ((degree : ℝ) + 1) * (3 : ℝ) ^ degree) he]
    with Y hY hcoeff herror
  intro rows order active representation control R q hq
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hN : 1 ≤ Y ^ zeta := Real.one_le_rpow hY hzeta.le
  rw [Real.rpow_zero] at hcoeff
  constructor
  · intro v
    apply (representation.rationalCoefficient_decay_bound hdegree R q v hN control.height hq).trans_lt
    linarith
  · intro n hnLow hnHigh
    have heval := representation.rationalError_bound degree R q n
      (fun a => control.error_eval_le hYpos (Real.rpow_nonneg hYpos.le _) a ⟨hnLow, hnHigh⟩)
    have hmass := clearingFactor_rational_mass_decay_le_two hdegree hdecay hN
      (Finset.sum_nonneg (fun a _ => abs_nonneg _)) control.height.1 hq
    apply heval.trans
    apply le_trans (mul_le_mul_of_nonneg_right hmass (by positivity))
    convert herror using 1 <;> ring

/-- Paper: b:sp-scalar, b:sp-avoid, b:mb-slopeleading. Original scalar separation still forces every
enlarged surviving-row test with the actual smaller rational decay. -/
theorem eventually_original_scalar_reduction_decay {κ : Type*} [Fintype κ]
    (degree B : ℕ) (hdegree : 1 ≤ degree) (hB : degree + 10 ≤ B)
    {decay : ℝ} (hdecay : rowOmega degree ^ 3 < decay) {tau zeta : ℝ} (htau : 0 < tau) (hzeta : 0 < zeta)
    (hsmall : zeta ≤ tau / (1000 * B * weightF degree B)) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (rows : κ → ℝ[X]) (order : κ → ℕ) (active : Finset κ)
        (representation : RowRepresentation rows order active),
        RepresentationControl representation degree Y ((Y ^ zeta) ^ (rowOmega degree ^ 4))
          (Y ^ (-40 * degree * tau)) →
      ∀ (R : ℕ), 1 ≤ R → (R : ℝ) ≤ Y ^ zeta →
      ∀ q : κ → ℤ, (∑ a, |(q a : ℝ) / R|) ≤ 2 * (Y ^ zeta) ^ (-decay) →
      ∀ n : ℤ, Y / 2 ≤ (n : ℝ) → (n : ℝ) ≤ 3 * Y →
        RowNonresonance (fun v : active => (rows v).eval (n : ℝ))
          ((Y ^ zeta) ^ (weightF degree B : ℝ)) (Y ^ (-tau)) →
        (Y ^ zeta) ^ (-2 : ℝ) ≤ circleNorm (representation.originalRationalScalar degree R q n) →
      ∀ c : active → ℤ, (∀ v, |(c v : ℝ)| ≤ (Y ^ zeta) ^ (50 * (weightG degree B : ℝ))) →
        scalarAvoidanceError degree Y tau zeta <
          circleNorm (representation.originalRationalScalar degree R q n +
            ∑ v : active, (c v : ℝ) * (rows v).eval (n : ℝ)) := by
  filter_upwards [eventually_rational_reconstruction_decay (κ := κ) degree hdegree hdecay htau hzeta,
    eventually_scalar_avoidance_budget hdegree hB htau hzeta hsmall]
    with Y hsmallRows hbudget
  intro rows order active representation control R hR hRHeight q hq n hnLow hnHigh tests hscalar c hc
  have hrec := hsmallRows rows order active representation control R q hq
  have hb := hbudget R hRHeight
  apply scalar_separation_implies_avoidance (fun v : active => (rows v).eval (n : ℝ)) c
    (fun v : active => representation.rationalCoefficient degree q v)
    (representation.rationalConstant degree q n) hR tests
    (representation.rational_combination_identity_survivors degree R q n)
  · intro v
    exact (hrec.1 v).trans (by norm_num)
  · intro v
    exact rational_frequency_height hR (c v) (representation.rationalCoefficient degree q v) (hc v)
      ((hrec.1 v).le.trans (by norm_num)) hb.2.2
  · apply lt_of_le_of_lt ?_ hb.1
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hrec.2 n hnLow hnHigh)) (Nat.cast_nonneg R)
  · exact hb.2.1.trans_le hscalar

/-- Paper: b:sp-scalar, b:sp-avoid, b:mb-slopeleading, b:mb-slopedifference. Genuine original scalar
separation supplies all linear weight-avoidance tests for any fixed rational decay larger than the
exact selected denominator reserve. -/
theorem eventually_actual_scalar_avoidance_decay {κ : Type*} [Fintype κ]
    (degree B : ℕ) (hdegree : 1 ≤ degree) (hB : degree + 10 ≤ B)
    {decay : ℝ} (hdecay : rowOmega degree ^ 3 < decay) (hcard : Fintype.card κ ≤ B)
    {tau zeta : ℝ} (htau : 0 < tau) (hzeta : 0 < zeta)
    (hsmall : zeta ≤ tau / (1000 * B * weightF degree B)) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (rows : κ → ℝ[X]) (order : κ → ℕ) (active : Finset κ)
        (representation : RowRepresentation rows order active),
        RepresentationControl representation degree Y ((Y ^ zeta) ^ (rowOmega degree ^ 4))
          (Y ^ (-40 * degree * tau)) →
      ∀ (R w : ℕ), 1 ≤ R → (R : ℝ) ≤ Y ^ zeta → (w : ℝ) ≤ Y ^ zeta →
      ∀ q h : κ → ℤ,
        (∑ a, |(q a : ℝ) / R|) ≤ 2 * (Y ^ zeta) ^ (-decay) →
        (∀ a, |(h a : ℝ)| ≤ (Y ^ zeta) ^ (2 * (weightC degree : ℝ))) →
      ∀ n : ℤ, Y / 2 ≤ (n : ℝ) → (n : ℝ) ≤ 3 * Y →
        RowNonresonance (fun v : active => (rows v).eval (n : ℝ))
          ((Y ^ zeta) ^ (weightF degree B : ℝ)) (Y ^ (-tau)) →
        (Y ^ zeta) ^ (-2 : ℝ) ≤ circleNorm (representation.originalRationalScalar degree R q n) →
      ∀ twist : ℝ,
        (w : ℝ) * twist - representation.originalRationalScalar degree R q n =
          representation.originalRationalScalar degree 1 h n →
        LinearRowAvoidance (fun v : active => (rows v).eval (n : ℝ))
          (fun v : active => linearConstraintMultiplier degree representation.denominator (order v))
          ((Y ^ zeta) ^ (40 * (weightG degree B : ℝ))) twist (Y ^ (-(3 * tau / 2))) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_original_scalar_reduction_decay (κ := κ) degree B hdegree hB hdecay htau hzeta hsmall,
    eventually_integer_reconstruction_error (κ := κ) degree B hdegree hB hcard htau hzeta hsmall,
    (tendsto_rpow_atTop hzeta).eventually (eventually_combined_avoidance_height hdegree hB)]
    with Y hY hscalarReduction herror hcoefficient
  intro rows order active representation control R w hR hRHeight hw q h hq hh n hnLow hnHigh tests hscalar twist hrelation
  intro f hf
  have hN : 1 ≤ Y ^ zeta := Real.one_le_rpow hY hzeta.le
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  let linear : active → ℕ := fun v => linearConstraintMultiplier degree representation.denominator (order v)
  let c : active → ℤ := representation.combinedAvoidanceCoefficient degree h w linear f
  have hc : ∀ v, |(c v : ℝ)| ≤ (Y ^ zeta) ^ (50 * (weightG degree B : ℝ)) := by
    intro v
    exact hcoefficient w (linear v) (f v) (representation.rationalCoefficient degree h v) hw
      (linearConstraintMultiplier_le_scale hdegree hN control.height.1) (hf v)
      (representation.integerCoefficient_bound hdegree hcard h hN control.height hh v)
  have hseparated := hscalarReduction rows order active representation control R hR hRHeight q hq n
    hnLow hnHigh tests hscalar c hc
  have hError := herror rows order active representation control h hh n hnLow hnHigh
  have hcircle := representation.scaled_avoidance_circle_bound degree h w linear f n hrelation
  apply le_of_lt
  by_contra hn
  have hnear : circleNorm (twist + ∑ v : active, (f v : ℝ) * (linear v : ℝ) * (rows v).eval (n : ℝ)) ≤ Y ^ (-(3 * tau / 2)) := le_of_not_gt hn
  have hupper : circleNorm (representation.originalRationalScalar degree R q n +
      ∑ v : active, (c v : ℝ) * (rows v).eval (n : ℝ)) ≤ scalarAvoidanceError degree Y tau zeta := by
    apply hcircle.trans
    exact add_le_add (mul_le_mul hw hnear (circleNorm_nonneg _) (Real.rpow_nonneg hYpos.le _)) hError
  exact (not_lt_of_ge hupper) hseparated

end
end GelfondSarnak.Transfer.PolynomialRows
