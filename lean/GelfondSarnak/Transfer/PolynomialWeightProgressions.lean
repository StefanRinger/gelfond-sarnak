import GelfondSarnak.Transfer.PolynomialJointArithmetic
import GelfondSarnak.Transfer.PolynomialLinearTwist
import GelfondSarnak.Arithmetic.WeightProgressions

/-! # The five-weight transfer applied to the constructed polynomial inputs

The Type-I and Type-II hypotheses come from the original polynomial
construction. The common arithmetic transfer and the finite Fourier expansion of
progressions are used with their constants.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Polynomial Targets Parameters Arithmetic Filter

/-- Paper: a:weight-transfer, b:glob-frequency-bookkeeping.
A fixed carry-defect gain at most one eighth supplies exactly the input
range of the arithmetic transfer, uniformly at zero defect. -/
theorem carrySaving_bounds {X gain defect : ℝ}
    (hX : 1 ≤ X) (hgain : 0 ≤ gain) (hgainUpper : gain ≤ 1 / 8)
    (hdefect : 0 ≤ defect) (hdefectUpper : defect ≤ 2) :
    X ^ (-1 / 4 : ℝ) ≤ X ^ (-gain * defect) ∧ X ^ (-gain * defect) ≤ 1 := by
  have hproduct : gain * defect ≤ (1 / 8 : ℝ) * 2 :=
    mul_le_mul hgainUpper hdefectUpper hdefect (by norm_num)
  constructor
  · apply Real.rpow_le_rpow_of_exponent_le hX
    nlinarith
  · have hnegative : -gain * defect ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hgain) hdefect
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hX hnegative

/-- Paper: b:sp-I, b:sp-II, a:weight-transfer,
b:glob-coefficient-uniformity, b:digital-estimate. The actual polynomial
construction supplies all five arithmetic weights on every original
interval and every residue class. The unit weight has no logarithmic
loss. All constants precede the polynomial, its coefficients, positions,
digit weights, twist, interval, and progression modulus. -/
theorem exists_polynomial_weight_progression_estimates
    (data : GlobalData) (degree : ℕ) (hs : 2 ≤ degree)
    (star : Fin data.bases.count) (referencePosition : Fin (data.positionCount star))
    (hindep : ∀ a, a ≠ star →
      ¬ MultiplicativelyDependent (data.bases.base a) (data.bases.base star))
    {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ data.bases.base star)
    (leadingLower coefficientPower : ℝ) (hleadingLower : 0 < leadingLower) :
    ∃ b0 : ℝ, 0 < b0 ∧ b0 ≤ 1 / 4 ∧
      ∀ b : ℝ, 0 < b → b ≤ b0 →
      ∃ epsilon gain C : ℝ,
        0 < epsilon ∧ epsilon ≤ 1 ∧ 0 < gain ∧ gain ≤ 1 / 8 ∧ 1 ≤ C ∧
        ∀ᶠ Xreal : ℝ in atTop,
          ∀ (P : ℝ[X]) (hP : P.natDegree = degree),
          leadingLower ≤ P.coeff degree → P.coeff degree ≤ Xreal ^ epsilon →
          (∀ i < degree, |P.coeff i| ≤ Xreal ^ coefficientPower) →
          ∀ positions : GlobalPosition data,
          (∀ a, Function.Injective (positions a)) →
          (∀ a j, (positions a j : ℝ) ≤ Xreal ^ epsilon) →
          ∀ (twist : ℝ[X]), twist.natDegree ≤ data.twistDegree →
          ∀ weights : GlobalDigitWeight data, (∀ a j, weights a j 0 = 0) →
          ∀ interval : SummationInterval Xreal,
          ∀ (d : ℕ) [NeZero d] (a : ZMod d),
          let E := Xreal ^ (-gain * carryDefect (data.bases.base star) (weights star referencePosition))
          (‖progressionWeightedIntervalSum
              (digitWeightGlobalPhase data P.eval positions weights twist) interval .unit d a‖ ≤
            C * Xreal * E) ∧
          (∀ weight : ArithmeticWeight, weight ≠ .unit →
            ‖progressionWeightedIntervalSum
                (digitWeightGlobalPhase data P.eval positions weights twist) interval weight d a‖ ≤
              204800 * C * Xreal * E * Real.log (2 * Xreal) ^ 6) := by
  obtain ⟨b0, hb0, hb0Small, hcommon⟩ :=
    exists_polynomial_joint_arithmetic_estimates data degree hs star referencePosition
      hindep hp hpdvd leadingLower coefficientPower hleadingLower
  refine ⟨b0, hb0, hb0Small, ?_⟩
  intro b hb hbb0
  obtain ⟨epsilon, gain, C, hepsilon, hepsilonOne, hgain, hgainUpper, hC, hestimates⟩ :=
    hcommon b hb hbb0
  refine ⟨epsilon, gain, C, hepsilon, hepsilonOne, hgain, hgainUpper, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (3 : ℝ), hestimates] with Xreal hX hestimates
  intro P hP hleading hleadingUpper hcoefficients positions hinjective hpositions
    twist htwist weights hw interval d hd a
  letI : NeZero d := hd
  let f := digitWeightGlobalPhase data P.eval positions weights twist
  let defect := carryDefect (data.bases.base star) (weights star referencePosition)
  let E := Xreal ^ (-gain * defect)
  have hXone : 1 ≤ Xreal := by linarith
  have hU : 1 ≤ Xreal ^ b := Real.one_le_rpow hXone hb.le
  have hUX : Xreal ^ b ≤ Xreal ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hXone (hbb0.trans hb0Small)
  have hE := carrySaving_bounds hXone hgain.le hgainUpper
    (carryDefect_nonneg (data.bases.base star) (weights star referencePosition))
    (carryDefect_le_two (data.bases.base star) (weights star referencePosition))
  have hlinear (theta : ℝ) :
      TypeIEstimate Xreal (Xreal ^ b) E C (fun n => f n * e (theta * (n : ℝ))) ∧
      TypeIIEstimate Xreal (Xreal ^ b) E C (fun n => f n * e (theta * (n : ℝ))) := by
    have h := hestimates P hP hleading hleadingUpper hcoefficients positions
      hinjective hpositions (twist + Polynomial.C theta * Polynomial.X)
      (globalTwist_add_linear_natDegree_le data twist htwist theta) weights hw
    simp only [digitWeightGlobalPhase_add_linear_fun] at h
    exact h
  exact common_weight_transfer_progressions hX hU hUX hE.1 hE.2 hC
    (fun n => norm_digitWeightGlobalPhase_le_one data P.eval positions weights twist n)
    (fun theta => (hlinear theta).1) (fun theta => (hlinear theta).2) interval d a

end GelfondSarnak.Transfer
