import GelfondSarnak.Transfer.PolynomialRowParameters
import GelfondSarnak.Transfer.PolynomialConcreteConfiguration
import GelfondSarnak.Transfer.PolynomialTypeIDigitalTransfer
import GelfondSarnak.Transfer.OuterParameterChoice

/-! # The polynomial Type-I estimate on the complete original range

The structural row family is chosen first. Its full collection of scales
determines the outer cutoff and the common position exponent. The concrete
window length is then constructed for the fixed coefficient growth box.
All local numerical caps are consequences of the original multiplier,
coefficient, and position ranges. The inner scale is exactly `X / m`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.Transfer
open Polynomial PolynomialRows Targets Parameters TestGeometry Filter

/-- Paper: b:sp-I, b:sp-rows, b:sp-pol, b:mb-parameters,
b:glob-coefficient-uniformity. The concrete Type-I configuration applies
to arbitrary zero-normalized digit weights, selected after the common
threshold. The row budget and all local stage exponents are chosen before
the coefficient growth and multiplier growth exponents. The configuration
and its window reserve are constructed, rather than supplied as premises. -/
theorem exists_typeI_polynomial_concrete_digit_weight_transfer
    (data : GlobalData) (degree : ℕ) (hdegree : 1 ≤ degree) (hs : 2 ≤ degree)
    (star : Fin data.bases.count) (referencePosition : Fin (data.positionCount star))
    (hindep : ∀ a, a ≠ star →
      ¬ MultiplicativelyDependent (data.bases.base a) (data.bases.base star))
    {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ data.bases.base star) :
    let shape := globalLocalShape data degree 1 hdegree (Or.inl rfl)
    ∃ (cutoff B : ℕ) (terminal : ℝ),
      degree ≤ cutoff ∧ cutoff + 10 ≤ B ∧ 0 < terminal ∧ terminal ≤ 1 ∧
      let zeta := polynomialTransferStageZeta shape cutoff B terminal
      ∀ coefficientExponent kappa leadingLower : ℝ,
      0 ≤ coefficientExponent → 0 ≤ kappa → 0 < leadingLower →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ Y : ℝ in atTop,
        ∀ (P : ℝ[X]) (hP : P.natDegree = degree), leadingLower ≤ P.coeff degree →
        (∀ i ≤ degree, |P.coeff i| ≤ Y ^ coefficientExponent) →
        ∀ positions : GlobalPosition data,
        (∀ a, Function.Injective (positions a)) →
        (∀ a j, (positions a j : ℝ) ≤ Y) →
        (∀ stage : PolynomialTransferStage shape cutoff,
          ∀ a j, (positions a j : ℝ) ≤ (Y ^ zeta stage) ^
            (testOmega degree (primeProportion (data.bases.base star) p)
              (baseSeparation data.bases.base star) ^ 4)) →
        ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Y ^ kappa →
        (∀ stage : PolynomialTransferStage shape cutoff,
          P.coeff degree * (m : ℝ) ^ degree ≤ (Y ^ zeta stage) ^
            (testAlpha degree (primeProportion (data.bases.base star) p) / 1000)) →
        ∀ (twist : ℝ[X]), twist.natDegree ≤ data.twistDegree →
        ∀ weights : LocalWeights shape, (∀ a j, weights a j 0 = 0) →
        ∀ A L : ℕ,
        (∀ n ∈ Finset.Ico A (A + L), Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y) →
        ‖(Y : ℂ)⁻¹ * ∑ n ∈ Finset.Ico A (A + L),
          originalPolynomialPhase shape P weights (fun _ : Fin 1 => (m : ℝ))
            (fun label : TypeILabel data degree hdegree =>
              (positions label.2.1 label.2.2 : ℝ)) twist (n : ℝ)‖ ≤
          C * Y ^ (-c * carryDefect (data.bases.base star)
            (weights star referencePosition)) := by
  let shape := globalLocalShape data degree 1 hdegree (Or.inl rfl)
  obtain ⟨cutoff, B, terminal, hcutoff, hC, homega, hB, hcount,
    hterminal, hterminalOne, hterminalBound⟩ :=
    exists_polynomial_row_parameters shape star hs hindep hp hpdvd
  let Stage := PolynomialTransferStage shape cutoff
  let zeta : Stage → ℝ := polynomialTransferStageZeta shape cutoff B terminal
  have hzeta (stage : Stage) : 0 < zeta stage :=
    rowZeta_pos (hdegree.trans hcutoff) B
      (Fintype.card (OriginalLabel (LocalLabel shape) (Fin shape.groups) cutoff))
      hterminal stage.val
  refine ⟨cutoff, B, terminal, hcutoff, hB, hterminal, hterminalOne, ?_⟩
  dsimp only
  intro coefficientExponent kappa leadingLower hcoefficient hkappa hleadingLower
  obtain ⟨length, _hlengthPositive, hlength, hconfiguration, hwindow⟩ :=
    exists_polynomial_concrete_configuration shape star referencePosition hs
      cutoff hcutoff hindep hp hpdvd coefficientExponent kappa hcoefficient hkappa zeta hzeta
  let fixed := polynomialConfiguration shape star referencePosition hs cutoff hcutoff
    hindep hp hpdvd length hlength
  have configuration :
      PolynomialConfigurationFacts shape star referencePosition cutoff p length fixed :=
    hconfiguration
  have homegaFixed : rowOmega cutoff ≤ testOmega degree
      (primeProportion (data.bases.base fixed.reference.2.1) p)
      (baseSeparation data.bases.base fixed.reference.2.1) := by
    rw [configuration.reference_base_eq]
    exact homega
  have hwindowFixed (stage : Stage) :
      polynomialStageTruncationExponent degree coefficientExponent kappa ≤
        zeta stage * fixed.windowLength :=
    (hwindow stage).le
  obtain ⟨c, C, hc, hCpositive, htransfer⟩ :=
    eventually_typeI_polynomial_digit_weight_transfer data degree cutoff B hdegree hs hcutoff
      hB hcount fixed hp configuration homegaFixed hC hterminal hterminalBound
      hleadingLower coefficientExponent kappa hkappa hwindowFixed
  refine ⟨c, C, hc, hCpositive, ?_⟩
  filter_upwards [htransfer] with Y htransfer
  obtain ⟨_grids, htransfer⟩ := htransfer
  have href := configuration.reference_eq
  rw [href] at htransfer
  simpa only [polynomialReference] using htransfer

/-- Paper: b:sp-I, b:mb-parameters, b:mb-scalechecks,
b:glob-coefficient-uniformity, b:digital-estimate. The full original Type-I
multiplier range and coefficient box imply every local numerical cap.
One outer threshold precedes all polynomials, positions, multipliers,
twists, digit weights, and original subintervals. The normalization is
the original inner length X/m and the saving is on the outer scale X. -/
theorem exists_typeI_polynomial_original_transfer
    (data : GlobalData) (degree : ℕ) (hs : 2 ≤ degree)
    (star : Fin data.bases.count) (referencePosition : Fin (data.positionCount star))
    (hindep : ∀ a, a ≠ star →
      ¬ MultiplicativelyDependent (data.bases.base a) (data.bases.base star))
    {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ data.bases.base star)
    (leadingLower coefficientPower : ℝ) (hleadingLower : 0 < leadingLower) :
    let hdegree : 1 ≤ degree := by omega
    let shape := globalLocalShape data degree 1 hdegree (Or.inl rfl)
    ∃ b epsilon c C : ℝ,
      0 < b ∧ b ≤ 1 / 4 ∧ 0 < epsilon ∧ epsilon ≤ 1 ∧ 0 < c ∧ 0 < C ∧
      ∀ᶠ Xreal : ℝ in atTop,
        ∀ (P : ℝ[X]) (hP : P.natDegree = degree),
        leadingLower ≤ P.coeff degree → P.coeff degree ≤ Xreal ^ epsilon →
        (∀ i < degree, |P.coeff i| ≤ Xreal ^ coefficientPower) →
        ∀ positions : GlobalPosition data,
        (∀ a, Function.Injective (positions a)) →
        (∀ a j, (positions a j : ℝ) ≤ Xreal ^ epsilon) →
        ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Xreal ^ (2 * b) →
        ∀ (twist : ℝ[X]), twist.natDegree ≤ data.twistDegree →
        ∀ weights : LocalWeights shape, (∀ a j, weights a j 0 = 0) →
        ∀ A L : ℕ,
        (∀ n ∈ Finset.Ico A (A + L),
          Xreal / (m : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * (Xreal / (m : ℝ))) →
        ‖((Xreal / (m : ℝ) : ℝ) : ℂ)⁻¹ * ∑ n ∈ Finset.Ico A (A + L),
          originalPolynomialPhase shape P weights (fun _ : Fin 1 => (m : ℝ))
            (fun label : TypeILabel data degree hdegree =>
              (positions label.2.1 label.2.2 : ℝ)) twist (n : ℝ)‖ ≤
          C * Xreal ^ (-c * carryDefect (data.bases.base star)
            (weights star referencePosition)) := by
  let hdegree : 1 ≤ degree := by omega
  let shape := globalLocalShape data degree 1 hdegree (Or.inl rfl)
  obtain ⟨cutoff, B, terminal, hcutoff, _hB, hterminal, _hterminalOne, hconcrete⟩ :=
    exists_typeI_polynomial_concrete_digit_weight_transfer
      data degree hdegree hs star referencePosition hindep hp hpdvd
  let Stage := PolynomialTransferStage shape cutoff
  let zeta : Stage → ℝ := polynomialTransferStageZeta shape cutoff B terminal
  have hzeta (stage : Stage) : 0 < zeta stage :=
    rowZeta_pos (hdegree.trans hcutoff) B
      (Fintype.card (OriginalLabel (LocalLabel shape) (Fin shape.groups) cutoff))
      hterminal stage.val
  let lambda := primeProportion (data.bases.base star) p
  let separation := baseSeparation data.bases.base star
  let omega := testOmega degree lambda separation
  let alpha := testAlpha degree lambda
  have hlambda : 0 < lambda := primeProportion_pos (data.bases.base_ge_two star) hp hpdvd
  have hlambdaOne : lambda ≤ 1 := (primeProportion_bounds (data.bases.base_ge_two star) p).2
  have hseparation : 0 < separation :=
    baseSeparation_pos data.bases.base data.bases.base_ge_two star hindep
  have homega : 0 < omega := (testOmega_bounds hs hlambda hlambdaOne hseparation).1
  have halpha : 0 < alpha := (testAlpha_bounds hs hlambda hlambdaOne).1
  obtain ⟨b, hb, hbSmall, hsplit⟩ :=
    exists_polynomial_outer_cutoff hdegree (fun _ : Stage => alpha) zeta
      (fun _ => halpha) hzeta
  obtain ⟨epsilon, hepsilon, hepsilonOne, hepsilonInner, hepsilonStage, _⟩ :=
    exists_polynomial_common_epsilon hb (fun _ : Stage => omega) zeta
      (fun _ : Stage => omega) zeta (fun _ => homega) (fun _ => homega) hzeta hzeta
  let kappa := 2 / b
  let exponent := kappa * max (degree : ℝ) coefficientPower
  have hkappa : 0 ≤ kappa := by dsimp only [kappa]; positivity
  have hexponent : 0 ≤ exponent :=
    mul_nonneg hkappa ((Nat.cast_nonneg degree).trans (le_max_left _ _))
  obtain ⟨c, C, hc, hC, htransfer⟩ :=
    hconcrete exponent kappa leadingLower hexponent hkappa hleadingLower
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp htransfer
  refine ⟨b, epsilon, (1 / 2 : ℝ) * c, C, hb, hbSmall, hepsilon,
    hepsilonOne, mul_pos (by norm_num) hc, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually
      (eventually_ge_atTop Y₀)] with Xreal hX hthreshold
  intro P hP hleading hleadingUpper hcoefficients positions hinjective hpositions
    m hm hmUpper twist htwist weights hw A L hinterval
  have hmReal : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hbounds := original_typeI_digital_scale_bounds hdegree zeta
    (fun _ : Stage => omega) (fun _ : Stage => alpha)
    (coefficientPower := coefficientPower) hX hb hbSmall hmReal hmUpper
    hzeta (fun _ => homega) (fun _ => halpha) hsplit
    hepsilonOne hepsilonInner hepsilonStage
  obtain ⟨hYlower, _hYone, _hXinner, hmheight, _hstages, hcoefficientsInner,
    hpositionsInner⟩ := hbounds
  have hcoeff : ∀ i ≤ degree, |P.coeff i| ≤ (Xreal / (m : ℝ)) ^ exponent :=
    (hcoefficientsInner P (hleadingLower.trans_le hleading).le
      hleadingUpper hcoefficients).1
  have hpositionY (a : Fin data.bases.count) (j : Fin (data.positionCount a)) :
      (positions a j : ℝ) ≤ Xreal / (m : ℝ) :=
    (hpositionsInner _ (hpositions a j)).1
  have hpositionStage (stage : Stage) (a : Fin data.bases.count)
      (j : Fin (data.positionCount a)) :
      (positions a j : ℝ) ≤ ((Xreal / (m : ℝ)) ^ zeta stage) ^ (omega ^ 4) :=
    (hpositionsInner _ (hpositions a j)).2 stage
  have hcombined (stage : Stage) :
      P.coeff degree * (m : ℝ) ^ degree ≤
        ((Xreal / (m : ℝ)) ^ zeta stage) ^ (alpha / 1000) :=
    original_typeI_combined_leading_scale_bound hs hlambda hlambdaOne hseparation
      hX hb hbSmall (hzeta stage) hmReal hmUpper (hsplit stage)
      (hepsilonStage stage) hleadingUpper
  have hmain := hY₀ (Xreal / (m : ℝ)) (hthreshold.trans hYlower) P hP
    hleading hcoeff positions hinjective hpositionY hpositionStage m hm hmheight
    hcombined twist htwist weights hw A L hinterval
  exact hmain.trans (mul_le_mul_of_nonneg_left
    (powerSaving_of_inner_lower (zero_lt_one.trans_le hX) hYlower hc.le
      (carryDefect_nonneg (data.bases.base star) (weights star referencePosition))) hC.le)

end GelfondSarnak.Transfer
