import GelfondSarnak.Transfer.PolynomialRowParameters
import GelfondSarnak.Transfer.PolynomialConcreteConfiguration
import GelfondSarnak.Transfer.PolynomialTypeIIDigitalTransfer
import GelfondSarnak.Transfer.PolynomialGlobalScale
import GelfondSarnak.Transfer.OuterPowerSaving

/-! # Type-II digit-weight transfer on the original factor-four ranges

All row parameters, the fixed configuration, and the finite scale family
are constructed before the polynomial and positions. The original pair
exception is selected before all zero-normalized digit weights.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.Transfer
open Polynomial PolynomialRows Targets Parameters TestGeometry Filter

/-- Paper: b:sp-II, b:sp-rows, b:sp-pol, b:mb-parameters,
b:glob-coefficient-uniformity. The constructed Type-II configuration
supports arbitrary zero-normalized digit weights. The full actual grid
family and its original pair exception precede those weights. -/
theorem exists_typeII_polynomial_concrete_digit_weight_transfer
    (data : GlobalData) (degree : ℕ) (hdegree : 1 ≤ degree) (hs : 2 ≤ degree)
    (star : Fin data.bases.count) (referencePosition : Fin (data.positionCount star))
    (hindep : ∀ a, a ≠ star →
      ¬ MultiplicativelyDependent (data.bases.base a) (data.bases.base star))
    {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ data.bases.base star)
    {leadingLower : ℝ} (hleadingLower : 0 < leadingLower)
    (coefficientExponent kappa terminalCap : ℝ)
    (hcoefficient : 0 ≤ coefficientExponent) (hkappa : 0 ≤ kappa)
    (hterminalCap : 0 < terminalCap) :
    let shape := globalLocalShape data degree 2 hdegree (Or.inr rfl)
    ∃ (cutoff B : ℕ) (terminal length : ℝ) (fixed : LocalFixed shape),
      degree ≤ cutoff ∧ cutoff + 10 ≤ B ∧
      0 < terminal ∧ terminal ≤ 1 ∧ terminal ≤ terminalCap ∧ 0 < length ∧
      PolynomialConfigurationFacts shape star referencePosition cutoff p length fixed ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ Y : ℝ in atTop,
        ∃ grids : PolynomialGridFamily
          (fun _ : PolynomialTransferStage shape cutoff => fixed)
          (fun _ => p) (fun _ => degreeConstant degree)
          (polynomialTransferStageZeta shape cutoff B terminal) Y,
        ∀ (P : ℝ[X]) (hP : P.natDegree = degree), leadingLower ≤ P.coeff degree →
        (∀ i ≤ degree, |P.coeff i| ≤ Y ^ coefficientExponent) →
        (∀ stage : PolynomialTransferStage shape cutoff,
          P.coeff degree ≤ (Y ^ polynomialTransferStageZeta shape cutoff B terminal stage) ^
            (testOmega degree (primeProportion (data.bases.base star) p)
              (baseSeparation data.bases.base star) ^ 4 / 100)) →
        ∀ positions : GlobalPosition data,
        (∀ a, Function.Injective (positions a)) →
        (∀ a j, (positions a j : ℝ) ≤ Y) →
        (∀ stage : PolynomialTransferStage shape cutoff,
          ∀ a j, (positions a j : ℝ) ≤ (Y ^ polynomialTransferStageZeta shape cutoff B terminal stage) ^
            (testOmega degree (primeProportion (data.bases.base star) p)
              (baseSeparation data.bases.base star) ^ 4)) →
        ∀ (M : ℕ) (hM : 1 ≤ M), (M : ℝ) ≤ Y ^ kappa →
        (∀ stage : PolynomialTransferStage shape cutoff,
          (Y ^ polynomialTransferStageZeta shape cutoff B terminal stage) ^
            (5000 * modulusConstant data.bases.count degree) ≤ (M : ℝ)) →
        letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
        let stageGrids := fun stage => (grids stage).grid
        let pairBad := Connection.typeIIStagePairBad data degree hdegree positions
          stageGrids (fun _ => p) (P.coeff degree)
        let badPairs := Connection.originalTypeIIStageBadPairs data degree hdegree positions
          stageGrids (fun _ => p) (P.coeff degree) M
        (∀ outer : FiniteLaw (Fin M),
          (outer.prod (FiniteLaw.uniform (Fin M))).real
            (fun pair => if pairBad (M + pair.1.val) (M + pair.2.val) then 1 else 0) ≤
            C * Y ^ (-c)) ∧
        ((badPairs.card : ℝ) ≤ (M : ℝ) ^ 2 * (C * Y ^ (-c))) ∧
        ∀ first second : ℕ,
        first ∈ Finset.Ico M (2 * M) → second ∈ Finset.Ico M (2 * M) →
        (first, second) ∉ badPairs →
        ∀ (twist : ℝ[X]), twist.natDegree ≤ data.twistDegree →
        ∀ weights : LocalWeights shape, (∀ a j, weights a j 0 = 0) →
        ∀ A L : ℕ,
        (∀ n ∈ Finset.Ico A (A + L), Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y) →
        ‖(Y : ℂ)⁻¹ * ∑ n ∈ Finset.Ico A (A + L),
          originalPolynomialPhase shape P weights
            (fun group : Fin 2 => (twoGroupMultiplier first second group : ℝ))
            (fun label : LocalLabel shape => (positions label.2.1 label.2.2 : ℝ))
            twist (n : ℝ)‖ ≤
          C * Y ^ (-c * carryDefect (data.bases.base star)
            (weights star referencePosition)) := by
  let shape := globalLocalShape data degree 2 hdegree (Or.inr rfl)
  obtain ⟨cutoff, B, initialTerminal, hcutoff, hC, homega, hB, hcount,
    hinitialTerminal, hinitialTerminalOne, hinitialTerminalBound⟩ :=
    exists_polynomial_row_parameters shape star hs hindep hp hpdvd
  let terminal := min initialTerminal terminalCap
  have hterminal : 0 < terminal := lt_min hinitialTerminal hterminalCap
  have hterminalOne : terminal ≤ 1 := (min_le_left _ _).trans hinitialTerminalOne
  have hterminalBound : terminal ≤ rowTau cutoff
      (Fintype.card (OriginalLabel (LocalLabel shape) (Fin shape.groups) cutoff)) /
        (10000 * B * rowHeightExponent cutoff B) :=
    (min_le_left _ _).trans hinitialTerminalBound
  let Stage := PolynomialTransferStage shape cutoff
  let zeta : Stage → ℝ := polynomialTransferStageZeta shape cutoff B terminal
  have hzeta (stage : Stage) : 0 < zeta stage :=
    rowZeta_pos (hdegree.trans hcutoff) B
      (Fintype.card (OriginalLabel (LocalLabel shape) (Fin shape.groups) cutoff))
      hterminal stage.val
  obtain ⟨length, hlengthPositive, hlength, hconfiguration, hwindow⟩ :=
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
    eventually_typeII_polynomial_digit_weight_transfer data degree cutoff B hdegree hs hcutoff
      hB hcount fixed hp configuration homegaFixed hC hterminal hterminalBound
      hleadingLower coefficientExponent kappa hkappa hwindowFixed
  refine ⟨cutoff, B, terminal, length, fixed, hcutoff, hB, hterminal,
    hterminalOne, min_le_right _ _, hlengthPositive, configuration,
    c, C, hc, hCpositive, ?_⟩
  filter_upwards [htransfer] with Y htransfer
  obtain ⟨grids, htransfer⟩ := htransfer
  refine ⟨grids, ?_⟩
  have href := configuration.reference_eq
  rw [href] at htransfer
  simpa only [polynomialReference] using htransfer


/-- Paper: b:sp-II, b:sp-bil, b:mb-scalechecks, b:glob-coefficient-uniformity. The complete original
factor-four ranges give one coefficient-uniform Type-II transfer. The fixed configuration is
constructed, all local scale caps follow from the original ranges, and the actual stage-union
exception precedes every zero-normalized digit weight. The original positive pair laws and the
natural dyadic pair box are kept. -/
theorem exists_typeII_polynomial_original_transfer
    (data : GlobalData) (degree : ℕ) (hdegree : 1 ≤ degree) (hs : 2 ≤ degree)
    (star : Fin data.bases.count) (referencePosition : Fin (data.positionCount star))
    (hindep : ∀ a, a ≠ star →
      ¬ MultiplicativelyDependent (data.bases.base a) (data.bases.base star))
    {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ data.bases.base star)
    {b leadingLower : ℝ} (hb : 0 < b) (hbSmall : b ≤ 1 / 4)
    (hleadingLower : 0 < leadingLower) (coefficientPower : ℝ) :
    let shape := globalLocalShape data degree 2 hdegree (Or.inr rfl)
    ∃ epsilon c C : ℝ,
      0 < epsilon ∧ epsilon ≤ 1 ∧ epsilon ≤ b / 2 ∧ 0 < c ∧ 0 < C ∧
      ∃ (cutoff B : ℕ) (terminal length : ℝ) (fixed : LocalFixed shape),
        degree ≤ cutoff ∧ cutoff + 10 ≤ B ∧
        0 < terminal ∧ terminal ≤ 1 ∧
        terminal ≤ b / (20000 * modulusConstant data.bases.count degree) ∧
        0 < length ∧
        PolynomialConfigurationFacts shape star referencePosition cutoff p length fixed ∧
        ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ,
          X ^ b / 4 ≤ Y → Y ≤ 4 * X ^ (1 - b) →
          ∃ grids : PolynomialGridFamily
            (fun _ : PolynomialTransferStage shape cutoff => fixed)
            (fun _ => p) (fun _ => degreeConstant degree)
            (polynomialTransferStageZeta shape cutoff B terminal) Y,
          ∀ (M : ℕ) (hM : 1 ≤ M),
          X ^ b / 4 ≤ (M : ℝ) → (M : ℝ) ≤ 4 * X ^ (1 - b) →
          ∀ (P : ℝ[X]) (hP : P.natDegree = degree),
          leadingLower ≤ P.coeff degree → P.coeff degree ≤ X ^ epsilon →
          (∀ i < degree, |P.coeff i| ≤ X ^ coefficientPower) →
          ∀ positions : GlobalPosition data,
          (∀ a, Function.Injective (positions a)) →
          (∀ a j, (positions a j : ℝ) ≤ X ^ epsilon) →
          letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
          let stageGrids := fun stage => (grids stage).grid
          let pairBad := Connection.typeIIStagePairBad data degree hdegree positions
            stageGrids (fun _ => p) (P.coeff degree)
          let badPairs := Connection.originalTypeIIStageBadPairs data degree hdegree positions
            stageGrids (fun _ => p) (P.coeff degree) M
          badPairs ⊆ (Finset.Ico M (2 * M)).product (Finset.Ico M (2 * M)) ∧
          (∀ outer : FiniteLaw (Fin M),
            (outer.prod (FiniteLaw.uniform (Fin M))).real
              (fun pair => if pairBad (M + pair.1.val) (M + pair.2.val) then 1 else 0) ≤
              C * X ^ (-c)) ∧
          ((badPairs.card : ℝ) ≤ (M : ℝ) ^ 2 * (C * X ^ (-c))) ∧
          ∀ first second : ℕ,
          first ∈ Finset.Ico M (2 * M) → second ∈ Finset.Ico M (2 * M) →
          (first, second) ∉ badPairs →
          ∀ twist : ℝ[X], twist.natDegree ≤ data.twistDegree →
          ∀ weights : LocalWeights shape, (∀ a j, weights a j 0 = 0) →
          ∀ A L : ℕ,
          (∀ n ∈ Finset.Ico A (A + L), Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y) →
          ‖(Y : ℂ)⁻¹ * ∑ n ∈ Finset.Ico A (A + L),
            originalPolynomialPhase shape P weights
              (fun group : Fin 2 => (twoGroupMultiplier first second group : ℝ))
              (fun label : LocalLabel shape => (positions label.2.1 label.2.2 : ℝ))
              twist (n : ℝ)‖ ≤
            C * X ^ (-c * carryDefect (data.bases.base star)
              (weights star referencePosition)) := by
  let shape := globalLocalShape data degree 2 hdegree (Or.inr rfl)
  let C1 := modulusConstant data.bases.count degree
  have hC1 : 0 < C1 := by
    have hlarge := modulusConstant_lower data.bases.count hs
    have hdegreeConstant := degreeConstant_ge_one hs
    dsimp only [C1]
    linarith
  let coefficientExponent := (2 / b) * max (degree : ℝ) coefficientPower
  let kappa := 2 / b
  let terminalCap := b / (20000 * C1)
  have hcoefficient : 0 ≤ coefficientExponent := by
    have hmax : 0 ≤ max (degree : ℝ) coefficientPower :=
      (Nat.cast_nonneg degree).trans (le_max_left _ _)
    exact mul_nonneg (div_nonneg (by norm_num) hb.le) hmax
  have hkappa : 0 ≤ kappa := div_nonneg (by norm_num) hb.le
  have hterminalCap : 0 < terminalCap := by dsimp only [terminalCap]; positivity
  obtain ⟨cutoff, B, terminal, length, fixed, hcutoff, hB,
    hterminal, hterminalOne, hterminalSmall, hlength, configuration,
    innerGain, C, hinnerGain, hC, htransfer⟩ :=
    exists_typeII_polynomial_concrete_digit_weight_transfer
      data degree hdegree hs star referencePosition hindep hp hpdvd hleadingLower
      coefficientExponent kappa terminalCap hcoefficient hkappa hterminalCap
  let Stage := PolynomialTransferStage shape cutoff
  let zeta : Stage → ℝ := polynomialTransferStageZeta shape cutoff B terminal
  let omega := testOmega degree (primeProportion (data.bases.base star) p)
    (baseSeparation data.bases.base star)
  have homega : 0 < omega :=
    (testOmega_bounds hs
      (primeProportion_pos (data.bases.base_ge_two star) hp hpdvd)
      (primeProportion_bounds (data.bases.base_ge_two star) p).2
      (baseSeparation_pos data.bases.base data.bases.base_ge_two star hindep)).1
  have hzeta (stage : Stage) : 0 < zeta stage :=
    rowZeta_pos (hdegree.trans hcutoff) B
      (Fintype.card (OriginalLabel (LocalLabel shape) (Fin shape.groups) cutoff))
      hterminal stage.val
  have hstageSmall (stage : Stage) : zeta stage ≤ b / (20000 * C1) :=
    (rowZeta_le_terminal (hdegree.trans hcutoff) B
      (Fintype.card (OriginalLabel (LocalLabel shape) (Fin shape.groups) cutoff))
      stage.val hterminal.le).trans hterminalSmall
  let reserve : Stage → ℝ := fun stage => b * omega ^ 4 * zeta stage / 1000
  have hreserve (stage : Stage) : 0 < reserve stage := by
    have hz := hzeta stage
    dsimp only [reserve]
    positivity
  let epsilon := min (1 : ℝ) (min (b / 2) (finiteStageGain reserve))
  have hepsilon : 0 < epsilon :=
    lt_min zero_lt_one (lt_min (by positivity) (finiteStageGain_pos reserve hreserve))
  have hepsilonOne : epsilon ≤ 1 := min_le_left _ _
  have hepsilonInner : epsilon ≤ b / 2 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hepsilonGain : epsilon ≤ finiteStageGain reserve :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hepsilonStage (stage : Stage) :
      epsilon ≤ b * omega ^ 4 * zeta stage / 1000 :=
    hepsilonGain.trans (finiteStageGain_le reserve stage)
  let c := (b / 2) * innerGain
  have hc : 0 < c := mul_pos (by positivity) hinnerGain
  have hscales := eventually_original_typeII_digital_scale_bounds
    (coefficientPower := coefficientPower) hdegree zeta (fun _ => omega)
    hb hC1 hzeta (fun _ => homega) hstageSmall
    hepsilonOne hepsilonInner hepsilonStage
  obtain ⟨Y0, hY0⟩ := eventually_atTop.mp htransfer
  have hthreshold : ∀ᶠ X : ℝ in atTop, Y0 ≤ X ^ (b / 2) :=
    (tendsto_rpow_atTop (show 0 < b / 2 by positivity)).eventually
      (eventually_ge_atTop Y0)
  refine ⟨epsilon, c, C, hepsilon, hepsilonOne, hepsilonInner, hc, hC,
    cutoff, B, terminal, length, fixed, hcutoff, hB, hterminal,
    hterminalOne, hterminalSmall, hlength, configuration, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_original_bilinear_ranges hb,
    hscales, hthreshold] with X hX hranges hscales hthreshold
  intro Y hYlower hYupper
  have hYpure : X ^ (b / 2) ≤ Y := (hranges Y hYlower hYupper).1
  obtain ⟨grids, htransfer⟩ := hY0 Y (hthreshold.trans hYpure)
  refine ⟨grids, ?_⟩
  intro M hM hMlower hMupper P hP hleading hleadingUpper hcoefficients
    positions hinjective hpositions
  dsimp only
  letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  obtain ⟨hMone, hYone, hXinner, hMinner, hMheight, hpolynomial, hposition⟩ :=
    hscales (M : ℝ) Y hMlower hMupper hYlower hYupper
  obtain ⟨hcoefficientsInner, hleadingInner⟩ :=
    hpolynomial P (hleadingLower.trans_le hleading).le hleadingUpper hcoefficients
  have hpositionY (a : Fin data.bases.count) (j : Fin (data.positionCount a)) :
      (positions a j : ℝ) ≤ Y := (hposition _ (hpositions a j)).1
  have hpositionStage (stage : Stage)
      (a : Fin data.bases.count) (j : Fin (data.positionCount a)) :
      (positions a j : ℝ) ≤ (Y ^ zeta stage) ^ (omega ^ 4) :=
    (hposition _ (hpositions a j)).2 stage
  obtain ⟨hmass, hcard, hcontract⟩ :=
    htransfer P hP hleading hcoefficientsInner hleadingInner positions hinjective
      hpositionY hpositionStage M hM hMinner hMheight
  have hXpositive : 0 < X := zero_lt_one.trans_le hX
  have hpower : Y ^ (-innerGain) ≤ X ^ (-c) := by
    simpa only [c, mul_one] using powerSaving_of_inner_lower
      (theta := b / 2) (c := innerGain) (defect := (1 : ℝ))
      hXpositive hYpure hinnerGain.le (by norm_num)
  have herror : C * Y ^ (-innerGain) ≤ C * X ^ (-c) :=
    mul_le_mul_of_nonneg_left hpower hC.le
  refine ⟨?_, fun outer => (hmass outer).trans herror,
    hcard.trans (mul_le_mul_of_nonneg_left herror (sq_nonneg (M : ℝ))), ?_⟩
  · rintro ⟨first, second⟩ hbad
    have hmem := (Connection.mem_originalTypeIIStageBadPairs data degree hdegree
      positions (fun stage => (grids stage).grid) (fun _ => p)
      (P.coeff degree) M first second).mp hbad
    exact Finset.mem_product.mpr ⟨hmem.1, hmem.2.1⟩
  · intro first second hfirst hsecond hgood twist htwist weights hw A L hinterval
    have hsum := hcontract first second hfirst hsecond hgood twist htwist weights hw
      A L hinterval
    have hgain := powerSaving_of_inner_lower hXpositive hYpure hinnerGain.le
      (carryDefect_nonneg (data.bases.base star) (weights star referencePosition))
    exact hsum.trans (mul_le_mul_of_nonneg_left hgain hC.le)

end GelfondSarnak.Transfer
