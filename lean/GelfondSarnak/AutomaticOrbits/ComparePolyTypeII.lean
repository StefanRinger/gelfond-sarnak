import GelfondSarnak.AutomaticOrbits.ComparePolyTypeIIStage
import GelfondSarnak.Transfer.PolynomialTypeIIOriginalTransfer

/-!
# Type-II local models on the original factor-four ranges (degree at least two)

Paper, §`b:rational-models` (Type II) with the parameter choices of `(b:sp-pol)`,
`b:mb-scalechecks` and `b:glob-coefficient-uniformity`, for every outer cutoff `0 < b ≤ 1/4`.
The row parameters, the terminal cap, the window length and the common exponent are chosen as
in `Transfer.exists_typeII_polynomial_concrete_digit_weight_transfer` and
`Transfer.exists_typeII_polynomial_original_transfer` (whose parameter steps are copied here).
For `X^b/4 ≤ M, Y ≤ 4 X^{1-b}` the stage-union exceptional pairs have power density; for every
other pair, every twist, all additive constants in the coefficient box and every original
subinterval of `[Y, 2Y]` the selected stage gives a local model on the outer scale whose label
inputs are truncated on the interval.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.AutomaticOrbits
open Polynomial Transfer PolynomialRows Targets Parameters TestGeometry Filter Local

/-- Paper: §`b:rational-models` (Type II), `b:mb-scalechecks`,
`b:glob-coefficient-uniformity`. -/
theorem cmp_typeII_original_models
    (data : GlobalData) (degree : ℕ) (hs : 2 ≤ degree)
    (star : Fin data.bases.count) (referencePosition : Fin (data.positionCount star))
    (hindep : ∀ a, a ≠ star →
      ¬ MultiplicativelyDependent (data.bases.base a) (data.bases.base star))
    {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ data.bases.base star)
    {b leadingLower : ℝ} (hb : 0 < b) (hbSmall : b ≤ 1 / 4)
    (hleadingLower : 0 < leadingLower) (coefficientPower : ℝ) :
    let hdegree : 1 ≤ degree := by omega
    let shape := globalLocalShape data degree 2 hdegree (Or.inr rfl)
    ∃ epsilon c Cbad scalePower errorConstant errorPower : ℝ,
      0 < epsilon ∧ epsilon ≤ 1 ∧ 0 < c ∧ 0 < Cbad ∧ 0 < scalePower ∧
      1 ≤ errorConstant ∧ 0 < errorPower ∧
      ∃ (cutoff : ℕ) (length : ℝ) (fixed : LocalFixed shape),
        PolynomialConfigurationFacts shape star referencePosition cutoff p length fixed ∧
      ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ,
        X ^ b / 4 ≤ Y → Y ≤ 4 * X ^ (1 - b) →
        ∀ M : ℕ, 1 ≤ M → X ^ b / 4 ≤ (M : ℝ) → (M : ℝ) ≤ 4 * X ^ (1 - b) →
        ∀ P : ℝ[X], P.natDegree = degree →
        leadingLower ≤ P.coeff degree → P.coeff degree ≤ X ^ epsilon →
        (∀ i < degree, |P.coeff i| ≤ X ^ coefficientPower) →
        ∀ positions : GlobalPosition data,
        (∀ a, Function.Injective (positions a)) →
        (∀ a j, (positions a j : ℝ) ≤ X ^ epsilon) →
        ∃ badPairs : Finset (ℕ × ℕ),
          ((badPairs.card : ℝ) ≤ (M : ℝ) ^ 2 * (Cbad * X ^ (-c))) ∧
          ∀ first second : ℕ,
          first ∈ Finset.Ico M (2 * M) → second ∈ Finset.Ico M (2 * M) →
          (first, second) ∉ badPairs →
          ∀ (twist : ℝ[X]), twist.natDegree ≤ data.twistDegree →
          ∀ shift : Fin data.bases.count → ℝ,
          (∀ a, ∀ i < degree, |(P + C (shift a)).coeff i| ≤ X ^ coefficientPower) →
          ∀ (A : ℤ) (L : ℕ),
          (∀ n ∈ Finset.range L,
            Y ≤ ((A + (n : ℤ) : ℤ) : ℝ) ∧ ((A + (n : ℤ) : ℤ) : ℝ) ≤ 2 * Y) →
          ∃ model : CmpModel ⟨shape, fixed⟩ X scalePower
              (fun label n => P.eval ((twoGroupMultiplier first second label.1 : ℝ) * (n : ℝ) +
                (positions label.2.1 label.2.2 : ℝ)) + shift label.2.1)
              (fun n => ∑ group : Fin 2, (-1 : ℝ) ^ group.val *
                twist.eval ((twoGroupMultiplier first second group : ℝ) * (n : ℝ)))
              (fun G => (Y : ℂ)⁻¹ * intervalSum A L G)
              (errorConstant * X ^ (-errorPower)),
            CmpTruncated fixed model.configuration.scale
              (fun label n => P.eval ((twoGroupMultiplier first second label.1 : ℝ) * (n : ℝ) +
                (positions label.2.1 label.2.2 : ℝ)) + shift label.2.1) A L := by
  let hdegree : 1 ≤ degree := by omega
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
  -- Parameters (copied from `exists_typeII_polynomial_concrete_digit_weight_transfer`).
  obtain ⟨cutoff, B, initialTerminal, hcutoff, hC, homega, hB, hcount,
    hinitialTerminal, _hinitialTerminalOne, hinitialTerminalBound⟩ :=
    exists_polynomial_row_parameters shape star hs hindep hp hpdvd
  let terminal := min initialTerminal terminalCap
  have hterminal : 0 < terminal := lt_min hinitialTerminal hterminalCap
  have hterminalBound : terminal ≤ rowTau cutoff
      (Fintype.card (OriginalLabel (LocalLabel shape) (Fin shape.groups) cutoff)) /
        (10000 * B * rowHeightExponent cutoff B) :=
    (min_le_left _ _).trans hinitialTerminalBound
  have hterminalSmall : terminal ≤ terminalCap := min_le_right _ _
  let Stage := PolynomialTransferStage shape cutoff
  let zeta : Stage → ℝ := polynomialTransferStageZeta shape cutoff B terminal
  have hzeta (stage : Stage) : 0 < zeta stage :=
    rowZeta_pos (hdegree.trans hcutoff) B
      (Fintype.card (OriginalLabel (LocalLabel shape) (Fin shape.groups) cutoff))
      hterminal stage.val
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
  obtain ⟨innerGain, CS, hinnerGain, hCS, hstages⟩ :=
    cmp_eventually_typeII_stage_models data degree cutoff B hdegree hs hcutoff hB hcount fixed
      hp configuration homegaFixed hC hterminal hterminalBound hleadingLower
  have htruncation := eventually_uniform_polynomial_stage_truncation
    (fun _ : Stage => fixed) degree coefficientExponent kappa zeta hkappa hzeta hwindowFixed
  obtain ⟨Y0, hY0⟩ := eventually_atTop.mp (hstages.and htruncation)
  -- Outer ranges (copied from `exists_typeII_polynomial_original_transfer`).
  let omega := testOmega degree (primeProportion (data.bases.base star) p)
    (baseSeparation data.bases.base star)
  have homegaPos : 0 < omega :=
    (testOmega_bounds hs
      (primeProportion_pos (data.bases.base_ge_two star) hp hpdvd)
      (primeProportion_bounds (data.bases.base_ge_two star) p).2
      (baseSeparation_pos data.bases.base data.bases.base_ge_two star hindep)).1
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
    hb hC1 hzeta (fun _ => homegaPos) hstageSmall
    hepsilonOne hepsilonInner hepsilonStage
  have hthreshold : ∀ᶠ X : ℝ in atTop, Y0 ≤ X ^ (b / 2) :=
    (tendsto_rpow_atTop (show 0 < b / 2 by positivity)).eventually
      (eventually_ge_atTop Y0)
  let zmin := finiteStageGain zeta
  have hzmin : 0 < zmin := finiteStageGain_pos zeta hzeta
  have hzminLe (stage : Stage) : zmin ≤ zeta stage := finiteStageGain_le zeta stage
  refine ⟨epsilon, c, CS, (b / 2) * zmin, (3 : ℝ) ^ B + 1, (b / 2) * zmin, hepsilon,
    hepsilonOne, hc, hCS, by positivity,
    by have : (0 : ℝ) ≤ (3 : ℝ) ^ B := by positivity
       linarith, by positivity, cutoff, length, fixed, configuration, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_original_bilinear_ranges hb,
    hscales, hthreshold] with X hX hranges hscales hthreshold
  intro Y hYlower hYupper M hM hMlower hMupper P hP hleading hleadingUpper hcoefficients
    positions hinjective hpositions
  have hYpure : X ^ (b / 2) ≤ Y := (hranges Y hYlower hYupper).1
  obtain ⟨hstage, htrunc⟩ := hY0 Y (hthreshold.trans hYpure)
  obtain ⟨grids, hstage⟩ := hstage
  obtain ⟨hMone, hYone, _hXinner, hMinner, hMheight, hpolynomial, hposition⟩ :=
    hscales (M : ℝ) Y hMlower hMupper hYlower hYupper
  have hXpositive : 0 < X := zero_lt_one.trans_le hX
  have hYpos : 0 < Y := zero_lt_one.trans_le hYone
  have hleadNonneg : 0 ≤ P.coeff degree := (hleadingLower.trans_le hleading).le
  have hleadShift (s : ℝ) : (P + C s).coeff degree = P.coeff degree := by
    rw [coeff_add, coeff_C, if_neg (by omega), add_zero]
  have hdegreeShift (s : ℝ) : (P + C s).natDegree = degree := by
    rw [natDegree_add_C, hP]
  have hpositionY (a : Fin data.bases.count) (j : Fin (data.positionCount a)) :
      (positions a j : ℝ) ≤ Y := (hposition _ (hpositions a j)).1
  have hpositionStage (stage : Stage)
      (a : Fin data.bases.count) (j : Fin (data.positionCount a)) :
      (positions a j : ℝ) ≤ (Y ^ zeta stage) ^ (testOmega degree
        (primeProportion (data.bases.base fixed.reference.2.1) p)
        (baseSeparation data.bases.base fixed.reference.2.1) ^ 4) := by
    rw [configuration.reference_base_eq]
    exact (hposition _ (hpositions a j)).2 stage
  have hMheight' (stage : Stage) :
      (Y ^ zeta stage) ^ (5000 * modulusConstant data.bases.count degree) ≤ (M : ℝ) :=
    hMheight stage
  have hleadingInner (stage : Stage) :
      P.coeff degree ≤ (Y ^ zeta stage) ^ (testOmega degree
        (primeProportion (data.bases.base fixed.reference.2.1) p)
        (baseSeparation data.bases.base fixed.reference.2.1) ^ 4 / 100) := by
    rw [configuration.reference_base_eq]
    exact (hpolynomial P hleadNonneg hleadingUpper hcoefficients).2 stage
  have hstageM := hstage P hP hleading hleadingInner positions hinjective hpositionStage M hM
    hMheight'
  obtain ⟨hcard, hcontract⟩ := hstageM
  have hpower : Y ^ (-innerGain) ≤ X ^ (-c) := by
    simpa only [c, mul_one] using powerSaving_of_inner_lower
      (theta := b / 2) (c := innerGain) (defect := (1 : ℝ))
      hXpositive hYpure hinnerGain.le (by norm_num)
  refine ⟨_, hcard.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hpower hCS.le) (sq_nonneg (M : ℝ))), ?_⟩
  intro first second hfirst hsecond hgood twist htwist shift hshift A L hinterval
  obtain ⟨stage, hmodel⟩ := hcontract first second hfirst hsecond hgood twist htwist A L
    hinterval
  obtain ⟨model, hscale⟩ := hmodel shift
  -- The scale and error on the outer scale.
  have hpowerScale : X ^ ((b / 2) * zmin) ≤ Y ^ zeta stage := by
    calc X ^ ((b / 2) * zmin) = (X ^ (b / 2)) ^ zmin := by
            rw [← Real.rpow_mul hXpositive.le]
      _ ≤ Y ^ zmin := Real.rpow_le_rpow (Real.rpow_nonneg hXpositive.le _) hYpure hzmin.le
      _ ≤ Y ^ zeta stage := Real.rpow_le_rpow_of_exponent_le hYone (hzminLe stage)
  have hscaleLower : X ^ ((b / 2) * zmin) ≤ model.configuration.scale := by
    rw [hscale]; exact hpowerScale
  have herror : cmpPolyError B (Y ^ zeta stage) ≤
      ((3 : ℝ) ^ B + 1) * X ^ (-((b / 2) * zmin)) := by
    unfold cmpPolyError
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.rpow_neg (Real.rpow_nonneg hYpos.le _), Real.rpow_one,
      Real.rpow_neg hXpositive.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hXpositive _) hpowerScale
  refine ⟨model.relax hscaleLower herror, ?_⟩
  -- Truncation of the shifted inputs.
  intro n hn label
  rw [CmpModel.relax_scale, hscale]
  have hcenter := hinterval n hn
  have hmultiplierBox :
      1 ≤ twoGroupMultiplier first second label.1 ∧
        twoGroupMultiplier first second label.1 < 2 * M := by
    dsimp only [twoGroupMultiplier]
    split_ifs
    · exact ⟨hM.trans (Finset.mem_Ico.mp hfirst).1, (Finset.mem_Ico.mp hfirst).2⟩
    · exact ⟨hM.trans (Finset.mem_Ico.mp hsecond).1, (Finset.mem_Ico.mp hsecond).2⟩
  have hmultiplierLower : (1 : ℝ) ≤ (twoGroupMultiplier first second label.1 : ℝ) := by
    exact_mod_cast hmultiplierBox.1
  have hmultiplierUpper : (twoGroupMultiplier first second label.1 : ℝ) ≤ 2 * Y ^ kappa := by
    have hlt : (twoGroupMultiplier first second label.1 : ℝ) < 2 * (M : ℝ) := by
      exact_mod_cast hmultiplierBox.2
    exact hlt.le.trans (mul_le_mul_of_nonneg_left hMinner (by norm_num))
  have hcoeffShift : ∀ i ≤ degree, |(P + C (shift label.2.1)).coeff i| ≤
      Y ^ coefficientExponent :=
    (hpolynomial (P + C (shift label.2.1))
      (by rw [hleadShift]; exact hleadNonneg)
      (by rw [hleadShift]; exact hleadingUpper) (hshift label.2.1)).1
  have htr := htrunc (P + C (shift label.2.1)) (hdegreeShift _) hcoeffShift
    (twoGroupMultiplier first second label.1 : ℝ) ((A + (n : ℤ) : ℤ) : ℝ)
    (positions label.2.1 label.2.2 : ℝ) hmultiplierLower hmultiplierUpper
    hcenter.1 hcenter.2 (Nat.cast_nonneg _) (hpositionY label.2.1 label.2.2) stage label.2.1
  simpa only [eval_add, eval_C] using htr

end GelfondSarnak.AutomaticOrbits
