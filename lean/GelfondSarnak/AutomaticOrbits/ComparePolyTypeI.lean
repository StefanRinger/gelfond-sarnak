import GelfondSarnak.AutomaticOrbits.ComparePolyTypeIStage
import GelfondSarnak.Transfer.PolynomialTypeIOriginalTransfer

/-!
# Type-I local models on the original range (degree at least two)

Paper, §`b:rational-models` (Type I) with the parameter choices of `(b:sp-pol)`,
`b:mb-scalechecks` and `b:glob-coefficient-uniformity`. The row family, the stopping stages,
the outer cutoff `b`, the common exponent `ε` and the concrete window length are chosen as in
`Transfer.exists_typeI_polynomial_original_transfer` (whose parameter steps are copied here).
For every multiplier `m ≤ X^{2b}`, every original subinterval of `[X/m, 2X/m]` and all additive
constants `b_a` with `|b_a| ≤ X^{B}` (in the form of a coefficient bound for `P + b_a`), the
selected stage gives a local model on the outer scale `X` whose label inputs stay below the full
window range on the interval (the truncation of `(b:sp-pol)`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.AutomaticOrbits
open Polynomial Transfer PolynomialRows Targets Parameters TestGeometry Filter Local

/-- Paper: §`b:rational-models` (Type I), `b:mb-scalechecks`,
`b:glob-coefficient-uniformity`. One configuration and one threshold precede every polynomial
in the coefficient box, every position, multiplier `m ≤ X^{2b}`, twist, additive constant and
original subinterval of `[X/m, 2X/m]`; the selected stage gives a local model on the outer scale
with a power error, and the label inputs are truncated on the interval. -/
theorem cmp_typeI_original_models
    (data : GlobalData) (degree : ℕ) (hs : 2 ≤ degree)
    (star : Fin data.bases.count) (referencePosition : Fin (data.positionCount star))
    (hindep : ∀ a, a ≠ star →
      ¬ MultiplicativelyDependent (data.bases.base a) (data.bases.base star))
    {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ data.bases.base star)
    (leadingLower coefficientPower : ℝ) (hleadingLower : 0 < leadingLower) :
    let hdegree : 1 ≤ degree := by omega
    let shape := globalLocalShape data degree 1 hdegree (Or.inl rfl)
    ∃ b epsilon scalePower errorConstant errorPower : ℝ,
      0 < b ∧ b ≤ 1 / 4 ∧ 0 < epsilon ∧ epsilon ≤ 1 ∧ 0 < scalePower ∧
      1 ≤ errorConstant ∧ 0 < errorPower ∧
      ∃ (cutoff : ℕ) (length : ℝ) (fixed : LocalFixed shape),
        PolynomialConfigurationFacts shape star referencePosition cutoff p length fixed ∧
      ∀ᶠ X : ℝ in atTop,
        ∀ P : ℝ[X], P.natDegree = degree →
        leadingLower ≤ P.coeff degree → P.coeff degree ≤ X ^ epsilon →
        ∀ positions : GlobalPosition data,
        (∀ a, Function.Injective (positions a)) →
        (∀ a j, (positions a j : ℝ) ≤ X ^ epsilon) →
        ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ X ^ (2 * b) →
        ∀ (twist : ℝ[X]), twist.natDegree ≤ data.twistDegree →
        ∀ shift : Fin data.bases.count → ℝ,
        (∀ a, ∀ i < degree, |(P + C (shift a)).coeff i| ≤ X ^ coefficientPower) →
        ∀ (A : ℤ) (L : ℕ),
        (∀ n ∈ Finset.range L,
          X / (m : ℝ) ≤ ((A + (n : ℤ) : ℤ) : ℝ) ∧
            ((A + (n : ℤ) : ℤ) : ℝ) ≤ 2 * (X / (m : ℝ))) →
        ∃ model : CmpModel ⟨shape, fixed⟩ X scalePower
            (fun label n => P.eval ((m : ℝ) * (n : ℝ) + (positions label.2.1 label.2.2 : ℝ)) +
              shift label.2.1)
            (fun n => ∑ group : Fin 1,
              (-1 : ℝ) ^ group.val * twist.eval ((m : ℝ) * (n : ℝ)))
            (fun G => ((X / (m : ℝ) : ℝ) : ℂ)⁻¹ * intervalSum A L G)
            (errorConstant * X ^ (-errorPower)),
          CmpTruncated fixed model.configuration.scale
            (fun label n => P.eval ((m : ℝ) * (n : ℝ) + (positions label.2.1 label.2.2 : ℝ)) +
              shift label.2.1) A L := by
  let hdegree : 1 ≤ degree := by omega
  let shape := globalLocalShape data degree 1 hdegree (Or.inl rfl)
  obtain ⟨cutoff, B, terminal, hcutoff, hC, homega, hB, hcount,
    hterminal, _hterminalOne, hterminalBound⟩ :=
    exists_polynomial_row_parameters shape star hs hindep hp hpdvd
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
  have homegaPos : 0 < omega := (testOmega_bounds hs hlambda hlambdaOne hseparation).1
  have halpha : 0 < alpha := (testAlpha_bounds hs hlambda hlambdaOne).1
  obtain ⟨b, hb, hbSmall, hsplit⟩ :=
    exists_polynomial_outer_cutoff hdegree (fun _ : Stage => alpha) zeta
      (fun _ => halpha) hzeta
  obtain ⟨epsilon, hepsilon, hepsilonOne, hepsilonInner, hepsilonStage, _⟩ :=
    exists_polynomial_common_epsilon hb (fun _ : Stage => omega) zeta
      (fun _ : Stage => omega) zeta (fun _ => homegaPos) (fun _ => homegaPos) hzeta hzeta
  let kappa := 2 / b
  let exponent := kappa * max (degree : ℝ) coefficientPower
  have hkappa : 0 ≤ kappa := by dsimp only [kappa]; positivity
  have hexponent : 0 ≤ exponent :=
    mul_nonneg hkappa ((Nat.cast_nonneg degree).trans (le_max_left _ _))
  obtain ⟨length, _hlengthPositive, hlength, hconfiguration, hwindow⟩ :=
    exists_polynomial_concrete_configuration shape star referencePosition hs
      cutoff hcutoff hindep hp hpdvd exponent kappa hexponent hkappa zeta hzeta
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
      polynomialStageTruncationExponent degree exponent kappa ≤
        zeta stage * fixed.windowLength :=
    (hwindow stage).le
  have hstages := cmp_eventually_typeI_stage_models data degree cutoff B hdegree hs hcutoff
    hB hcount fixed hp configuration homegaFixed hC hterminal hterminalBound hleadingLower
  have htruncation := eventually_uniform_polynomial_typeI_stage_truncation
    (fun _ : Stage => fixed) degree exponent kappa zeta hkappa hzeta hwindowFixed
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp (hstages.and htruncation)
  let zmin := finiteStageGain zeta
  have hzmin : 0 < zmin := finiteStageGain_pos zeta hzeta
  have hzminLe (stage : Stage) : zmin ≤ zeta stage := finiteStageGain_le zeta stage
  refine ⟨b, epsilon, zmin / 2, (3 : ℝ) ^ B + 1, zmin / 2, hb, hbSmall, hepsilon,
    hepsilonOne, by positivity, by have : (0 : ℝ) ≤ (3 : ℝ) ^ B := by positivity
                                   linarith, by positivity,
    cutoff, length, fixed, configuration, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually
      (eventually_ge_atTop Y₀)] with X hX hthreshold
  intro P hP hleading hleadingUpper positions hinjective hpositions m hm hmUpper twist htwist
    shift hshift A L hinterval
  have hmReal : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hbounds := original_typeI_digital_scale_bounds hdegree zeta
    (fun _ : Stage => omega) (fun _ : Stage => alpha)
    (coefficientPower := coefficientPower) hX hb hbSmall hmReal hmUpper
    hzeta (fun _ => homegaPos) (fun _ => halpha) hsplit
    hepsilonOne hepsilonInner hepsilonStage
  obtain ⟨hYlower, hYone, _hXinner, hmheight, _hstagesBound, hcoefficientsInner,
    hpositionsInner⟩ := hbounds
  let Y := X / (m : ℝ)
  have hpositionY (a : Fin data.bases.count) (j : Fin (data.positionCount a)) :
      (positions a j : ℝ) ≤ Y :=
    (hpositionsInner _ (hpositions a j)).1
  have hpositionStage (stage : Stage) (a : Fin data.bases.count)
      (j : Fin (data.positionCount a)) :
      (positions a j : ℝ) ≤ (Y ^ zeta stage) ^ (testOmega degree
        (primeProportion (data.bases.base fixed.reference.2.1) p)
        (baseSeparation data.bases.base fixed.reference.2.1) ^ 4) := by
    rw [configuration.reference_base_eq]
    exact (hpositionsInner _ (hpositions a j)).2 stage
  have hcombined (stage : Stage) :
      P.coeff degree * (m : ℝ) ^ degree ≤
        (Y ^ zeta stage) ^ (testAlpha degree
          (primeProportion (data.bases.base fixed.reference.2.1) p) / 1000) := by
    rw [configuration.reference_base_eq]
    exact original_typeI_combined_leading_scale_bound hs hlambda hlambdaOne hseparation
      hX hb hbSmall (hzeta stage) hmReal hmUpper (hsplit stage)
      (hepsilonStage stage) hleadingUpper
  obtain ⟨hstage, htrunc⟩ := hY₀ Y (hthreshold.trans hYlower)
  obtain ⟨stage, hmodel⟩ := hstage P hP hleading positions hinjective hpositionStage m hm
    hcombined twist htwist A L hinterval
  obtain ⟨model, hscale⟩ := hmodel shift
  have hXpos : 0 < X := zero_lt_one.trans_le hX
  have hYpos : 0 < Y := zero_lt_one.trans_le hYone
  -- The scale and error on the outer scale.
  have hpowerScale : X ^ (zmin / 2) ≤ Y ^ zeta stage := by
    calc X ^ (zmin / 2) = (X ^ (1 / 2 : ℝ)) ^ zmin := by
            rw [← Real.rpow_mul hXpos.le]; ring_nf
      _ ≤ Y ^ zmin := Real.rpow_le_rpow (Real.rpow_nonneg hXpos.le _) hYlower hzmin.le
      _ ≤ Y ^ zeta stage := Real.rpow_le_rpow_of_exponent_le hYone (hzminLe stage)
  have hscaleLower : X ^ (zmin / 2) ≤ model.configuration.scale := by
    rw [hscale]; exact hpowerScale
  have herror : cmpPolyError B (Y ^ zeta stage) ≤ ((3 : ℝ) ^ B + 1) * X ^ (-(zmin / 2)) := by
    unfold cmpPolyError
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.rpow_neg (Real.rpow_nonneg hYpos.le _), Real.rpow_one,
      Real.rpow_neg hXpos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hXpos _) hpowerScale
  refine ⟨model.relax hscaleLower herror, ?_⟩
  -- Truncation of the shifted inputs.
  intro n hn label
  rw [CmpModel.relax_scale, hscale]
  have hcenter := hinterval n hn
  have hdegreeShift : (P + C (shift label.2.1)).natDegree = degree := by
    rw [natDegree_add_C, hP]
  have hleadShift : (P + C (shift label.2.1)).coeff degree = P.coeff degree := by
    rw [coeff_add, coeff_C, if_neg (by omega), add_zero]
  have hcoeffShift : ∀ i ≤ degree, |(P + C (shift label.2.1)).coeff i| ≤ Y ^ exponent := by
    have h := (hcoefficientsInner (P + C (shift label.2.1))
      (by rw [hleadShift]; exact (hleadingLower.trans_le hleading).le)
      (by rw [hleadShift]; exact hleadingUpper) (hshift label.2.1)).1
    exact h
  have htr := htrunc (P + C (shift label.2.1)) hdegreeShift hcoeffShift (m : ℝ)
    ((A + (n : ℤ) : ℤ) : ℝ) (positions label.2.1 label.2.2 : ℝ) hmReal hmheight
    hcenter.1 hcenter.2 (Nat.cast_nonneg _) (hpositionY label.2.1 label.2.2) stage label.2.1
  simpa only [eval_add, eval_C] using htr

end GelfondSarnak.AutomaticOrbits
