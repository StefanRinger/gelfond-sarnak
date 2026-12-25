module

public import GelfondSarnak.Transfer.OuterPowerSaving
public import GelfondSarnak.Transfer.PolynomialGlobalScale
public import GelfondSarnak.Transfer.PolynomialRows.ScaleParameters
public import GelfondSarnak.Transfer.PolynomialRows.TypeIConnection.ScalarCore

@[expose] public section

/-! # A common outer parameter choice for both original polynomial ranges

The Type-I stages are fixed first. They determine the splitting exponent.
Only then is the Type-II terminal scale capped and its full finite stage
family formed. A single positive position exponent pays every stage in
both branches. No polynomial, coefficient, position, frequency, multiplier,
interval, or exceptional set participates in these choices.
-/

set_option autoImplicit false

namespace GelfondSarnak.Transfer
noncomputable section
open Classical Polynomial PolynomialRows Parameters TestGeometry Filter

/-- Paper: b:sp-rows, b:mb-parameters, b:mb-scalechecks.
Paper: b:sp-rows, b:mb-parameters, b:mb-scalechecks.
The complete Type-I scale family determines a positive splitting exponent
before any Type-II scale or coefficient-growth parameter is selected.
The index may also include the selected base and reference position. -/
theorem exists_polynomial_outer_cutoff {Stage : Type*} [Fintype Stage]
    {degree : ℕ} (hdegree : 1 ≤ degree) (alpha zeta : Stage → ℝ)
    (halpha : ∀ stage, 0 < alpha stage) (hzeta : ∀ stage, 0 < zeta stage) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 / 4 ∧
      ∀ stage, b ≤ alpha stage * zeta stage / (10 ^ 6 * (degree : ℝ)) := by
  let reserve : Stage → ℝ :=
    fun stage => alpha stage * zeta stage / (10 ^ 6 * (degree : ℝ))
  have hdegreeReal : (0 : ℝ) < degree := by
    exact_mod_cast (show 0 < degree by omega)
  have hreserve (stage : Stage) : 0 < reserve stage := by
    dsimp only [reserve]
    have ha := halpha stage
    have hz := hzeta stage
    positivity
  let b := min (1 / 4 : ℝ) (finiteStageGain reserve)
  refine ⟨b, lt_min (by norm_num) (finiteStageGain_pos reserve hreserve),
    min_le_left _ _, ?_⟩
  intro stage
  exact (min_le_right _ _).trans (finiteStageGain_le reserve stage)

/-- Paper: b:mb-scalechecks, b:glob-coefficient-uniformity.
Paper: b:mb-scalechecks, b:glob-coefficient-uniformity.
After both complete stage families are fixed, one positive exponent pays
their leading-coefficient and position bounds simultaneously. The indices
may include every possible selected base and reference position. -/
theorem exists_polynomial_common_epsilon
    {StageI StageII : Type*} [Fintype StageI] [Fintype StageII]
    {b : ℝ} (hb : 0 < b)
    (omegaI zetaI : StageI → ℝ) (omegaII zetaII : StageII → ℝ)
    (homegaI : ∀ stage, 0 < omegaI stage)
    (homegaII : ∀ stage, 0 < omegaII stage)
    (hzetaI : ∀ stage, 0 < zetaI stage)
    (hzetaII : ∀ stage, 0 < zetaII stage) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon ≤ 1 ∧ epsilon ≤ b / 2 ∧
      (∀ stage, epsilon ≤ b * omegaI stage ^ 4 * zetaI stage / 1000) ∧
      (∀ stage, epsilon ≤ b * omegaII stage ^ 4 * zetaII stage / 1000) := by
  let reserveI : StageI → ℝ := fun stage => b * omegaI stage ^ 4 * zetaI stage / 1000
  let reserveII : StageII → ℝ := fun stage => b * omegaII stage ^ 4 * zetaII stage / 1000
  have hreserveI (stage : StageI) : 0 < reserveI stage := by
    dsimp only [reserveI]
    have ho := homegaI stage
    have hz := hzetaI stage
    positivity
  have hreserveII (stage : StageII) : 0 < reserveII stage := by
    dsimp only [reserveII]
    have ho := homegaII stage
    have hz := hzetaII stage
    positivity
  let epsilon := min 1 (min (b / 2)
    (min (finiteStageGain reserveI) (finiteStageGain reserveII)))
  have hepsilon : 0 < epsilon :=
    lt_min zero_lt_one (lt_min (by positivity)
      (lt_min (finiteStageGain_pos reserveI hreserveI)
        (finiteStageGain_pos reserveII hreserveII)))
  have hepsilonInner : epsilon ≤ b / 2 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hepsilonStages : epsilon ≤
      min (finiteStageGain reserveI) (finiteStageGain reserveII) :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨epsilon, hepsilon, min_le_left _ _, hepsilonInner, ?_, ?_⟩
  · intro stage
    exact (hepsilonStages.trans (min_le_left _ _)).trans (finiteStageGain_le reserveI stage)
  · intro stage
    exact (hepsilonStages.trans (min_le_right _ _)).trans (finiteStageGain_le reserveII stage)

/-- Paper: b:sp-rows, b:mb-parameters, b:mb-scalechecks,
b:glob-coefficient-uniformity. Paper: b:sp-rows, b:mb-parameters, b:mb-scalechecks,
b:glob-coefficient-uniformity. The literal recursive row scales admit a
common outer choice in the required order: the Type-I family determines
`b`, the Type-II terminal is then decreased, and a single `epsilon` is
chosen after both finite families. The original terminal reserve is
preserved, so every earlier Type-II row and weight margin remains usable. -/
theorem exists_polynomial_two_branch_scales
    (degree cutoffI budgetI stagesI cutoffII budgetII stagesII : ℕ)
    (hdegree : 1 ≤ degree) (hcutoffI : degree ≤ cutoffI)
    (hcutoffII : degree ≤ cutoffII)
    {alpha omega C1 terminalI initialTerminalII : ℝ}
    (halpha : 0 < alpha) (homega : 0 < omega) (hC1 : 0 < C1)
    (hterminalI : 0 < terminalI) (hinitialTerminalII : 0 < initialTerminalII) :
    ∃ b terminalII epsilon : ℝ,
      0 < b ∧ b ≤ 1 / 4 ∧
      terminalII = min initialTerminalII (b / (20000 * C1)) ∧
      0 < terminalII ∧ terminalII ≤ initialTerminalII ∧
      0 < epsilon ∧ epsilon ≤ 1 ∧ epsilon ≤ b / 2 ∧
      (∀ stage : Fin (stagesI + 1),
        0 < rowZeta cutoffI budgetI stagesI terminalI stage.val ∧
        b ≤ alpha * rowZeta cutoffI budgetI stagesI terminalI stage.val /
          (10 ^ 6 * (degree : ℝ)) ∧
        epsilon ≤ b * omega ^ 4 *
          rowZeta cutoffI budgetI stagesI terminalI stage.val / 1000) ∧
      (∀ stage : Fin (stagesII + 1),
        0 < rowZeta cutoffII budgetII stagesII terminalII stage.val ∧
        rowZeta cutoffII budgetII stagesII terminalII stage.val ≤ b / (20000 * C1) ∧
        epsilon ≤ b * omega ^ 4 *
          rowZeta cutoffII budgetII stagesII terminalII stage.val / 1000) := by
  let zetaI : Fin (stagesI + 1) → ℝ :=
    fun stage => rowZeta cutoffI budgetI stagesI terminalI stage.val
  have hzetaI (stage : Fin (stagesI + 1)) : 0 < zetaI stage :=
    rowZeta_pos (hdegree.trans hcutoffI) budgetI stagesI hterminalI stage.val
  obtain ⟨b, hb, hbSmall, hsplit⟩ :=
    exists_polynomial_outer_cutoff hdegree (fun _ => alpha) zetaI (fun _ => halpha) hzetaI
  let terminalII := min initialTerminalII (b / (20000 * C1))
  have hterminalII : 0 < terminalII := lt_min hinitialTerminalII (by positivity)
  let zetaII : Fin (stagesII + 1) → ℝ :=
    fun stage => rowZeta cutoffII budgetII stagesII terminalII stage.val
  have hzetaII (stage : Fin (stagesII + 1)) : 0 < zetaII stage :=
    rowZeta_pos (hdegree.trans hcutoffII) budgetII stagesII hterminalII stage.val
  have hstageII (stage : Fin (stagesII + 1)) : zetaII stage ≤ b / (20000 * C1) :=
    (rowZeta_le_terminal (hdegree.trans hcutoffII) budgetII stagesII stage.val
      hterminalII.le).trans (min_le_right _ _)
  obtain ⟨epsilon, hepsilon, hepsilonOne, hepsilonInner, hepsilonI, hepsilonII⟩ :=
    exists_polynomial_common_epsilon hb (fun _ => omega) zetaI (fun _ => omega) zetaII
      (fun _ => homega) (fun _ => homega) hzetaI hzetaII
  refine ⟨b, terminalII, epsilon, hb, hbSmall, rfl, hterminalII,
    min_le_left _ _, hepsilon, hepsilonOne, hepsilonInner, ?_, ?_⟩
  · intro stage
    exact ⟨hzetaI stage, hsplit stage, hepsilonI stage⟩
  · intro stage
    exact ⟨hzetaII stage, hstageII stage, hepsilonII stage⟩

/-- Paper: b:sp-I, b:mb-scalechecks, b:glob-coefficient-uniformity.
Paper: b:sp-I, b:mb-scalechecks, b:glob-coefficient-uniformity.
On the complete original multiplier range, the common outer bounds
actually imply the combined leading-coefficient and multiplier condition
used by the Type-I digital transfer. The two reserves are not left as
separate assumptions at this numerical endpoint. -/
theorem original_typeI_combined_leading_scale_bound
    {degree : ℕ} (hdegree : 2 ≤ degree)
    {lambda separation X m b zeta epsilon leading : ℝ}
    (hlambda : 0 < lambda) (hlambdaOne : lambda ≤ 1) (hseparation : 0 < separation)
    (hX : 1 ≤ X) (hb : 0 < b) (hbSmall : b ≤ 1 / 4)
    (hzeta : 0 < zeta) (hm : 1 ≤ m) (hmUpper : m ≤ X ^ (2 * b))
    (hsplit : b ≤ testAlpha degree lambda * zeta / (10 ^ 6 * (degree : ℝ)))
    (hepsilon : epsilon ≤ b * testOmega degree lambda separation ^ 4 * zeta / 1000)
    (hleading : leading ≤ X ^ epsilon) :
    leading * m ^ degree ≤ ((X / m) ^ zeta) ^ (testAlpha degree lambda / 1000) := by
  have halpha := (testAlpha_bounds hdegree hlambda hlambdaOne).1
  have homega := (testOmega_bounds hdegree hlambda hlambdaOne hseparation).1
  have hY := typeI_inner_scale_common_range hX hm hbSmall hmUpper
  have hYone : 1 ≤ X / m :=
    (Real.one_le_rpow hX (by positivity : 0 ≤ b / 2)).trans hY
  have hN : 1 ≤ (X / m) ^ zeta := Real.one_le_rpow hYone hzeta.le
  have hleadingInner := (polynomial_global_small_value_bound hX hb hzeta homega hY
    hepsilon hleading).1
  have hmultiplierInner := polynomial_typeI_multiplier_power_bound (by omega : 1 ≤ degree)
    hX hm hbSmall hzeta halpha hsplit hmUpper
  exact typeI_leading_multiplier_scale_bound hdegree hlambda hlambdaOne hseparation hN
    (zero_le_one.trans hm) hleadingInner hmultiplierInner

end
end GelfondSarnak.Transfer
