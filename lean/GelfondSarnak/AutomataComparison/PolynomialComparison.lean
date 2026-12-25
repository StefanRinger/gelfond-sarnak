import GelfondSarnak.AutomataComparison.TypeIPreparation
import GelfondSarnak.AutomataComparison.TypeIIPreparation
import GelfondSarnak.Transfer.PolynomialWindowTransfer
import GelfondSarnak.Automata.ProofInputs
import GelfondSarnak.Automata.AutomaticComparisonSequence
import GelfondSarnak.Automata.ComparisonCellFamily

/-!
# Polynomial automatic comparison

Assembles the Type-I and Type-II window translations from `TypeIPreparation` and
`TypeIIPreparation` into an unconditional `Automata.ProofInputs.AutomaticComparisonPreparation`
for every nonlinear real polynomial `P` (`2 ≤ P.natDegree`, `0 < P.leadingCoeff`), every
base `q ≥ 2`, and every finite family of `ResetFrame` automata at injective integer
positions.

Combining this preparation with the polynomial window transfer
`Transfer.polynomial_windowTransfer` yields the polynomial automatic comparison conclusion
for all five weights (`polynomial_automaticComparisonConclusion`). GRH is not used. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace GelfondSarnak.AutomataComparison

noncomputable section
open Classical
open scoped BigOperators
open Polynomial Parameters Targets Filter Transfer

/-- Replaces only the outer threshold of a `WindowTransferParameters` structure while
keeping all exponents, caps, and constants definitionally unchanged. -/
def paramsWithThreshold (p : WindowTransferParameters) (threshold : ℝ)
    (hthresh : 3 ≤ threshold) : WindowTransferParameters where
  cutoffPower := p.cutoffPower
  cutoffPower_pos := p.cutoffPower_pos
  cutoffPower_le := p.cutoffPower_le
  scalePower := p.scalePower
  scalePower_pos := p.scalePower_pos
  errorPower := p.errorPower
  errorPower_pos := p.errorPower_pos
  retainedPower := p.retainedPower
  retainedPower_pos := p.retainedPower_pos
  constant := p.constant
  constant_ge_one := p.constant_ge_one
  configurationCap := p.configurationCap
  termCap := p.termCap
  threshold := threshold
  threshold_ge_three := hthresh

/-- Transports a verified `WindowTranslation` across a change of the outer `threshold`
field in `WindowTransferParameters`. -/
def transportWindowTranslationThreshold
    {q : ℕ} {input : AdmissibleInput}
    {positions : Finset ℕ} {twistDegree familyCount templateCount : ℕ}
    {templates : Fin templateCount → WindowTemplate q input positions twistDegree}
    {family : WindowCellFamily familyCount}
    {p : WindowTransferParameters} (threshold : ℝ) (hthresh : 3 ≤ threshold)
    {X : ℝ} {groups first second : ℕ} {twist : ℝ[X]} {source : ℂ}
    (tr : WindowTranslation templates family p X groups first second twist source) :
    WindowTranslation templates family (paramsWithThreshold p threshold hthresh)
      X groups first second twist source where
  pieceCount := tr.pieceCount
  pieceCount_le := tr.pieceCount_le
  templateIndex := tr.templateIndex
  configuration := tr.configuration
  substitution := tr.substitution
  translation_error := tr.translation_error

/-- Paper: b:aut-comparison, window:substitution. Constructs an explicit
`AutomaticComparisonPreparation` for any nonlinear real polynomial `P`
(`2 ≤ P.natDegree`, `0 < P.leadingCoeff`), base `q ≥ 2`, finite tuple of
`ResetFrame` automata at injective integer shifts `position`, bounded
zero-invariant outputs, and twist degree `1 ≤ twistDegree`. Unconditional; GRH is not used. -/
theorem polynomial_automaticComparisonPreparation
    {q s : ℕ} {S : Fin s → Type*} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
    {M : ∀ j, Automata.Automaton q (S j)} (frames : ∀ j, Automata.ResetFrame (M j))
    (hq : 2 ≤ q) (P : ℝ[X]) (hP : 2 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (position : Fin s → ℕ) (hinj : Function.Injective position)
    (output : ∀ j, S j → ℂ) (houtput : ∀ j state, ‖output j state‖ ≤ 1)
    (hzero : ∀ j state, output j ((M j).step ⟨0, by omega⟩ state) = output j state)
    (twistDegree : ℕ) (htwist : 1 ≤ twistDegree) :
    Automata.ProofInputs.AutomaticComparisonPreparation
      (.polynomial P hP hlead) q (Finset.univ.image position) twistDegree
      (Fintype.card (Automata.ComparisonCellIndex S))
      (Automata.comparisonCellFamily frames hq)
      (Automata.automaticComparisonSequence frames hq (.polynomial P hP hlead) position output) := by
  cases s with
  | zero =>
      exact polynomial_automaticComparisonPreparation_zero frames hq
        (.polynomial P hP hlead) position output twistDegree
  | succ s' =>
      let s : ℕ := s' + 1
      have hs : 1 ≤ s := Nat.succ_pos s'
      obtain ⟨setup⟩ := exists_polynomialTemplateSetup q hq P hP hlead s hs position
        hinj twistDegree htwist
      obtain ⟨baseParams, localThreshold, _hcutoffBase, _hscaleBase, _herrorBase,
        hconstBase, hcapBase, hlocalThresh, hsubI, hsubII⟩ :=
        exists_polynomialComparison_uniform_substitutions setup frames output houtput hzero
      obtain ⟨badErrorPower, badConstant, hbadErrPos, _hbadConstPos, htypeII_all⟩ :=
        exists_polynomialComparison_typeII_translation setup frames output houtput hlocalThresh hsubII
      let rawParams : WindowTransferParameters :=
        { cutoffPower := setup.cutoffPower
          cutoffPower_pos := setup.cutoffPower_pos
          cutoffPower_le := setup.cutoffPower_le
          scalePower := setup.scalePower
          scalePower_pos := setup.scalePower_pos
          errorPower := min setup.scalePower badErrorPower
          errorPower_pos := lt_min setup.scalePower_pos hbadErrPos
          retainedPower := baseParams.retainedPower
          retainedPower_pos := baseParams.retainedPower_pos
          constant := max baseParams.constant badConstant
          constant_ge_one := baseParams.constant_ge_one.trans (le_max_left _ _)
          configurationCap := baseParams.configurationCap
          termCap := baseParams.termCap
          threshold := 3
          threshold_ge_three := le_rfl }
      have hsNonneg : (0 : ℝ) ≤ (s : ℝ) := by positivity
      have hssNonneg : (0 : ℝ) ≤ (s : ℝ) * (s : ℝ) := by positivity
      have hbudgetI_le : (3 : ℝ) ^ setup.budgetI + 1 ≤
          (3 : ℝ) ^ max setup.budgetI setup.budgetII + 1 := by
        linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3)
          (le_max_left setup.budgetI setup.budgetII)]
      have hbudgetII_le : (3 : ℝ) ^ setup.budgetII + 1 ≤
          (3 : ℝ) ^ max setup.budgetI setup.budgetII + 1 := by
        linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3)
          (le_max_right setup.budgetI setup.budgetII)]
      have hconstRaw :
          ((s : ℝ) * (s : ℝ) + (s : ℝ)) * ((3 : ℝ) ^ max setup.budgetI setup.budgetII + 1) ≤
            rawParams.constant :=
        hconstBase.trans (le_max_left _ _)
      have hsumConstI : (s : ℝ) * ((3 : ℝ) ^ setup.budgetI + 1) ≤ rawParams.constant := by
        have h1 : (s : ℝ) * ((3 : ℝ) ^ setup.budgetI + 1) ≤
            ((s : ℝ) * (s : ℝ) + (s : ℝ)) * ((3 : ℝ) ^ max setup.budgetI setup.budgetII + 1) :=
          mul_le_mul (le_add_of_nonneg_left hssNonneg) hbudgetI_le (by positivity)
            (add_nonneg hssNonneg hsNonneg)
        exact h1.trans hconstRaw
      have hsumConstII :
          (s : ℝ) * (s : ℝ) * ((3 : ℝ) ^ setup.budgetII + 1) ≤ rawParams.constant := by
        have h1 : (s : ℝ) * (s : ℝ) * ((3 : ℝ) ^ setup.budgetII + 1) ≤
            ((s : ℝ) * (s : ℝ) + (s : ℝ)) * ((3 : ℝ) ^ max setup.budgetI setup.budgetII + 1) :=
          mul_le_mul (le_add_of_nonneg_right hsNonneg) hbudgetII_le (by positivity)
            (add_nonneg hssNonneg hsNonneg)
        exact h1.trans hconstRaw
      have hcapI : s ≤ rawParams.configurationCap := by
        change s ≤ baseParams.configurationCap
        omega
      have hcapII : s * s ≤ rawParams.configurationCap := by
        change s * s ≤ baseParams.configurationCap
        omega
      have hevI := eventually_polynomialComparison_typeI_translation setup frames output houtput
        hlocalThresh hsubI rawParams rfl rfl (min_le_left _ _) rfl rfl
        (le_max_left _ _) hsumConstI hcapI
      have hevII := htypeII_all rawParams rfl rfl (min_le_left _ _) (min_le_right _ _)
        rfl rfl (le_max_left _ _) (le_max_right _ _) hsumConstII hcapII
      obtain ⟨X₀I, hX₀I⟩ := eventually_atTop.mp hevI
      obtain ⟨X₀II, hX₀II⟩ := eventually_atTop.mp hevII
      let threshold : ℝ := max 3 (max X₀I X₀II)
      have hthresh3 : 3 ≤ threshold := le_max_left _ _
      let finalParams : WindowTransferParameters :=
        paramsWithThreshold rawParams threshold hthresh3
      refine ⟨s + s, setup.templates, finalParams, ?_, ?_⟩
      · intro X hX twist htwistDeg interval multiplier hm1 hmUp
        have hXI : X₀I ≤ X := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hX
        obtain ⟨tr⟩ := hX₀I X hXI twist htwistDeg interval multiplier hm1 hmUp
        exact ⟨transportWindowTranslationThreshold threshold hthresh3 tr⟩
      · intro X hX interval M Y hM1 hY1 hMlow hYlow hMYlow hMYhigh
        have hXII : X₀II ≤ X := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hX
        obtain ⟨bad, hbadSub, hbadCard, hgood⟩ :=
          hX₀II X hXII interval M Y hM1 hY1 hMlow hYlow hMYlow hMYhigh
        refine ⟨bad, hbadSub, hbadCard, ?_⟩
        intro twist htwistDeg first hfirst second hsecond hnot
        obtain ⟨tr⟩ := hgood twist htwistDeg first hfirst second hsecond hnot
        exact ⟨transportWindowTranslationThreshold threshold hthresh3 tr⟩

/-- Paper: b:aut-comparison, b:thm-window-transfer. Unconditional full five-weight automatic
comparison conclusion for any nonlinear real polynomial `P`, base `q ≥ 2`, finite family of
`ResetFrame` automata at injective integer shifts `position`, bounded zero-invariant outputs,
and any twist degree `twistDegree` (including `twistDegree = 0`). GRH is not used. -/
theorem polynomial_automaticComparisonConclusion
    {q s : ℕ} {S : Fin s → Type*} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
    {M : ∀ j, Automata.Automaton q (S j)} (frames : ∀ j, Automata.ResetFrame (M j))
    (hq : 2 ≤ q) (P : ℝ[X]) (hP : 2 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (position : Fin s → ℕ) (hinj : Function.Injective position)
    (output : ∀ j, S j → ℂ) (houtput : ∀ j state, ‖output j state‖ ≤ 1)
    (hzero : ∀ j state, output j ((M j).step ⟨0, by omega⟩ state) = output j state)
    (twistDegree : ℕ) :
    Automata.AutomaticComparisonConclusion
      (Automata.automaticComparisonSequence frames hq (.polynomial P hP hlead) position output)
      twistDegree := by
  let d : ℕ := max twistDegree 1
  have hd : 1 ≤ d := le_max_right _ _
  obtain ⟨templateCount, templates, parameters, hprepared⟩ :=
    polynomial_automaticComparisonPreparation frames hq P hP hlead position hinj
      output houtput hzero d hd
  have htransfer :=
    Transfer.polynomial_windowTransfer (.polynomial P hP hlead) trivial q hq
      (Finset.univ.image position) d hd
      templateCount templates (Fintype.card (Automata.ComparisonCellIndex S))
      (Automata.comparisonCellFamily frames hq)
      (Automata.comparisonCellFamily_bounded frames hq)
      (fun _ n => Automata.automaticComparisonSequence frames hq (.polynomial P hP hlead)
        position output n)
      (fun _ n _ _ => Automata.norm_automaticComparisonSequence_le_one frames hq
        (.polynomial P hP hlead) position output houtput n)
      parameters hprepared
  have hconc : Automata.AutomaticComparisonConclusion
      (Automata.automaticComparisonSequence frames hq (.polynomial P hP hlead) position output) d :=
    Automata.automaticComparisonConclusion_of_windowGlobalConclusion _ d htransfer.2
  obtain ⟨saving, constant, threshold, hsaving, hconstant, hthreshold, hbound⟩ := hconc
  exact ⟨saving, constant, threshold, hsaving, hconstant, hthreshold, fun N hN twist htwist =>
    hbound N hN twist (htwist.trans (le_max_left _ _))⟩

end
end GelfondSarnak.AutomataComparison
