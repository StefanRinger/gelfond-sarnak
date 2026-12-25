import GelfondSarnak.AutomataComparison.PowerTypeIPreparation
import GelfondSarnak.AutomataComparison.PowerTypeIIPreparation
import GelfondSarnak.AutomataComparison.PolynomialComparison
import GelfondSarnak.Transfer.AllInputsWindowTransfer
import GelfondSarnak.Automata.ProofInputs
import GelfondSarnak.Automata.AutomaticComparisonSequence
import GelfondSarnak.Automata.ComparisonCellFamily

/-! # Nonintegral-power and all-inputs automatic comparison

Assembles the Type-I and Type-II window translations from
`PowerTypeIPreparation` and `PowerTypeIIPreparation` into an unconditional
`Automata.ProofInputs.AutomaticComparisonPreparation` for every nonintegral
real power input `x ↦ scale * x ^ c` (`0 < scale`, `1 < c`, `c ∉ ℤ`), every
base `q ≥ 2`, and every finite family of `ResetFrame` automata at injective
integer positions.

Combining this preparation with `Transfer.power_windowTransfer` yields the
unconditional full-weight automatic comparison conclusion
`power_automaticComparisonConclusion`. GRH is not used. Combining with
`PolynomialComparison` yields the unified
`allInputs_automaticComparisonPreparation` and
`allInputs_automaticComparisonConclusion` for every `Targets.AdmissibleInput`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace GelfondSarnak.AutomataComparison

noncomputable section
open Classical
open scoped BigOperators
open Polynomial Parameters Targets Filter Transfer

/-- Paper: `b:aut-comparison`, `window:substitution`. Constructs an explicit
`AutomaticComparisonPreparation` for any nonintegral real power input `x ↦ scale * x ^ c`
(`0 < scale`, `1 < c`, `c ∉ ℤ`), base `q ≥ 2`, finite tuple of `ResetFrame` automata at injective
integer shifts `position`, bounded zero-invariant outputs, and twist degree `1 ≤ twistDegree`.
Unconditional; GRH is not used. -/
theorem power_automaticComparisonPreparation
    {q s : ℕ} {S : Fin s → Type*} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
    {M : ∀ j, Automata.Automaton q (S j)} (frames : ∀ j, Automata.ResetFrame (M j))
    (hq : 2 ≤ q) {scale c : ℝ} (hscale : 0 < scale) (hc : 1 < c)
    (hnonint : ∀ z : ℤ, c ≠ (z : ℝ))
    (position : Fin s → ℕ) (hinj : Function.Injective position)
    (output : ∀ j, S j → ℂ) (houtput : ∀ j state, ‖output j state‖ ≤ 1)
    (hzero : ∀ j state, output j ((M j).step ⟨0, by omega⟩ state) = output j state)
    (twistDegree : ℕ) (htwist : 1 ≤ twistDegree) :
    Automata.ProofInputs.AutomaticComparisonPreparation
      (.power scale c hscale hc hnonint) q (Finset.univ.image position) twistDegree
      (Fintype.card (Automata.ComparisonCellIndex S))
      (Automata.comparisonCellFamily frames hq)
      (Automata.automaticComparisonSequence frames hq
        (.power scale c hscale hc hnonint) position output) := by
  cases s with
  | zero =>
      exact polynomial_automaticComparisonPreparation_zero frames hq
        (.power scale c hscale hc hnonint) position output twistDegree
  | succ s' =>
      let s : ℕ := s' + 1
      have hs : 1 ≤ s := Nat.succ_pos s'
      obtain ⟨templatesI, cutoffPower, scaleI, errI, retI, constI, termCapI,
        hcutPos, hcutSmall, hscaleIPos, herrIPos, hretIPos, hconstI1, hEvI⟩ :=
        exists_powerComparison_typeI_preparation hq hs frames hscale hc hnonint
          position hinj output houtput hzero twistDegree htwist
      obtain ⟨templateCountII, templatesII, scaleII, errII, retII, constII, termCapII,
        hscaleIIPos, herrIIPos, hretIIPos, hconstII1, hEvII⟩ :=
        exists_powerComparison_typeII_preparation hq hs frames hscale hc hnonint
          position hinj output houtput hzero twistDegree htwist hcutPos hcutSmall
      let rawParams : WindowTransferParameters :=
        { cutoffPower := cutoffPower
          cutoffPower_pos := hcutPos
          cutoffPower_le := hcutSmall.trans (by norm_num)
          scalePower := min scaleI scaleII
          scalePower_pos := lt_min hscaleIPos hscaleIIPos
          errorPower := min errI errII
          errorPower_pos := lt_min herrIPos herrIIPos
          retainedPower := min retI retII
          retainedPower_pos := lt_min hretIPos hretIIPos
          constant := max constI constII
          constant_ge_one := hconstI1.trans (le_max_left _ _)
          configurationCap := s * s
          termCap := max termCapI termCapII
          threshold := 3
          threshold_ge_three := le_rfl }
      have hsLeSS : s ≤ s * s := Nat.le_mul_self s
      have hevI := hEvI rawParams rfl (min_le_left _ _) (min_le_left _ _) (min_le_left _ _)
        (le_max_left _ _) (le_max_left _ _) hsLeSS
      have hevII := hEvII rawParams rfl (min_le_right _ _) (min_le_right _ _) (min_le_right _ _)
        (le_max_right _ _) (le_max_right _ _) le_rfl
      obtain ⟨X₀I, hX₀I⟩ := eventually_atTop.mp hevI
      obtain ⟨X₀II, hX₀II⟩ := eventually_atTop.mp hevII
      let threshold : ℝ := max 3 (max X₀I X₀II)
      have hthresh3 : 3 ≤ threshold := le_max_left _ _
      let finalParams : WindowTransferParameters :=
        paramsWithThreshold rawParams threshold hthresh3
      let templates : Fin (s + templateCountII) →
          WindowTemplate q (.power scale c hscale hc hnonint)
            (Finset.univ.image position) twistDegree :=
        Fin.append templatesI templatesII
      refine ⟨s + templateCountII, templates, finalParams, ?_, ?_⟩
      · intro X hX twist htwistDeg interval multiplier hm1 hmUp
        have hXI : X₀I ≤ X := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hX
        obtain ⟨tr⟩ := hX₀I X hXI twist htwistDeg interval multiplier hm1 hmUp
        have tr' : WindowTranslation templates (Automata.comparisonCellFamily frames hq)
            rawParams X 1 multiplier multiplier twist _ :=
          embedWindowTranslation (Fin.castAdd templateCountII)
            (fun i => Fin.append_left templatesI templatesII i) tr
        exact ⟨transportWindowTranslationThreshold threshold hthresh3 tr'⟩
      · intro X hX interval M Y hM1 hY1 hMlow hYlow hMYlow hMYhigh
        have hXII : X₀II ≤ X := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hX
        obtain ⟨bad, hbadSub, hbadCard, hgood⟩ :=
          hX₀II X hXII interval M Y hM1 hY1 hMlow hYlow hMYlow hMYhigh
        refine ⟨bad, hbadSub, hbadCard, ?_⟩
        intro twist htwistDeg first hfirst second hsecond hnot
        obtain ⟨tr⟩ := hgood twist htwistDeg first hfirst second hsecond hnot
        have tr' : WindowTranslation templates (Automata.comparisonCellFamily frames hq)
            rawParams X 2 first second twist _ :=
          embedWindowTranslation (Fin.natAdd s)
            (fun i => Fin.append_right templatesI templatesII i) tr
        exact ⟨transportWindowTranslationThreshold threshold hthresh3 tr'⟩

/-- Paper: `b:aut-comparison`, `b:thm-window-transfer`.
Unconditional full five-weight automatic comparison conclusion for any
nonintegral real power input `x ↦ scale * x ^ c` (`0 < scale`, `1 < c`,
`c ∉ ℤ`), base `q ≥ 2`, finite family of `ResetFrame` automata at injective
integer shifts `position`, bounded zero-invariant outputs, and any twist
degree `twistDegree` (including `twistDegree = 0`). GRH is not used. -/
theorem power_automaticComparisonConclusion
    {q s : ℕ} {S : Fin s → Type*} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
    {M : ∀ j, Automata.Automaton q (S j)} (frames : ∀ j, Automata.ResetFrame (M j))
    (hq : 2 ≤ q) {scale c : ℝ} (hscale : 0 < scale) (hc : 1 < c)
    (hnonint : ∀ z : ℤ, c ≠ (z : ℝ))
    (position : Fin s → ℕ) (hinj : Function.Injective position)
    (output : ∀ j, S j → ℂ) (houtput : ∀ j state, ‖output j state‖ ≤ 1)
    (hzero : ∀ j state, output j ((M j).step ⟨0, by omega⟩ state) = output j state)
    (twistDegree : ℕ) :
    Automata.AutomaticComparisonConclusion
      (Automata.automaticComparisonSequence frames hq
        (.power scale c hscale hc hnonint) position output)
      twistDegree := by
  let d : ℕ := max twistDegree 1
  have hd : 1 ≤ d := le_max_right _ _
  obtain ⟨templateCount, templates, parameters, hprepared⟩ :=
    power_automaticComparisonPreparation frames hq hscale hc hnonint position hinj
      output houtput hzero d hd
  have htransfer :=
    Transfer.power_windowTransfer (.power scale c hscale hc hnonint) trivial q hq
      (Finset.univ.image position) d hd
      templateCount templates (Fintype.card (Automata.ComparisonCellIndex S))
      (Automata.comparisonCellFamily frames hq)
      (Automata.comparisonCellFamily_bounded frames hq)
      (fun _ n => Automata.automaticComparisonSequence frames hq
        (.power scale c hscale hc hnonint) position output n)
      (fun _ n _ _ => Automata.norm_automaticComparisonSequence_le_one frames hq
        (.power scale c hscale hc hnonint) position output houtput n)
      parameters hprepared
  have hconc : Automata.AutomaticComparisonConclusion
      (Automata.automaticComparisonSequence frames hq
        (.power scale c hscale hc hnonint) position output) d :=
    Automata.automaticComparisonConclusion_of_windowGlobalConclusion _ d htransfer.2
  obtain ⟨saving, constant, threshold, hsaving, hconstant, hthreshold, hbound⟩ := hconc
  exact ⟨saving, constant, threshold, hsaving, hconstant, hthreshold, fun N hN twist htwist =>
    hbound N hN twist (htwist.trans (le_max_left _ _))⟩

/-- Paper: `b:aut-comparison`, `window:substitution`. Unified unconditional
`AutomaticComparisonPreparation` for every admissible input (nonlinear real
polynomials and nonintegral real powers). -/
theorem allInputs_automaticComparisonPreparation
    {q s : ℕ} {S : Fin s → Type*} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
    {M : ∀ j, Automata.Automaton q (S j)} (frames : ∀ j, Automata.ResetFrame (M j))
    (hq : 2 ≤ q) (input : AdmissibleInput)
    (position : Fin s → ℕ) (hinj : Function.Injective position)
    (output : ∀ j, S j → ℂ) (houtput : ∀ j state, ‖output j state‖ ≤ 1)
    (hzero : ∀ j state, output j ((M j).step ⟨0, by omega⟩ state) = output j state)
    (twistDegree : ℕ) (htwist : 1 ≤ twistDegree) :
    Automata.ProofInputs.AutomaticComparisonPreparation
      input q (Finset.univ.image position) twistDegree
      (Fintype.card (Automata.ComparisonCellIndex S))
      (Automata.comparisonCellFamily frames hq)
      (Automata.automaticComparisonSequence frames hq input position output) := by
  cases input with
  | polynomial P hP hlead =>
      exact polynomial_automaticComparisonPreparation frames hq P hP hlead
        position hinj output houtput hzero twistDegree htwist
  | power scale c hscale hc hnonint =>
      exact power_automaticComparisonPreparation frames hq hscale hc hnonint
        position hinj output houtput hzero twistDegree htwist

/-- Paper: `b:aut-comparison`, `b:thm-window-transfer`. Unified unconditional full five-weight
automatic comparison conclusion for every admissible input (nonlinear real polynomials and
nonintegral real powers). GRH is not used. -/
theorem allInputs_automaticComparisonConclusion
    {q s : ℕ} {S : Fin s → Type*} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
    {M : ∀ j, Automata.Automaton q (S j)} (frames : ∀ j, Automata.ResetFrame (M j))
    (hq : 2 ≤ q) (input : AdmissibleInput)
    (position : Fin s → ℕ) (hinj : Function.Injective position)
    (output : ∀ j, S j → ℂ) (houtput : ∀ j state, ‖output j state‖ ≤ 1)
    (hzero : ∀ j state, output j ((M j).step ⟨0, by omega⟩ state) = output j state)
    (twistDegree : ℕ) :
    Automata.AutomaticComparisonConclusion
      (Automata.automaticComparisonSequence frames hq input position output)
      twistDegree := by
  cases input with
  | polynomial P hP hlead =>
      exact polynomial_automaticComparisonConclusion frames hq P hP hlead
        position hinj output houtput hzero twistDegree
  | power scale c hscale hc hnonint =>
      exact power_automaticComparisonConclusion frames hq hscale hc hnonint
        position hinj output houtput hzero twistDegree

end
end GelfondSarnak.AutomataComparison
