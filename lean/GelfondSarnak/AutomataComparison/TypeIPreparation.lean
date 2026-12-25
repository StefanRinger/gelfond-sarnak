import GelfondSarnak.AutomataComparison.ComparisonExpansion
import GelfondSarnak.AutomataComparison.PolynomialFloors
import GelfondSarnak.AutomataComparison.PolynomialTemplates
import GelfondSarnak.Geometry.PrimeProportions
import GelfondSarnak.Parameters.ActualGridBands
import GelfondSarnak.Parameters.PowerBudgets
import GelfondSarnak.Transfer.OuterParameterChoice
import GelfondSarnak.Transfer.OriginalPairData
import GelfondSarnak.Transfer.PolynomialGridFamily
import GelfondSarnak.Transfer.PolynomialIntervalClosure
import GelfondSarnak.Transfer.PolynomialArithmeticIntervals
import GelfondSarnak.Transfer.PolynomialGlobalScale
import GelfondSarnak.Transfer.PolynomialLocalLengths
import GelfondSarnak.Transfer.PolynomialPairData
import GelfondSarnak.Transfer.PolynomialPairWeights
import GelfondSarnak.Transfer.PolynomialStageDefs
import GelfondSarnak.Transfer.PolynomialStageTruncation
import GelfondSarnak.Transfer.PolynomialRows.SelectedTranslation
import GelfondSarnak.Transfer.PolynomialRows.Slopes.Coefficients
import GelfondSarnak.Transfer.PolynomialRows.TypeIConnection.LocalHypotheses

/-!
# Type-I `WindowTranslation` preparation for polynomial automatic comparison

Given a fixed polynomial setup (`PolynomialTemplateSetup`) and uniform
automatic substitution constructors (`exists_polynomialComparison_uniform_substitutions`),
this module constructs the Type-I branch of `Targets.WindowPreparation`:
for every sufficiently large `X`, every bounded-degree twist, every dyadic
summation interval, and every Type-I divisor `m ≤ (X ^ b) ^ 2`, one
row-selection witness supplies simultaneous `WindowConfiguration`,
`WindowSubstitution`, and `WindowTranslation.translation_error` across all `s` positions
in `Fintype.card (Fin s) = s` pieces. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace GelfondSarnak.AutomataComparison

noncomputable section
open Classical
open scoped BigOperators
open Polynomial Parameters Targets Filter Transfer PolynomialRows TestGeometry Local

/-- Transport a verified `WindowConfiguration` along template equality. -/
def transportWindowConfiguration {q : ℕ} {input : AdmissibleInput}
    {positions : Finset ℕ} {twistDegree : ℕ}
    {template₁ template₂ : WindowTemplate q input positions twistDegree}
    (h : template₁ = template₂)
    {X scalePower : ℝ} {groups first second : ℕ} {twist : ℝ[X]}
    (configuration : WindowConfiguration template₁ X scalePower groups first second twist) :
    WindowConfiguration template₂ X scalePower groups first second twist := by
  subst h
  exact configuration

/-- Transport a verified `WindowSubstitution` along template equality. -/
def transportWindowSubstitution {q : ℕ} {input : AdmissibleInput}
    {positions : Finset ℕ} {twistDegree familyCount : ℕ}
    {template₁ template₂ : WindowTemplate q input positions twistDegree}
    (h : template₁ = template₂)
    {X scalePower : ℝ} {groups first second : ℕ} {twist : ℝ[X]}
    {configuration : WindowConfiguration template₁ X scalePower groups first second twist}
    {family : WindowCellFamily familyCount}
    {termCap : ℕ} {coefficientBound zeta retainedConstant : ℝ}
    (substitution : WindowSubstitution configuration family termCap
      coefficientBound zeta retainedConstant) :
    WindowSubstitution (transportWindowConfiguration h configuration) family
      termCap coefficientBound zeta retainedConstant := by
  subst h
  exact substitution

/-- Paper: window:substitution. Transporting a `WindowSubstitution` along
template equality preserves `windowSubstitutionMean` literally. -/
theorem windowSubstitutionMean_transport {q : ℕ} {input : AdmissibleInput}
    {positions : Finset ℕ} {twistDegree familyCount : ℕ}
    {template₁ template₂ : WindowTemplate q input positions twistDegree}
    (h : template₁ = template₂)
    {X scalePower : ℝ} {groups first second : ℕ} {twist : ℝ[X]}
    {configuration : WindowConfiguration template₁ X scalePower groups first second twist}
    {family : WindowCellFamily familyCount}
    {termCap : ℕ} {coefficientBound zeta retainedConstant : ℝ}
    (substitution : WindowSubstitution configuration family termCap
      coefficientBound zeta retainedConstant) :
    windowSubstitutionMean (transportWindowSubstitution h substitution) =
      windowSubstitutionMean substitution := by
  subst h
  rfl

private theorem typeI_windowSubstitutionMean_eq
    {q : ℕ} {hq : 2 ≤ q}
    {P : ℝ[X]} {hP : 2 ≤ P.natDegree} {hlead : 0 < P.leadingCoeff}
    {s : ℕ} {hs : 1 ≤ s} {position : Fin s → ℕ} {hinj : Function.Injective position}
    {twistDegree : ℕ} {htwist : 1 ≤ twistDegree}
    (setup : PolynomialTemplateSetup q hq P hP hlead s hs position hinj twistDegree htwist)
    {S : Fin s → Type*} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
    {M : ∀ j, Automata.Automaton q (S j)} (frames : ∀ j, Automata.ResetFrame (M j))
    (output : ∀ j, S j → ℂ)
    (sel : Fin s)
    {X scalePower : ℝ} {m : ℕ} {twist : ℝ[X]}
    (cfg : WindowConfiguration (setup.templateI sel) X scalePower 1 m m twist)
    {termCap baseTermCap : ℕ} {coeffBound retPow retConst baseConst baseRetPow : ℝ}
    (subBase : WindowSubstitution cfg (Automata.comparisonCellFamily frames hq)
      baseTermCap baseConst baseRetPow baseConst)
    (sub : WindowSubstitution cfg (Automata.comparisonCellFamily frames hq)
      termCap coeffBound retPow retConst)
    (hsubEq : subBase.translated = fun index x t =>
      Automata.automaticLocalProduct frames hq
        (uniformOutputMap output) (uniformOutputTest output)
        (fun label => label.2.2) (fun label => comparisonRowKindAt sel label.2.2)
        (fun _ => 0) (cfg.data.datum index) x.val t.val)
    (htransPt : ∀ i x t, sub.translated i x t = subBase.translated i x t)
    (hfloorCfg : Automata.originalAutomaticFloorBounds cfg)
    (machineEquiv : LocalLabel (setup.templateI sel).shape ≃ Fin s)
    (hmach : ∀ label, machineEquiv label = label.2.2)
    (hpos : ∀ label, (setup.templateI sel).position label.2.1 label.2.2 = position (machineEquiv label))
    {L U Xlen Tlen cutoff denom D : ℕ} {A : ℤ} {Y : ℝ} {bad : Finset ℕ}
    {weight : ℤ → Fin U → ℝ}
    (hcount : cfg.count = Fintype.card (Fin L × Fin U))
    (hXeq : localOuterLength cfg.scale = Xlen)
    (hTeq : localInnerLength (setup.templateI sel).fixed
      (localEpsilon (setup.templateI sel).fixed) cfg.scale = Tlen)
    (hmass : ∀ i : Fin cfg.count,
      (cfg.data.mass i : ℂ) =
        (originalIntervalMass Y bad (originalPairEnumeration L U (Fin.cast hcount i)).1 *
          weight (A + ((originalPairEnumeration L U (Fin.cast hcount i)).1.val : ℤ))
            (originalPairEnumeration L U (Fin.cast hcount i)).2 / U : ℂ))
    (hpoint : ∀ (i : Fin cfg.count) (x : Fin (localOuterLength cfg.scale))
        (t : Fin (localInnerLength (setup.templateI sel).fixed
          (localEpsilon (setup.templateI sel).fixed) cfg.scale)),
      cfg.center i + (x.val : ℤ) + ((cfg.data.datum i).step : ℤ) * (t.val : ℤ) =
        A + ((originalPairEnumeration L U (Fin.cast hcount i)).1.val : ℤ) +
          originalPolynomialShift cutoff denom D
            ((originalPairEnumeration L U (Fin.cast hcount i)).2, (Fin.cast hXeq x, Fin.cast hTeq t))) :
    windowSubstitutionMean sub =
      ∑ i : Fin (Fintype.card (Fin L × Fin U)),
        (originalIntervalMass Y bad (originalPairEnumeration L U i).1 *
          weight (A + ((originalPairEnumeration L U i).1.val : ℤ))
            (originalPairEnumeration L U i).2 / U : ℂ) *
        ((∑ x : Fin Xlen, ∑ t : Fin Tlen,
          typeIComparisonPiece frames hq (.polynomial P hP hlead) position output sel m twist
            (A + ((originalPairEnumeration L U i).1.val : ℤ) +
              originalPolynomialShift cutoff denom D
                ((originalPairEnumeration L U i).2, (x, t)))) /
          ((Xlen : ℂ) * (Tlen : ℂ))) := by
  unfold windowSubstitutionMean
  have h1 :
      (∑ i : Fin cfg.count, (cfg.data.mass i : ℂ) *
        ((∑ x : Fin (localOuterLength cfg.scale),
          ∑ t : Fin (localInnerLength (setup.templateI sel).fixed
              (localEpsilon (setup.templateI sel).fixed) cfg.scale),
            sub.translated i x t) /
          ((localOuterLength cfg.scale : ℂ) *
            (localInnerLength (setup.templateI sel).fixed
              (localEpsilon (setup.templateI sel).fixed) cfg.scale : ℂ)))) =
      ∑ i : Fin cfg.count,
        (originalIntervalMass Y bad (originalPairEnumeration L U (Fin.cast hcount i)).1 *
          weight (A + ((originalPairEnumeration L U (Fin.cast hcount i)).1.val : ℤ))
            (originalPairEnumeration L U (Fin.cast hcount i)).2 / U : ℂ) *
        ((∑ x : Fin Xlen, ∑ t : Fin Tlen,
          typeIComparisonPiece frames hq (.polynomial P hP hlead) position output sel m twist
            (A + ((originalPairEnumeration L U (Fin.cast hcount i)).1.val : ℤ) +
              originalPolynomialShift cutoff denom D
                ((originalPairEnumeration L U (Fin.cast hcount i)).2, (x, t)))) /
          ((Xlen : ℂ) * (Tlen : ℂ))) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hmass i]
    congr 1
    have hnum :
        (∑ x : Fin (localOuterLength cfg.scale),
          ∑ t : Fin (localInnerLength (setup.templateI sel).fixed
              (localEpsilon (setup.templateI sel).fixed) cfg.scale),
            sub.translated i x t) =
        ∑ x : Fin Xlen, ∑ t : Fin Tlen,
          typeIComparisonPiece frames hq (.polynomial P hP hlead) position output sel m twist
            (A + ((originalPairEnumeration L U (Fin.cast hcount i)).1.val : ℤ) +
              originalPolynomialShift cutoff denom D
                ((originalPairEnumeration L U (Fin.cast hcount i)).2, (x, t))) := by
      have hterm : ∀ (x : Fin (localOuterLength cfg.scale))
          (t : Fin (localInnerLength (setup.templateI sel).fixed
            (localEpsilon (setup.templateI sel).fixed) cfg.scale)),
          sub.translated i x t =
            typeIComparisonPiece frames hq (.polynomial P hP hlead) position output sel m twist
              (A + ((originalPairEnumeration L U (Fin.cast hcount i)).1.val : ℤ) +
                originalPolynomialShift cutoff denom D
                  ((originalPairEnumeration L U (Fin.cast hcount i)).2, (Fin.cast hXeq x, Fin.cast hTeq t))) := by
        intro x t
        have hprod := typeIComparisonPiece_eq_automaticLocalProduct frames hq P hP hlead position output
          (setup.templateI sel) cfg machineEquiv hpos sel i x t
          (fun label => (hfloorCfg i x t label).1)
        simp_rw [hmach] at hprod
        rw [htransPt i x t, congrFun (congrFun (congrFun hsubEq i) x) t, ← hprod, hpoint i x t]
      simp_rw [hterm]
      rw [Fintype.sum_equiv (Fin.castOrderIso hXeq).toEquiv _
        (fun x : Fin Xlen => ∑ t : Fin Tlen,
          typeIComparisonPiece frames hq (.polynomial P hP hlead) position output sel m twist
            (A + ((originalPairEnumeration L U (Fin.cast hcount i)).1.val : ℤ) +
              originalPolynomialShift cutoff denom D
                ((originalPairEnumeration L U (Fin.cast hcount i)).2, (x, t))))]
      intro x
      exact Fintype.sum_equiv (Fin.castOrderIso hTeq).toEquiv _ _ (fun _ => rfl)
    rw [hnum, hXeq, hTeq]
  rw [h1]
  exact Fintype.sum_equiv (Fin.castOrderIso hcount).toEquiv _ _ (fun _ => rfl)

/-- Paper: b:aut-comparison, b:sp-I, b:sp-trans, window:substitution.
Constructs the eventual Type-I `WindowTranslation` across all `s` telescoping
pieces from a `PolynomialTemplateSetup` and uniform substitution parameters. -/
theorem eventually_polynomialComparison_typeI_translation
    {q : ℕ} {hq : 2 ≤ q}
    {P : ℝ[X]} {hP : 2 ≤ P.natDegree} {hlead : 0 < P.leadingCoeff}
    {s : ℕ} {hs : 1 ≤ s} {position : Fin s → ℕ} {hinj : Function.Injective position}
    {twistDegree : ℕ} {htwistDeg : 1 ≤ twistDegree}
    (setup : PolynomialTemplateSetup q hq P hP hlead s hs position hinj twistDegree htwistDeg)
    {S : Fin s → Type*} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
    {M : ∀ j, Automata.Automaton q (S j)} (frames : ∀ j, Automata.ResetFrame (M j))
    (output : ∀ j, S j → ℂ)
    (houtput : ∀ j state, ‖output j state‖ ≤ 1)
    {baseParams : WindowTransferParameters} {localThreshold : ℝ} (hlocalThresh : 2 ≤ localThreshold)
    (hsubI : ∀ (sel : Fin s) (N : ℝ), localThreshold ≤ N →
      ∀ (X scalePower : ℝ) (first second : ℕ) (twist : ℝ[X])
        (configuration : WindowConfiguration (setup.templateI sel) X scalePower 1 first second twist),
        configuration.scale = N → Automata.originalAutomaticFloorBounds configuration →
        ∃ sub : WindowSubstitution configuration (Automata.comparisonCellFamily frames hq)
            baseParams.termCap baseParams.constant baseParams.retainedPower baseParams.constant,
          sub.translated = fun index x t =>
            Automata.automaticLocalProduct frames hq
              (uniformOutputMap output) (uniformOutputTest output)
              (fun label => label.2.2)
              (fun label => comparisonRowKindAt sel label.2.2)
              (fun _ => 0)
              (configuration.data.datum index) x.val t.val)
    (params : WindowTransferParameters)
    (hcutoffEq : params.cutoffPower = setup.cutoffPower)
    (hscaleEq : params.scalePower = setup.scalePower)
    (herrorLe : params.errorPower ≤ setup.scalePower)
    (hretEq : params.retainedPower = baseParams.retainedPower)
    (htermEq : params.termCap = baseParams.termCap)
    (hbaseConst : baseParams.constant ≤ params.constant)
    (hsumConst : (s : ℝ) * ((3 : ℝ) ^ setup.budgetI + 1) ≤ params.constant)
    (hcap : s ≤ params.configurationCap) :
    ∀ᶠ X : ℝ in atTop, ∀ (twist : ℝ[X]), twist.natDegree ≤ twistDegree →
      ∀ (interval : Arithmetic.SummationInterval X) (m : ℕ), 1 ≤ m →
        (m : ℝ) ≤ (X ^ params.cutoffPower) ^ (2 : ℕ) →
        Nonempty (WindowTranslation setup.templates (Automata.comparisonCellFamily frames hq)
          params X 1 m m twist
          (((m : ℂ) / X) * Arithmetic.typeISum
            (windowTwistedSequence X (fun _ n =>
              Automata.automaticComparisonSequence frames hq (.polynomial P hP hlead) position output n) twist)
            interval m)) := by
  let data := comparisonGlobalData q hq s hs twistDegree htwistDeg
  let shape := comparisonShapeI q hq P hP s hs twistDegree htwistDeg
  let Stage := PolynomialTransferStage shape setup.cutoffI
  let zeta : Stage → ℝ :=
    polynomialTransferStageZeta shape setup.cutoffI setup.budgetI setup.terminalI
  let lambda := primeProportion q setup.prime
  let separation := baseSeparation (fun _ : Fin 1 => q) 0
  let alpha := testAlpha P.natDegree lambda
  let omega := testOmega P.natDegree lambda separation
  have hdeg1 : 1 ≤ P.natDegree := by omega
  have hr : 2 ≤ setup.cutoffI := hP.trans setup.cutoffI_ge
  have hr1 : 1 ≤ setup.cutoffI := hdeg1.trans setup.cutoffI_ge
  have hlambda : 0 < lambda := primeProportion_pos hq setup.prime_prime setup.prime_dvd
  have hlambdaOne : lambda ≤ 1 := (primeProportion_bounds hq setup.prime).2
  have hseparation : 0 < separation := baseSeparation_pos (fun _ : Fin 1 => q) (fun _ => hq) 0
    (fun a ha => False.elim (ha (Subsingleton.elim a 0)))
  have halpha : 0 < alpha := (testAlpha_bounds hP hlambda hlambdaOne).1
  have homega : 0 < omega := (testOmega_bounds hP hlambda hlambdaOne hseparation).1
  have htau (stage : Stage) : 0 < rowTau setup.cutoffI stage.val := rowTau_pos hr1 stage.val
  have htauSmall (stage : Stage) : 3 * rowTau setup.cutoffI stage.val < 1 :=
    rowTau_three_mul_lt_one hr1 stage.val
  have hzeta (stage : Stage) : 0 < zeta stage :=
    rowZeta_pos hr1 setup.budgetI
      (Fintype.card (OriginalLabel (LocalLabel shape) (Fin shape.groups) setup.cutoffI))
      setup.terminalI_pos stage.val
  have hsmall (stage : Stage) : zeta stage ≤
      rowTau setup.cutoffI stage.val / (1000 * setup.budgetI * weightF setup.cutoffI setup.budgetI) :=
    rowZeta_weight_margin hr1 setup.budgetI_ge setup.terminalI_pos setup.terminalI_bound
      (by have := stage.isLt; omega)
  have hlocalAll (sel : Fin s) (stage : Stage) := by
    let fixed := setup.fixedI sel
    let facts := setup.factsI sel
    have hmassBound : 2 ≤ fixed.massBound := le_of_eq facts.massBound_eq.symm
    have hheight := facts.heightScale_typeI (by rfl)
    have homegaFixed : rowOmega setup.cutoffI ≤ testOmega P.natDegree
        (primeProportion (data.bases.base fixed.reference.2.1) setup.prime)
        (baseSeparation data.bases.base fixed.reference.2.1) := by
      have hbaseRef : data.bases.base fixed.reference.2.1 = q := rfl
      have hsepConst (x : Fin data.bases.count) : baseSeparation data.bases.base x = 1 := by
        unfold baseSeparation
        have : Nonempty (Fin data.bases.count) := ⟨x⟩
        apply Eq.trans (congrArg iInf (funext fun i => ?_))
          (ciInf_const (a := (1 : ℝ)) (ι := Fin data.bases.count))
        split_ifs with h
        · rfl
        · exact False.elim (h (Fin.ext (by
            have hi := i.isLt
            have hx := x.isLt
            change i.val < 1 at hi
            change x.val < 1 at hx
            omega)))
      have hsep0 : baseSeparation (fun _ : Fin 1 => q) 0 = 1 := by
        unfold baseSeparation
        apply Eq.trans (congrArg iInf (funext fun i => ?_))
          (ciInf_const (a := (1 : ℝ)) (ι := Fin 1))
        split_ifs with h
        · rfl
        · exact False.elim (h (Fin.ext (by omega)))
      have hsepRef : baseSeparation data.bases.base fixed.reference.2.1 =
          baseSeparation (fun _ : Fin 1 => q) 0 :=
        (hsepConst fixed.reference.2.1).trans hsep0.symm
      rw [hbaseRef, hsepRef]
      exact setup.rowOmegaI_le
    exact eventually_typeI_original_local_hypotheses_uniform_of_scale_bound
      data P.natDegree setup.cutoffI setup.budgetI hdeg1 hP setup.cutoffI_ge setup.budgetI_ge
      setup.orderSumI_le hlead fixed facts.retained_eq hmassBound facts.testPower_le_thousandth
      facts.badBound_covers facts.independent_reference setup.prime_prime facts.prime_dvd_reference
      facts.epsilon_le_thousandth facts.epsilon_le_row_fourth facts.epsilon_le_omega_fourth
      facts.testPower_le_nu hheight homegaFixed setup.constantI_le (htau stage) (hzeta stage)
      (hsmall stage)
  have hfloorAll (sel : Fin s) (stage : Stage) := by
    let fixed := setup.fixedI sel
    let facts := setup.factsI sel
    have hkappa : 0 ≤ 2 / setup.cutoffPower :=
      div_nonneg (by norm_num) setup.cutoffPower_pos.le
    have hmargin : (2 / setup.cutoffPower) * (shape.degree : ℝ) <
        zeta stage * fixed.windowLength := by
      have hlt : (2 / setup.cutoffPower) * (shape.degree : ℝ) <
          polynomialStageTruncationExponent P.natDegree 0 (2 / setup.cutoffPower) := by
        dsimp only [shape, comparisonShapeI, globalLocalShape, polynomialStageTruncationExponent]
        linarith
      exact hlt.trans (setup.windowI_margin sel stage)
    exact eventually_polynomialLocalDatum_floor_bounds_cutoff
      fixed hP facts.testPower_le_thousandth setup.cutoffI setup.budgetI setup.cutoffI_ge
      setup.budgetI_ge P rfl hlead (2 / setup.cutoffPower) hkappa (htau stage)
      (htauSmall stage) (hzeta stage) (hsmall stage) hmargin
  have hgridsAll (sel : Fin s) := by
    let fixed := setup.fixedI sel
    let facts := setup.factsI sel
    exact eventually_nonempty_polynomialGridFamily
      (fun _ : Stage => fixed) (fun _ => setup.prime) (fun _ => (1 / 10 : ℝ)) zeta
      (fun _ => hP) (fun _ => facts.independent_reference) (fun _ => setup.prime_prime)
      (fun _ => facts.prime_dvd_reference) (fun _ => facts.epsilon_le_thousandth)
      (fun _ => facts.epsilon_le_omega_fourth) (fun _ => le_rfl)
      (fun _ => (by norm_num : (1 / 10 : ℝ) ≤ 1).trans (degreeConstant_ge_one hP))
      (fun _ => facts.heightScale_typeI (by rfl)) hzeta
  have hUAll (stage : Stage) := eventually_floor_rpow_bounds (show 0 < 2 * rowTau setup.cutoffI stage.val by
    exact mul_pos (by norm_num) (htau stage))
  have hLenAll (sel : Fin s) (stage : Stage) :=
    (tendsto_rpow_atTop (hzeta stage)).eventually
      (eventually_polynomial_local_lengths (setup.fixedI sel) hP (setup.factsI sel).testPower_le_thousandth)
  have hRadixAll (sel : Fin s) (stage : Stage) :=
    (tendsto_rpow_atTop (hzeta stage)).eventually (eventual_local_radix_bounds (setup.fixedI sel))
  have hOuterAll (stage : Stage) :=
    (tendsto_rpow_atTop (hzeta stage)).eventually (eventually_floor_rpow_bounds (by norm_num : (0 : ℝ) < 2))
  have hThreshAll (stage : Stage) :=
    (tendsto_rpow_atTop (hzeta stage)).eventually (eventually_ge_atTop localThreshold)
  have hselectionAll := eventually_original_selection_with_translation
    (Position := LocalLabel shape) (Group := Fin 1)
    setup.cutoffI setup.budgetI hr setup.budgetI_ge setup.orderSumI_le
    setup.terminalI_pos setup.terminalI_bound
  have hY_all :=
    (eventually_ge_atTop (1 : ℝ)).and
      ((eventually_all.mpr (fun sel => eventually_all.mpr (hlocalAll sel))).and
        ((eventually_all.mpr (fun sel => eventually_all.mpr (hfloorAll sel))).and
          ((eventually_all.mpr hgridsAll).and
            ((eventually_all.mpr hUAll).and
              ((eventually_all.mpr (fun sel => eventually_all.mpr (hLenAll sel))).and
                ((eventually_all.mpr (fun sel => eventually_all.mpr (hRadixAll sel))).and
                  ((eventually_all.mpr hOuterAll).and
                    ((eventually_all.mpr hThreshAll).and hselectionAll))))))))
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp hY_all
  have hposAll : ∀ j : Fin s, ∀ᶠ X : ℝ in atTop, (position j : ℝ) ≤ X ^ setup.commonEpsilon :=
    fun j => (tendsto_rpow_atTop setup.commonEpsilon_pos).eventually
      (eventually_ge_atTop (position j : ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually (eventually_ge_atTop Y₀),
    (tendsto_rpow_atTop setup.commonEpsilon_pos).eventually (eventually_ge_atTop P.leadingCoeff),
    eventually_all.mpr hposAll]
      with X hX hX_Y0 hleadCap hposCap
  have hXpos : 0 < X := zero_lt_one.trans_le hX
  intro twist htwist interval m hm hmUpper
  have hmReal : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmPower : (m : ℝ) ≤ X ^ (2 * setup.cutoffPower) := by
    have hpow : (X ^ params.cutoffPower) ^ (2 : ℕ) = X ^ (2 * setup.cutoffPower) := by
      rw [hcutoffEq, rpow_nat_power hXpos.le]
      congr 1
      push_cast
      ring
    exact hmUpper.trans_eq hpow
  let positions : GlobalPosition data := fun _ j => position j
  have hinjective : ∀ a, Function.Injective (positions a) := fun _ => hinj
  have hbounds := original_typeI_digital_scale_bounds hdeg1 zeta
    (fun _ : Stage => omega) (fun _ : Stage => alpha)
    (coefficientPower := 0) hX setup.cutoffPower_pos setup.cutoffPower_le
    hmReal hmPower hzeta (fun _ => homega) (fun _ => halpha)
    (fun stage => (setup.stageI_bounds stage).2.1)
    setup.commonEpsilon_le_one setup.commonEpsilon_le_half
    (fun stage => (setup.stageI_bounds stage).2.2)
  obtain ⟨hYlower, hYone, hXinner, hmheight, _hstages, _hcoeffInner, hposInner⟩ := hbounds
  let Y : ℝ := X / (m : ℝ)
  have hYpos : 0 < Y := zero_lt_one.trans_le hYone
  have hY_thresh : Y₀ ≤ Y := hX_Y0.trans (typeI_inner_scale_lower hX hmReal setup.cutoffPower_le hmPower)
  obtain ⟨_hY_one, hlocalY, hfloorY, hgridsY, hUY, hLenY, hRadixY, hOuterY, hThreshY, hselectionY⟩ :=
    hY₀ Y hY_thresh
  let inner := typeIProductInterval interval m hm
  let A : ℕ := naturalIntervalStart inner.indices
  let L : ℕ := inner.indices.card
  have hcanonical := typeISum_eq_canonical_Ico
    (windowTwistedSequence X (fun _ n =>
      Automata.automaticComparisonSequence frames hq (.polynomial P hP hlead) position output n) twist)
    interval m hm
  have hintervalY : ∀ n ∈ Finset.Ico A (A + L), Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y :=
    fun n hn => ⟨(hcanonical.2 n hn).1, (hcanonical.2 n hn).2.le⟩
  have hintervalRange : ∀ n ∈ Finset.range L,
      Y ≤ (((A : ℤ) + (n : ℤ) : ℤ) : ℝ) ∧ (((A : ℤ) + (n : ℤ) : ℤ) : ℝ) ≤ 2 * Y := by
    intro n hn
    have hnIco : A + n ∈ Finset.Ico A (A + L) :=
      Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by linarith [Finset.mem_range.mp hn]⟩
    simpa only [Int.cast_add, Int.cast_natCast, Nat.cast_add] using hintervalY (A + n) hnIco
  have hLY1 : (L : ℝ) ≤ Y + 1 := originalInterval_length_le_real_scale hYpos.le hintervalRange
  have hLY : (L : ℝ) ≤ 2 * Y := by linarith
  have hposY (a : Fin data.bases.count) (j : Fin (data.positionCount a)) :
      (positions a j : ℝ) ≤ Y := (hposInner _ (hposCap j)).1
  have hposStage (stage : Stage) (a : Fin data.bases.count) (j : Fin (data.positionCount a)) :
      (positions a j : ℝ) ≤ (Y ^ zeta stage) ^ (omega ^ 4) := (hposInner _ (hposCap j)).2 stage
  have hcombined (stage : Stage) :
      P.coeff P.natDegree * (m : ℝ) ^ P.natDegree ≤
        (Y ^ zeta stage) ^ (alpha / 1000) := by
    rw [Polynomial.coeff_natDegree]
    exact original_typeI_combined_leading_scale_bound hP hlambda hlambdaOne hseparation
      hX setup.cutoffPower_pos setup.cutoffPower_le (hzeta stage) hmReal hmPower
      (setup.stageI_bounds stage).2.1 (setup.stageI_bounds stage).2.2 hleadCap
  let polynomial : LocalLabel shape → ℝ[X] := fun label =>
    scaledInputPolynomial P (m : ℝ) (positions label.2.1 label.2.2 : ℝ)
  let constant : Fin 1 → ℝ := fun _ => P.coeff P.natDegree * (m : ℝ) ^ (P.natDegree - 1)
  have hpolynomial (label : LocalLabel shape) : (polynomial label).natDegree ≤ setup.cutoffI :=
    (scaledInputPolynomial_natDegree P le_rfl _ _).trans setup.cutoffI_ge
  obtain ⟨stageIdx, active, representation, hstageLe, _hcardEq, hcontrol,
    hbad, hgood, _hmeans, htranslation⟩ :=
    hselectionY polynomial constant hpolynomial (originalIntervalCenters (A : ℤ) L)
      (originalIntervalCenters_box hYpos.le hintervalRange)
  have hstageLe' :
      stageIdx ≤ Fintype.card (OriginalLabel (LocalLabel shape) (Fin shape.groups) setup.cutoffI) :=
    hstageLe
  let stage : Stage := ⟨stageIdx, Nat.lt_succ_of_le hstageLe'⟩
  let N : ℝ := Y ^ zeta stage
  have hN : 1 ≤ N := Real.one_le_rpow hYone (hzeta stage).le
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  let tau : ℝ := rowTau setup.cutoffI stageIdx
  have htauPos : 0 < tau := htau stage
  let U : ℕ := ⌊Y ^ (2 * tau)⌋₊
  have hUbounds := hUY stage
  have hUpos : 0 < U := hUbounds.1
  let Xlen : ℕ := localOuterLength N
  let Tlen_fun (sel : Fin s) : ℕ := localInnerLength (setup.fixedI sel) (localEpsilon (setup.fixedI sel)) N
  have hOuterBounds := hOuterY stage
  have hXpos' : 0 < Xlen := by
    simpa only [Xlen, N, localOuterLength, Int.floor_toNat, Real.rpow_two] using hOuterBounds.1
  have hXheight : (Xlen : ℝ) ≤ N ^ 2 := by
    simpa only [Xlen, N, localOuterLength, Int.floor_toNat, Real.rpow_two] using hOuterBounds.2.2
  have : NeZero U := ⟨Nat.ne_of_gt hUpos⟩
  have : NeZero Xlen := ⟨Nat.ne_of_gt hXpos'⟩
  let exceptional := originalBadSet (typeIRows data P.natDegree setup.cutoffI hdeg1 P positions m)
    active (originalIntervalCenters (A : ℤ) L) ⌊N ^ (weightF setup.cutoffI setup.budgetI : ℝ)⌋₊ (Y ^ (-tau))
  let bad := originalBadIndices (A : ℤ) L exceptional
  let center : Fin L → ℤ := fun n => (A : ℤ) + (n.val : ℤ)
  have hcenterBounds (n : Fin L) :
      Y / 2 ≤ (center n : ℝ) ∧ (center n : ℝ) ≤ 3 * Y := by
    have hh := hintervalRange n.val (Finset.mem_range.mpr n.isLt)
    dsimp only [center]
    constructor <;> linarith
  have hcenterExact (n : Fin L) :
      Y ≤ (center n : ℝ) ∧ (center n : ℝ) ≤ 2 * Y :=
    hintervalRange n.val (Finset.mem_range.mpr n.isLt)
  have hcenterPos (n : Fin L) : 0 < center n := by
    have hh := (hcenterExact n).1
    exact_mod_cast (by linarith : (0 : ℝ) < (center n : ℝ))
  have hnonres (n : Fin L) (hn : n.val ∉ bad) :
      RowNonresonance
        (fun a : active => (typeIRows data P.natDegree setup.cutoffI hdeg1 P positions m a.val).eval
          (center n : ℝ)) (N ^ (weightF setup.cutoffI setup.budgetI : ℝ)) (Y ^ (-tau)) := by
    apply hgood (center n) (originalIntervalCenters_mem (A : ℤ) L n)
    intro hmem
    exact hn ((originalBadIndices_mem_iff (A : ℤ) L exceptional n).mpr hmem)
  have hsumOrder : ∑ a : active, originalOrder setup.cutoffI a.val ≤ setup.budgetI := by
    simpa only [constraintLabel_card] using originalConstraintLabel_card_le active setup.orderSumI_le
  let grids := fun sel : Fin s => Classical.choice (hgridsY sel)
  have hleadCoeff : P.leadingCoeff ≤ P.coeff P.natDegree := le_of_eq Polynomial.coeff_natDegree.symm
  have hlocalSel (sel : Fin s) :=
    let witness := grids sel stage
    hlocalY sel stage hYpos P rfl hleadCoeff witness.grid witness.lowerHeight_eq
      witness.retainedHeight_eq witness.commonMultiplier witness.commonMultiplier_pos
      witness.commonModulus_eq witness.inverse_congruence witness.foreign_divisibility
      witness.commonModulus_le positions hinjective (hposStage stage) m hm (hcombined stage)
      twist htwist active representation hcontrol L center bad hLY1
      (fun n hn => hcenterBounds n) hnonres
  have hN_scale : X ^ params.scalePower ≤ N := by
    rw [hscaleEq]
    calc
      X ^ setup.scalePower ≤ X ^ ((setup.cutoffPower / 2) * zeta stage) :=
        Real.rpow_le_rpow_of_exponent_le hX (setup.scalePower_le_I stage)
      _ = (X ^ (setup.cutoffPower / 2)) ^ zeta stage := by
        rw [← Real.rpow_mul hXpos.le]
      _ ≤ Y ^ zeta stage :=
        Real.rpow_le_rpow (Real.rpow_nonneg hXpos.le _)
          (typeI_inner_scale_common_range hX hmReal setup.cutoffPower_le hmPower)
          (hzeta stage).le
  have hN_inv : N ^ (-1 : ℝ) ≤ X ^ (-params.errorPower) := by
    calc
      N ^ (-1 : ℝ) ≤ (X ^ params.scalePower) ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, Real.rpow_neg_one]
        exact inv_anti₀ (Real.rpow_pos_of_pos hXpos _) hN_scale
      _ = X ^ (-params.scalePower) := by
        rw [← Real.rpow_mul hXpos.le]
        ring_nf
      _ ≤ X ^ (-params.errorPower) :=
        Real.rpow_le_rpow_of_exponent_le hX (neg_le_neg (herrorLe.trans_eq hscaleEq.symm))
  -- Per-position configuration, substitution, and translation error bound
  have hpiece (sel : Fin s) :
      ∃ (cfg : WindowConfiguration (setup.templateI sel) X params.scalePower 1 m m twist)
        (sub : WindowSubstitution cfg (Automata.comparisonCellFamily frames hq)
          params.termCap params.constant params.retainedPower params.constant),
        ‖(Y : ℂ)⁻¹ * intervalSum (A : ℤ) L
            (typeIComparisonPiece frames hq (.polynomial P hP hlead) position output sel m twist) -
          windowSubstitutionMean sub‖ ≤
          ((3 : ℝ) ^ setup.budgetI + 1) * N ^ (-1 : ℝ) := by
    let fixed := setup.fixedI sel
    let facts := setup.factsI sel
    let witness := grids sel stage
    let R := polynomialGridReturnModulus fixed setup.prime N
    let D := witness.grid.commonModulus / R
    obtain ⟨hD, hMD, _hweight0, hdata⟩ := hlocalSel sel
    have hDheight : (D : ℝ) ≤ N ^ ((weightC setup.cutoffI : ℝ) + 1) := by
      calc
        _ ≤ (witness.grid.commonModulus : ℝ) := by exact_mod_cast witness.quotient_le_common
        _ ≤ N ^ modulusConstant 1 P.natDegree := witness.commonModulus_le
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN (by linarith [setup.constantI_le])
    have hRheight : (R : ℝ) ≤ N := witness.returnModulus_le.trans (by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hN (by norm_num : (19 / 25 : ℝ) ≤ 1))
    let order : active → ℕ := fun a => originalOrder setup.cutoffI a.val
    let b := constraintDenominator setup.cutoffI representation.denominator
    let coordinates := constraintCoordinates order setup.cutoffI representation.denominator
      D witness.grid.commonModulus representation.denominator_pos hD witness.grid.commonModulus_pos
      (fun a => (originalOrder_bounds hr a.val).2) hMD
    let radius := constraintRadius order setup.cutoffI N
    let value := fun (n : ℤ) (a : active) =>
      (originalRows setup.cutoffI polynomial constant a.val).eval (n : ℝ)
    let weight : ℤ → Fin U → ℝ := fun n u =>
      coordinates.weight radius (value n) (fun _ => 0) ((1 : ℤ) + u.val)
    have hweightAll (n : ℤ) (u : Fin U) : 0 ≤ weight n u :=
      (polynomial_constraintWeight_bounds order setup.cutoffI setup.budgetI
        representation.denominator D witness.grid.commonModulus hr1 setup.budgetI_ge hsumOrder
        representation.denominator_pos hD witness.grid.commonModulus_pos
        (fun a => (originalOrder_bounds hr a.val).2) hMD hN (value n) (fun _ => 0)
        ((1 : ℤ) + u.val)).1
    have hWheight (n : ℤ) (u : Fin U) : weight n u ≤ N ^ (weightG setup.cutoffI setup.budgetI : ℝ) :=
      (polynomial_constraintWeight_bounds order setup.cutoffI setup.budgetI
        representation.denominator D witness.grid.commonModulus hr1 setup.budgetI_ge hsumOrder
        representation.denominator_pos hD witness.grid.commonModulus_pos
        (fun a => (originalOrder_bounds hr a.val).2) hMD hN (value n) (fun _ => 0)
        ((1 : ℤ) + u.val)).2
    let multiplier : Fin shape.groups → ℝ := fun _ => (m : ℝ)
    have hmultiplier : ∀ i, multiplier i ≠ 0 := fun _ => by positivity
    let posFn : LocalLabel shape → ℝ := fun label => (position label.2.2 : ℝ)
    let datum := polynomialPairDatum shape P rfl multiplier hmultiplier posFn
      (U := U) center b D R (Nat.one_le_pow _ _ representation.denominator_pos) hD
      witness.returnModulus_pos twist htwist
    let cfg : WindowConfiguration (setup.templateI sel) X params.scalePower 1 m m twist :=
      { groups_eq := rfl
        scale := N
        scale_ge_two := hlocalThresh.trans (hThreshY stage)
        scale_lower := hN_scale
        grid := witness.grid
        count := Fintype.card (Fin L × Fin U)
        data := originalPairData (originalIntervalMass Y bad)
          (originalIntervalMass_nonneg hYpos.le bad)
          (fun n : Fin L => weight (center n))
          (fun n => hweightAll (center n)) datum
        tests := hdata
        center := fun idx => center (originalPairEnumeration L U idx).1
        center_pos := fun idx => hcenterPos (originalPairEnumeration L U idx).1
        multiplier := fun _ => m
        multiplier_pos := fun _ => hm
        multiplier_eq := fun _ => by simp
        model_eq := fun idx label z => by
          dsimp only [originalPairData, datum, polynomialPairDatum]
          rw [polynomialLocalDatum_eval]
          rfl
        twist_eq := fun idx z => by
          dsimp only [originalPairData, datum, polynomialPairDatum, polynomialLocalDatum]
          exact signedInputTwist_eval shape twist multiplier _ z }
    have hfloorCfg : Automata.originalAutomaticFloorBounds cfg := by
      intro idx x t label
      let nIdx := (originalPairEnumeration L U idx).1
      let uIdx := (originalPairEnumeration L U idx).2
      let uNat := uIdx.val + 1
      have huPos : 1 ≤ uNat := Nat.succ_pos _
      have huLeU : (uNat : ℝ) ≤ (U : ℝ) := by
        exact_mod_cast (show uIdx.val + 1 ≤ U by omega)
      have huBound : (uNat : ℝ) ≤ Y ^ (2 * tau) :=
        huLeU.trans (Nat.floor_le (Real.rpow_nonneg hYpos.le _))
      have hdenom : 1 ≤ representation.denominator := representation.denominator_pos
      have hdenomH : (representation.denominator : ℝ) ≤ N ^ (rowOmega setup.cutoffI ^ 4) :=
        hcontrol.height.1
      have hmultCond : ∀ i : Fin shape.groups, 1 ≤ multiplier i ∧ multiplier i * Y ≤ 2 * X := by
        intro _
        refine ⟨hmReal, ?_⟩
        dsimp only [multiplier, Y]
        rw [mul_div_cancel₀ _ (by positivity : (m : ℝ) ≠ 0)]
        linarith
      have hposCond : ∀ l : LocalLabel shape, 0 ≤ posFn l ∧ posFn l ≤ X := by
        intro l
        refine ⟨Nat.cast_nonneg _, ?_⟩
        exact (hposCap l.2.2).trans (by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX setup.commonEpsilon_le_one)
      have hstepPos : 1 ≤ b * D * uNat :=
        Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow _ _ hdenom) hD) huPos
      exact hfloorY sel stage representation.denominator D uNat (b * D * uNat)
        hdenom hD huPos hdenomH hDheight huBound rfl X (center nIdx) hXinner
        (hcenterExact nIdx).1 (hcenterExact nIdx).2 multiplier hmultiplier posFn hmultCond hposCond
        R hstepPos witness.returnModulus_pos twist htwist x t label
    obtain ⟨subBase, hsubEq⟩ := hsubI sel N (hThreshY stage) X params.scalePower m m twist cfg rfl hfloorCfg
    have hconstBase : 0 ≤ baseParams.constant := (by norm_num : (0 : ℝ) ≤ 1).trans baseParams.constant_ge_one
    let sub : WindowSubstitution cfg (Automata.comparisonCellFamily frames hq)
        params.termCap params.constant params.retainedPower params.constant := by
      have h1 := widenWindowSubstitution subBase (le_of_eq htermEq.symm) hbaseConst
        (le_of_eq hretEq) hbaseConst hconstBase
      exact h1
    have hlenBounds := hLenY sel stage
    have hradBounds := hRadixY sel stage
    have hQpos : 0 < localRadix fixed (localEpsilon fixed) N :=
      (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 4)
        (hradBounds.2 fixed.reference.2.1).2.2).trans_le
          (localBaseRadix_le_selected fixed (localEpsilon fixed) N fixed.reference.2.1)
    have hTpos : 0 < Tlen_fun sel := Nat.pow_pos hQpos
    have : NeZero (Tlen_fun sel) := ⟨Nat.ne_of_gt hTpos⟩
    have hTheight : (Tlen_fun sel : ℝ) ≤ N ^ 2 :=
      hlenBounds.2.trans (by nlinarith : N ≤ N ^ 2)
    have herr := intervalSum_sub_originalPairMean_le fixed setup.cutoffI setup.budgetI hr
      setup.budgetI_ge polynomial constant representation hYpos hN htauPos (hzeta stage)
      D witness.grid.commonModulus R hD witness.grid.commonModulus_pos witness.returnModulus_pos
      hMD witness.commonModulus_factorization hDheight hRheight rfl hXheight hTheight
      (A : ℤ) L hintervalRange hLY exceptional hbad htranslation
      (typeIComparisonPiece frames hq (.polynomial P hP hlead) position output sel m twist)
      (norm_typeIComparisonPiece_le_one frames hq (.polynomial P hP hlead) position output houtput sel m twist)
      weight hweightAll hWheight (fun n u => rfl)
    have hfixedEq : (setup.templateI sel).fixed = fixed := rfl
    have hTlenEq : localInnerLength (setup.templateI sel).fixed
        (localEpsilon (setup.templateI sel).fixed) cfg.scale = Tlen_fun sel := by
      rw [hfixedEq]
    have hmeanEq := typeI_windowSubstitutionMean_eq setup frames output sel cfg
      subBase sub hsubEq (fun _ _ _ => rfl) hfloorCfg
      (comparisonTypeILabelEquiv q hq s hs twistDegree htwistDeg P.natDegree hdeg1)
      (fun _ => Fin.ext rfl) (fun _ => rfl)
      (L := L) (U := U) (Xlen := Xlen) (Tlen := Tlen_fun sel)
      (cutoff := setup.cutoffI) (denom := representation.denominator) (D := D)
      (A := (A : ℤ)) (Y := Y) (bad := bad) (weight := weight)
      rfl rfl hTlenEq
      (fun i => by
        rw [show (Fin.cast rfl i : Fin (Fintype.card (Fin L × Fin U))) = i from Fin.ext rfl]
        dsimp only [cfg, originalPairData, bad, center]
        push_cast
        rfl)
      (fun i x t => by
        rw [show (Fin.cast rfl i : Fin (Fintype.card (Fin L × Fin U))) = i from Fin.ext rfl]
        dsimp only [cfg, originalPairData, datum, polynomialPairDatum, polynomialLocalDatum,
          originalPolynomialShift, b, center]
        simp only [Fin.val_cast]
        push_cast
        ring)
    refine ⟨cfg, sub, ?_⟩
    rw [hmeanEq]
    exact herr
  choose cfgSel subSel herrSel using hpiece
  -- Assemble the `s` transported pieces and sum their error bounds
  let finI : Fin s → Fin (s + s) := PolynomialTemplateSetup.indexI
  refine ⟨{
    pieceCount := s
    pieceCount_le := hcap
    templateIndex := finI
    configuration := fun piece =>
      transportWindowConfiguration (setup.templates_indexI piece).symm (cfgSel piece)
    substitution := fun piece =>
      transportWindowSubstitution (setup.templates_indexI piece).symm (subSel piece)
    translation_error := ?_ }⟩
  have htypeI_sum :
      ((m : ℂ) / X) * Arithmetic.typeISum
        (windowTwistedSequence X (fun _ n =>
          Automata.automaticComparisonSequence frames hq (.polynomial P hP hlead) position output n) twist)
        interval m =
      ∑ piece : Fin s,
        (Y : ℂ)⁻¹ * intervalSum (A : ℤ) L
          (typeIComparisonPiece frames hq (.polynomial P hP hlead) position output piece m twist) := by
    rw [hcanonical.1, ← Finset.mul_sum]
    dsimp only [intervalSum]
    have hpieces :
        (∑ piece : Fin s,
          ∑ k ∈ Finset.range L,
            typeIComparisonPiece frames hq (.polynomial P hP hlead) position output piece m twist
              ((A : ℤ) + (k : ℤ))) =
        ∑ k ∈ Finset.range L,
          windowTwistedSequence X (fun _ n =>
            Automata.automaticComparisonSequence frames hq (.polynomial P hP hlead) position output n)
            twist (m * (A + k)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k hk
      have hkIco : A + k ∈ Finset.Ico A (A + L) :=
        Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by linarith [Finset.mem_range.mp hk]⟩
      have hkBounds := hcanonical.2 (A + k) hkIco
      have hXlo : X ≤ ((m * (A + k) : ℕ) : ℝ) := by
        rw [Nat.cast_mul]
        calc
          X = (m : ℝ) * (X / (m : ℝ)) := (mul_div_cancel₀ X (by positivity)).symm
          _ ≤ (m : ℝ) * ((A + k : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hkBounds.1 (by positivity)
      have hXhi : ((m * (A + k) : ℕ) : ℝ) < 2 * X := by
        rw [Nat.cast_mul]
        calc
          (m : ℝ) * ((A + k : ℕ) : ℝ) < (m : ℝ) * (2 * (X / (m : ℝ))) :=
            mul_lt_mul_of_pos_left hkBounds.2 (by positivity)
          _ = 2 * X := by field_simp [show (m : ℝ) ≠ 0 by positivity]
      have hsumPiece := sum_typeIComparisonPiece_eq frames hq (.polynomial P hP hlead)
        position output X m twist (A + k) hXlo hXhi
      simpa only [Int.cast_natCast, Nat.cast_add] using hsumPiece
    have hico_eq :
        (∑ n ∈ Finset.Ico A (A + L),
          windowTwistedSequence X (fun _ k =>
            Automata.automaticComparisonSequence frames hq (.polynomial P hP hlead) position output k)
            twist (m * n)) =
        ∑ k ∈ Finset.range L,
          windowTwistedSequence X (fun _ n =>
            Automata.automaticComparisonSequence frames hq (.polynomial P hP hlead) position output n)
            twist (m * (A + k)) := by
      rw [show Finset.Ico A (A + L) = Finset.Ico (0 + A) (L + A) by rw [zero_add, Nat.add_comm],
        ← Finset.sum_Ico_add]
      rw [Nat.Ico_zero_eq_range]
    rw [hico_eq, ← hpieces]
    have hscalar : ((m : ℂ) / X) = (Y : ℂ)⁻¹ := by
      dsimp only [Y]
      push_cast
      rw [inv_div]
    rw [hscalar]
  rw [htypeI_sum]
  have hmeanTrans :
      (∑ piece : Fin s,
        windowSubstitutionMean
          (transportWindowSubstitution (setup.templates_indexI piece).symm (subSel piece))) =
      ∑ piece : Fin s, windowSubstitutionMean (subSel piece) := by
    apply Finset.sum_congr rfl
    intro piece _
    exact windowSubstitutionMean_transport (setup.templates_indexI piece).symm (subSel piece)
  rw [hmeanTrans, ← Finset.sum_sub_distrib]
  calc
    ‖∑ piece : Fin s,
        ((Y : ℂ)⁻¹ * intervalSum (A : ℤ) L
            (typeIComparisonPiece frames hq (.polynomial P hP hlead) position output piece m twist) -
          windowSubstitutionMean (subSel piece))‖
        ≤ ∑ piece : Fin s,
            ‖(Y : ℂ)⁻¹ * intervalSum (A : ℤ) L
                (typeIComparisonPiece frames hq (.polynomial P hP hlead) position output piece m twist) -
              windowSubstitutionMean (subSel piece)‖ := norm_sum_le _ _
    _ ≤ ∑ _piece : Fin s, ((3 : ℝ) ^ setup.budgetI + 1) * N ^ (-1 : ℝ) :=
        Finset.sum_le_sum (fun piece _ => herrSel piece)
    _ = ((s : ℝ) * ((3 : ℝ) ^ setup.budgetI + 1)) * N ^ (-1 : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ params.constant * Real.rpow X (-params.errorPower) :=
        mul_le_mul hsumConst hN_inv (Real.rpow_nonneg hNpos.le _)
          ((zero_le_one.trans params.constant_ge_one))

end
end GelfondSarnak.AutomataComparison
