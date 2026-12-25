import GelfondSarnak.AutomataComparison.ComparisonExpansion
import GelfondSarnak.AutomataComparison.PolynomialFloors
import GelfondSarnak.AutomataComparison.PolynomialTemplates
import GelfondSarnak.AutomataComparison.TypeIPreparation
import GelfondSarnak.Geometry.PrimeProportions
import GelfondSarnak.Parameters.ActualGridBands
import GelfondSarnak.Parameters.PowerBudgets
import GelfondSarnak.Transfer.OriginalPairData
import GelfondSarnak.Transfer.OuterPowerSaving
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
import GelfondSarnak.Transfer.PolynomialRows.Connection.LocalHypotheses
import GelfondSarnak.Transfer.PolynomialRows.Connection.StageUnion
import GelfondSarnak.Transfer.PolynomialRows.Connection.UniformPairCounting
import GelfondSarnak.Transfer.PolynomialRows.Connection.TypeIIAvoidance

/-!
# Type-II `WindowTranslation` preparation for polynomial automatic comparison

Given a fixed polynomial setup (`PolynomialTemplateSetup`) and uniform
automatic substitution constructors (`exists_polynomialComparison_uniform_substitutions`),
this module constructs the Type-II branch of `Targets.WindowPreparation`:
for every sufficiently large `X` and every admissible dyadic box `(M, Y)`,
one union over `s` grids defines an exceptional pair set `bad` before the twist
of bounded power density, and for every surviving pair `(first, second)` and every
bounded-degree twist, one row-selection witness supplies simultaneous
`WindowConfiguration`, `WindowSubstitution`, and `WindowTranslation.translation_error`
across all `s * s` pieces. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace GelfondSarnak.AutomataComparison

noncomputable section
open Classical
open scoped BigOperators
open Polynomial Parameters Targets Filter Transfer PolynomialRows TestGeometry Local

private theorem typeII_windowSubstitutionMean_eq
    {q : ℕ} {hq : 2 ≤ q}
    {P : ℝ[X]} {hP : 2 ≤ P.natDegree} {hlead : 0 < P.leadingCoeff}
    {s : ℕ} {hs : 1 ≤ s} {position : Fin s → ℕ} {hinj : Function.Injective position}
    {twistDegree : ℕ} {htwistDeg : 1 ≤ twistDegree}
    (setup : PolynomialTemplateSetup q hq P hP hlead s hs position hinj twistDegree htwistDeg)
    {S : Fin s → Type*} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
    {M : ∀ j, Automata.Automaton q (S j)} (frames : ∀ j, Automata.ResetFrame (M j))
    (output : ∀ j, S j → ℂ)
    (sel₁ sel₂ : Fin s)
    {X scalePower : ℝ} {first second : ℕ} {twist : ℝ[X]}
    (cfg : WindowConfiguration (setup.templateII sel₂) X scalePower 2 first second twist)
    {termCap baseTermCap : ℕ} {coeffBound retPow retConst baseConst baseRetPow : ℝ}
    (subBase : WindowSubstitution cfg (Automata.comparisonCellFamily frames hq)
      baseTermCap baseConst baseRetPow baseConst)
    (sub : WindowSubstitution cfg (Automata.comparisonCellFamily frames hq)
      termCap coeffBound retPow retConst)
    (hsubEq : subBase.translated = fun index x t =>
      Automata.automaticLocalProduct frames hq
        (uniformOutputMap output) (uniformOutputTest output)
        (fun label => label.2.2)
        (fun label => if label.1.val = 0
          then comparisonRowKindAt sel₁ label.2.2
          else comparisonRowKindAt sel₂ label.2.2)
        (fun label => label.1.val)
        (cfg.data.datum index) x.val t.val)
    (htransPt : ∀ i x t, sub.translated i x t = subBase.translated i x t)
    (hfloorCfg : Automata.originalAutomaticFloorBounds cfg)
    (machineEquiv : LocalLabel (setup.templateII sel₂).shape ≃ Fin 2 × Fin s)
    (hgroup : ∀ label, (machineEquiv label).1.val = label.1.val)
    (hmach : ∀ label, (machineEquiv label).2 = label.2.2)
    (hpos : ∀ label,
      (setup.templateII sel₂).position label.2.1 label.2.2 = position (machineEquiv label).2)
    {L U Xlen Tlen cutoff denom D : ℕ} {A : ℤ} {Y : ℝ} {bad : Finset ℕ}
    {weight : ℤ → Fin U → ℝ}
    (hcount : cfg.count = Fintype.card (Fin L × Fin U))
    (hXeq : localOuterLength cfg.scale = Xlen)
    (hTeq : localInnerLength (setup.templateII sel₂).fixed
      (localEpsilon (setup.templateII sel₂).fixed) cfg.scale = Tlen)
    (hmass : ∀ i : Fin cfg.count,
      (cfg.data.mass i : ℂ) =
        (originalIntervalMass Y bad (originalPairEnumeration L U (Fin.cast hcount i)).1 *
          weight (A + ((originalPairEnumeration L U (Fin.cast hcount i)).1.val : ℤ))
            (originalPairEnumeration L U (Fin.cast hcount i)).2 / U : ℂ))
    (hpoint : ∀ (i : Fin cfg.count) (x : Fin (localOuterLength cfg.scale))
        (t : Fin (localInnerLength (setup.templateII sel₂).fixed
          (localEpsilon (setup.templateII sel₂).fixed) cfg.scale)),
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
          typeIIComparisonPiece frames hq (.polynomial P hP hlead) position output sel₁ sel₂ first second twist
            (A + ((originalPairEnumeration L U i).1.val : ℤ) +
              originalPolynomialShift cutoff denom D
                ((originalPairEnumeration L U i).2, (x, t)))) /
          ((Xlen : ℂ) * (Tlen : ℂ))) := by
  unfold windowSubstitutionMean
  have h1 :
      (∑ i : Fin cfg.count, (cfg.data.mass i : ℂ) *
        ((∑ x : Fin (localOuterLength cfg.scale),
          ∑ t : Fin (localInnerLength (setup.templateII sel₂).fixed
              (localEpsilon (setup.templateII sel₂).fixed) cfg.scale),
            sub.translated i x t) /
          ((localOuterLength cfg.scale : ℂ) *
            (localInnerLength (setup.templateII sel₂).fixed
              (localEpsilon (setup.templateII sel₂).fixed) cfg.scale : ℂ)))) =
      ∑ i : Fin cfg.count,
        (originalIntervalMass Y bad (originalPairEnumeration L U (Fin.cast hcount i)).1 *
          weight (A + ((originalPairEnumeration L U (Fin.cast hcount i)).1.val : ℤ))
            (originalPairEnumeration L U (Fin.cast hcount i)).2 / U : ℂ) *
        ((∑ x : Fin Xlen, ∑ t : Fin Tlen,
          typeIIComparisonPiece frames hq (.polynomial P hP hlead) position output sel₁ sel₂ first second twist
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
          ∑ t : Fin (localInnerLength (setup.templateII sel₂).fixed
              (localEpsilon (setup.templateII sel₂).fixed) cfg.scale),
            sub.translated i x t) =
        ∑ x : Fin Xlen, ∑ t : Fin Tlen,
          typeIIComparisonPiece frames hq (.polynomial P hP hlead) position output sel₁ sel₂ first second twist
            (A + ((originalPairEnumeration L U (Fin.cast hcount i)).1.val : ℤ) +
              originalPolynomialShift cutoff denom D
                ((originalPairEnumeration L U (Fin.cast hcount i)).2, (x, t))) := by
      have hterm : ∀ (x : Fin (localOuterLength cfg.scale))
          (t : Fin (localInnerLength (setup.templateII sel₂).fixed
            (localEpsilon (setup.templateII sel₂).fixed) cfg.scale)),
          sub.translated i x t =
            typeIIComparisonPiece frames hq (.polynomial P hP hlead) position output
              sel₁ sel₂ first second twist
              (A + ((originalPairEnumeration L U (Fin.cast hcount i)).1.val : ℤ) +
                originalPolynomialShift cutoff denom D
                  ((originalPairEnumeration L U (Fin.cast hcount i)).2, (Fin.cast hXeq x, Fin.cast hTeq t))) := by
        intro x t
        have hprod := typeIIComparisonPiece_eq_automaticLocalProduct frames hq P hP hlead position output
          (setup.templateII sel₂) cfg machineEquiv hgroup hpos sel₁ sel₂ i x t
          (fun label => (hfloorCfg i x t label).1)
        simp_rw [hgroup, hmach] at hprod
        rw [htransPt i x t, congrFun (congrFun (congrFun hsubEq i) x) t, ← hprod, hpoint i x t]
      simp_rw [hterm]
      rw [Fintype.sum_equiv (Fin.castOrderIso hXeq).toEquiv _
        (fun x : Fin Xlen => ∑ t : Fin Tlen,
          typeIIComparisonPiece frames hq (.polynomial P hP hlead) position output
            sel₁ sel₂ first second twist
            (A + ((originalPairEnumeration L U (Fin.cast hcount i)).1.val : ℤ) +
              originalPolynomialShift cutoff denom D
                ((originalPairEnumeration L U (Fin.cast hcount i)).2, (x, t))))]
      intro x
      exact Fintype.sum_equiv (Fin.castOrderIso hTeq).toEquiv _ _ (fun _ => rfl)
    rw [hnum, hXeq, hTeq]
  rw [h1]
  exact Fintype.sum_equiv (Fin.castOrderIso hcount).toEquiv _ _ (fun _ => rfl)

/-- Paper: b:aut-comparison, b:sp-II, b:sp-bil, b:sp-trans, window:substitution.
Constructs the eventual Type-II exceptional set and `WindowTranslation` across all
`s * s` pieces from a `PolynomialTemplateSetup` and uniform substitution parameters. -/
theorem exists_polynomialComparison_typeII_translation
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
    (hsubII : ∀ (sel₁ sel₂ : Fin s) (N : ℝ), localThreshold ≤ N →
      ∀ (X scalePower : ℝ) (first second : ℕ) (twist : ℝ[X])
        (configuration : WindowConfiguration (setup.templateII sel₂) X scalePower 2 first second twist),
        configuration.scale = N → Automata.originalAutomaticFloorBounds configuration →
        ∃ sub : WindowSubstitution configuration (Automata.comparisonCellFamily frames hq)
            baseParams.termCap baseParams.constant baseParams.retainedPower baseParams.constant,
          sub.translated = fun index x t =>
            Automata.automaticLocalProduct frames hq
              (uniformOutputMap output) (uniformOutputTest output)
              (fun label => label.2.2)
              (fun label => if label.1.val = 0
                then comparisonRowKindAt sel₁ label.2.2
                else comparisonRowKindAt sel₂ label.2.2)
              (fun label => label.1.val)
              (configuration.data.datum index) x.val t.val) :
    ∃ (badErrorPower badConstant : ℝ),
      0 < badErrorPower ∧ 0 < badConstant ∧
      ∀ (params : WindowTransferParameters),
        params.cutoffPower = setup.cutoffPower →
        params.scalePower = setup.scalePower →
        params.errorPower ≤ setup.scalePower →
        params.errorPower ≤ badErrorPower →
        params.retainedPower = baseParams.retainedPower →
        params.termCap = baseParams.termCap →
        baseParams.constant ≤ params.constant →
        badConstant ≤ params.constant →
        (s : ℝ) * (s : ℝ) * ((3 : ℝ) ^ setup.budgetII + 1) ≤ params.constant →
        s * s ≤ params.configurationCap →
        ∀ᶠ X : ℝ in atTop,
          ∀ (interval : Arithmetic.SummationInterval X) (M Y : ℕ), 1 ≤ M → 1 ≤ Y →
            Real.rpow X params.cutoffPower / 2 < (M : ℝ) →
            Real.rpow X params.cutoffPower / 2 < (Y : ℝ) →
            X / 4 < (M : ℝ) * (Y : ℝ) → (M : ℝ) * (Y : ℝ) < 2 * X →
            ∃ bad : Finset (ℕ × ℕ),
              bad ⊆ (Finset.Ico M (2 * M)).product (Finset.Ico M (2 * M)) ∧
              (bad.card : ℝ) ≤ params.constant * (M : ℝ) ^ 2 * Real.rpow X (-params.errorPower) ∧
              ∀ (twist : ℝ[X]), twist.natDegree ≤ twistDegree →
              ∀ first ∈ Finset.Ico M (2 * M), ∀ second ∈ Finset.Ico M (2 * M),
                (first, second) ∉ bad →
                Nonempty (WindowTranslation setup.templates (Automata.comparisonCellFamily frames hq)
                  params X 2 first second twist
                  ((Y : ℂ)⁻¹ * Arithmetic.rowCorrelation (Finset.Ico Y (2 * Y))
                    (Arithmetic.productCutoffKernel
                      (windowTwistedSequence X (fun _ n =>
                        Automata.automaticComparisonSequence frames hq (.polynomial P hP hlead)
                          position output n) twist)
                      (interval.indices : Set ℕ)) first second)) := by
  let data := comparisonGlobalData q hq s hs twistDegree htwistDeg
  let shape := comparisonShapeII q hq P hP s hs twistDegree htwistDeg
  let Stage := PolynomialTransferStage shape setup.cutoffII
  let zeta : Stage → ℝ :=
    polynomialTransferStageZeta shape setup.cutoffII setup.budgetII setup.terminalII
  let lambda := primeProportion q setup.prime
  let separation := baseSeparation (fun _ : Fin 1 => q) 0
  let alpha := testAlpha P.natDegree lambda
  let omega := testOmega P.natDegree lambda separation
  have hdeg1 : 1 ≤ P.natDegree := by omega
  have hr : 2 ≤ setup.cutoffII := hP.trans setup.cutoffII_ge
  have hr1 : 1 ≤ setup.cutoffII := hdeg1.trans setup.cutoffII_ge
  have hlambda : 0 < lambda := primeProportion_pos hq setup.prime_prime setup.prime_dvd
  have hlambdaOne : lambda ≤ 1 := (primeProportion_bounds hq setup.prime).2
  have hseparation : 0 < separation := baseSeparation_pos (fun _ : Fin 1 => q) (fun _ => hq) 0
    (fun a ha => False.elim (ha (Subsingleton.elim a 0)))
  have halpha : 0 < alpha := (testAlpha_bounds hP hlambda hlambdaOne).1
  have homega : 0 < omega := (testOmega_bounds hP hlambda hlambdaOne hseparation).1
  have hC1_pos : 0 < modulusConstant 1 P.natDegree := by
    have hlo := modulusConstant_lower 1 hP
    have hdeg := degreeConstant_ge_one hP
    linarith
  have htau (stage : Stage) : 0 < rowTau setup.cutoffII stage.val := rowTau_pos hr1 stage.val
  have htauSmall (stage : Stage) : 3 * rowTau setup.cutoffII stage.val < 1 :=
    rowTau_three_mul_lt_one hr1 stage.val
  have hzeta (stage : Stage) : 0 < zeta stage :=
    rowZeta_pos hr1 setup.budgetII
      (Fintype.card (OriginalLabel (LocalLabel shape) (Fin shape.groups) setup.cutoffII))
      setup.terminalII_pos stage.val
  have hsmall (stage : Stage) : zeta stage ≤
      rowTau setup.cutoffII stage.val / (1000 * setup.budgetII * weightF setup.cutoffII setup.budgetII) :=
    rowZeta_weight_margin hr1 setup.budgetII_ge setup.terminalII_pos setup.terminalII_bound
      (by have := stage.isLt; omega)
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
  have hbadAll (sel₂ : Fin s) := by
    let fixed := setup.fixedII sel₂
    let facts := setup.factsII sel₂
    exact Connection.typeIIStageFailureSum_has_power_bound
      data P.natDegree hdeg1 hP (fun _ : Stage => fixed) (fun _ => setup.prime)
      (fun _ => localEpsilon fixed) zeta (fun _ => facts.independent_reference)
      (fun _ => setup.prime_prime) (fun _ => facts.prime_dvd_reference) hzeta
  choose cBad CBad hcBad hCBad hbadPower using hbadAll
  let badErrorPower : ℝ := (setup.cutoffPower / 2) * finiteStageGain cBad
  let badConstant : ℝ := ∑ sel₂ : Fin s, CBad sel₂
  have hbadErrorPower : 0 < badErrorPower :=
    mul_pos (div_pos setup.cutoffPower_pos (by norm_num)) (finiteStageGain_pos cBad hcBad)
  have hbadConstant : 0 < badConstant := by
    let zeroS : Fin s := ⟨0, hs⟩
    exact Finset.sum_pos (fun sel₂ _ => hCBad sel₂) ⟨zeroS, Finset.mem_univ zeroS⟩
  have hlocalAll (sel₂ : Fin s) (stage : Stage) := by
    let fixed := setup.fixedII sel₂
    let facts := setup.factsII sel₂
    have hmassBound : 2 ≤ fixed.massBound := le_of_eq facts.massBound_eq.symm
    have hheight := facts.heightScale_typeII (by rfl)
    have homegaFixed : rowOmega setup.cutoffII ≤ testOmega P.natDegree
        (primeProportion (data.bases.base fixed.reference.2.1) setup.prime)
        (baseSeparation data.bases.base fixed.reference.2.1) := by
      have hbaseRef : data.bases.base fixed.reference.2.1 = q := rfl
      have hsepRef : baseSeparation data.bases.base fixed.reference.2.1 =
          baseSeparation (fun _ : Fin 1 => q) 0 :=
        (hsepConst fixed.reference.2.1).trans hsep0.symm
      rw [hbaseRef, hsepRef]
      exact setup.rowOmegaII_le
    exact Connection.eventually_typeII_original_pair_hypotheses
      data P.natDegree setup.cutoffII setup.budgetII hdeg1 hP setup.cutoffII_ge setup.budgetII_ge
      setup.orderSumII_le fixed facts.retained_eq hmassBound facts.testPower_le_thousandth
      facts.independent_reference setup.prime_prime facts.prime_dvd_reference
      facts.testPower_le_nu facts.epsilon_le_omega_fourth facts.epsilon_le_row_fourth
      hheight homegaFixed setup.constantII_le facts.badBound_covers (htau stage) (hzeta stage)
      (hsmall stage)
  have hfloorAll (sel₂ : Fin s) (stage : Stage) := by
    let fixed := setup.fixedII sel₂
    let facts := setup.factsII sel₂
    have hkappa : 0 ≤ 2 / setup.cutoffPower :=
      div_nonneg (by norm_num) setup.cutoffPower_pos.le
    have hmargin : (2 / setup.cutoffPower) * (shape.degree : ℝ) <
        zeta stage * fixed.windowLength := by
      have hlt : (2 / setup.cutoffPower) * (shape.degree : ℝ) <
          polynomialStageTruncationExponent P.natDegree 0 (2 / setup.cutoffPower) := by
        dsimp only [shape, comparisonShapeII, globalLocalShape, polynomialStageTruncationExponent]
        linarith
      exact hlt.trans (setup.windowII_margin sel₂ stage)
    exact eventually_polynomialLocalDatum_floor_bounds_cutoff
      fixed hP facts.testPower_le_thousandth setup.cutoffII setup.budgetII setup.cutoffII_ge
      setup.budgetII_ge P rfl hlead (2 / setup.cutoffPower) hkappa (htau stage)
      (htauSmall stage) (hzeta stage) (hsmall stage) hmargin
  have hgridsAll (sel₂ : Fin s) := by
    let fixed := setup.fixedII sel₂
    let facts := setup.factsII sel₂
    exact eventually_nonempty_polynomialGridFamily
      (fun _ : Stage => fixed) (fun _ => setup.prime) (fun _ => degreeConstant P.natDegree) zeta
      (fun _ => hP) (fun _ => facts.independent_reference) (fun _ => setup.prime_prime)
      (fun _ => facts.prime_dvd_reference) (fun _ => facts.epsilon_le_thousandth)
      (fun _ => facts.epsilon_le_omega_fourth)
      (fun _ => (by norm_num : (1 / 10 : ℝ) ≤ 1).trans (degreeConstant_ge_one hP))
      (fun _ => le_rfl) (fun _ => facts.heightScale_typeII (by rfl)) hzeta
  have hunionAll (sel₂ : Fin s) := by
    let fixed := setup.fixedII sel₂
    let facts := setup.factsII sel₂
    have hselectedHeight : fixed.heightScale fixed.reference.2.1 = degreeConstant P.natDegree +
        testAlpha P.natDegree
          (primeProportion (data.bases.base fixed.reference.2.1) setup.prime) := by
      have h := facts.heightScale_typeII (by rfl) fixed.reference.2.1
      dsimp only [fixed, PolynomialTemplateSetup.fixedII, bottomExponent, comparisonShapeII,
        globalLocalShape] at h ⊢
      simpa only [↓reduceIte] using h
    exact Connection.eventually_uniform_typeII_stage_pair_bad_bound
      data P.natDegree hdeg1 hP (fun _ : Stage => fixed) (fun _ => setup.prime)
      (fun _ => localEpsilon fixed) zeta (fun _ => facts.independent_reference)
      (fun _ => setup.prime_prime) (fun _ => facts.prime_dvd_reference)
      (fun _ => facts.epsilon_pos) (fun _ => facts.epsilon_le_thousandth)
      (fun _ => facts.epsilon_le_omega_fourth) (fun _ => hselectedHeight) hzeta hlead
  have hUAll (stage : Stage) := eventually_floor_rpow_bounds (show 0 < 2 * rowTau setup.cutoffII stage.val by
    exact mul_pos (by norm_num) (htau stage))
  have hLenAll (sel₂ : Fin s) (stage : Stage) :=
    (tendsto_rpow_atTop (hzeta stage)).eventually
      (eventually_polynomial_local_lengths (setup.fixedII sel₂) hP (setup.factsII sel₂).testPower_le_thousandth)
  have hRadixAll (sel₂ : Fin s) (stage : Stage) :=
    (tendsto_rpow_atTop (hzeta stage)).eventually (eventual_local_radix_bounds (setup.fixedII sel₂))
  have hOuterAll (stage : Stage) :=
    (tendsto_rpow_atTop (hzeta stage)).eventually (eventually_floor_rpow_bounds (by norm_num : (0 : ℝ) < 2))
  have hThreshAll (stage : Stage) :=
    (tendsto_rpow_atTop (hzeta stage)).eventually (eventually_ge_atTop localThreshold)
  have hselectionAll := eventually_original_selection_with_translation
    (Position := LocalLabel shape) (Group := Fin 2)
    setup.cutoffII setup.budgetII hr setup.budgetII_ge setup.orderSumII_le
    setup.terminalII_pos setup.terminalII_bound
  have hY_all :=
    (eventually_ge_atTop (1 : ℝ)).and
      ((eventually_all.mpr (fun sel₂ => eventually_all.mpr (hlocalAll sel₂))).and
        ((eventually_all.mpr (fun sel₂ => eventually_all.mpr (hfloorAll sel₂))).and
          ((eventually_all.mpr hgridsAll).and
            ((eventually_all.mpr hunionAll).and
              ((eventually_all.mpr hUAll).and
                ((eventually_all.mpr (fun sel₂ => eventually_all.mpr (hLenAll sel₂))).and
                  ((eventually_all.mpr (fun sel₂ => eventually_all.mpr (hRadixAll sel₂))).and
                    ((eventually_all.mpr hOuterAll).and
                      ((eventually_all.mpr hThreshAll).and hselectionAll)))))))))
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp hY_all
  refine ⟨badErrorPower, badConstant, hbadErrorPower, hbadConstant, ?_⟩
  intro params hcutoffEq hscaleEq herrorLe hbadErrorLe hretEq htermEq hbaseConst hbadConstLe
    hsumConst hcap
  have hposAll : ∀ j : Fin s, ∀ᶠ X : ℝ in atTop, (position j : ℝ) ≤ X ^ setup.commonEpsilon :=
    fun j => (tendsto_rpow_atTop setup.commonEpsilon_pos).eventually
      (eventually_ge_atTop (position j : ℝ))
  let coeffCap : ℝ := ∑ i ∈ Finset.range P.natDegree, |P.coeff i|
  have hscaleAll := eventually_original_typeII_digital_scale_bounds hdeg1 zeta
    (fun _ : Stage => omega) (b := setup.cutoffPower) (C1 := modulusConstant 1 P.natDegree)
    (epsilon := setup.commonEpsilon) (coefficientPower := 1) setup.cutoffPower_pos hC1_pos
    hzeta (fun _ => homega) (fun stage => (setup.stageII_bounds stage).2.1)
    setup.commonEpsilon_le_one setup.commonEpsilon_le_half
    (fun stage => (setup.stageII_bounds stage).2.2)
  filter_upwards [eventually_ge_atTop (4 : ℝ),
    (tendsto_rpow_atTop (show 0 < setup.cutoffPower / 4 from
      div_pos setup.cutoffPower_pos (by norm_num))).eventually
      (eventually_ge_atTop (2 : ℝ)),
    (tendsto_rpow_atTop (show 0 < setup.cutoffPower / 2 from
      div_pos setup.cutoffPower_pos (by norm_num))).eventually
      (eventually_ge_atTop Y₀),
    (tendsto_rpow_atTop setup.commonEpsilon_pos).eventually (eventually_ge_atTop P.leadingCoeff),
    eventually_ge_atTop coeffCap,
    eventually_all.mpr hposAll,
    hscaleAll]
      with X hX4 hX_b4 hX_Y0 hleadCap hcoeffCap hposCap hscaleBounds
  have hX1 : 1 ≤ X := by linarith
  have hXpos : 0 < X := zero_lt_one.trans_le hX1
  have hX_sqrt : (2 : ℝ) ≤ X ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.le_sqrt (by norm_num) hXpos.le).mpr (by linarith)
  have hcoeffBound : ∀ i < P.natDegree, |P.coeff i| ≤ X ^ (1 : ℝ) := by
    intro i hi
    rw [Real.rpow_one]
    exact (Finset.single_le_sum (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hi)).trans hcoeffCap
  intro interval M Y hM hY hMlo hYlo hMYlo hMYhi
  have hMlo' : X ^ setup.cutoffPower / 2 < (M : ℝ) := by
    change X ^ params.cutoffPower / 2 < (M : ℝ) at hMlo
    rwa [hcutoffEq] at hMlo
  have hYlo' : X ^ setup.cutoffPower / 2 < (Y : ℝ) := by
    change X ^ params.cutoffPower / 2 < (Y : ℝ) at hYlo
    rwa [hcutoffEq] at hYlo
  have hbox := typeII_arithmetic_box_original_bounds hXpos hMlo' hYlo' hMYhi
  have hbounds := hscaleBounds (M : ℝ) (Y : ℝ) hbox.1 hbox.2.1 hbox.2.2.1 hbox.2.2.2
  obtain ⟨hMone, hYone, _hXinnerY, _hMY_scale, hstageM, hPbounds, hposBounds⟩ := hbounds
  have hYpos : 0 < (Y : ℝ) := zero_lt_one.trans_le hYone
  have hY_34 : X ^ (3 * setup.cutoffPower / 4) ≤ (Y : ℝ) := by
    calc
      X ^ (3 * setup.cutoffPower / 4) = X ^ setup.cutoffPower / X ^ (setup.cutoffPower / 4) := by
        rw [← Real.rpow_sub hXpos]
        congr 1; ring
      _ ≤ X ^ setup.cutoffPower / 2 :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hXpos.le _) (by norm_num) hX_b4
      _ ≤ (Y : ℝ) := hYlo'.le
  have hY_12 : X ^ (setup.cutoffPower / 2) ≤ (Y : ℝ) := by
    calc
      X ^ (setup.cutoffPower / 2) ≤ X ^ (3 * setup.cutoffPower / 4) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [setup.cutoffPower_pos])
      _ ≤ (Y : ℝ) := hY_34
  have hY_thresh : Y₀ ≤ (Y : ℝ) := hX_Y0.trans hY_12
  have hX_box_scale : 2 * X ≤ (Y : ℝ) ^ (2 / setup.cutoffPower) := by
    have hbPos : 0 < setup.cutoffPower := setup.cutoffPower_pos
    have h2X : 2 * X ≤ X ^ (3 / 2 : ℝ) := by
      calc
        2 * X ≤ X ^ (1 / 2 : ℝ) * X ^ (1 : ℝ) := by
          rw [Real.rpow_one]
          exact mul_le_mul_of_nonneg_right hX_sqrt hXpos.le
        _ = X ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_add hXpos]
          congr 1; norm_num
    calc
      2 * X ≤ X ^ (3 / 2 : ℝ) := h2X
      _ = (X ^ (3 * setup.cutoffPower / 4)) ^ (2 / setup.cutoffPower) := by
        rw [← Real.rpow_mul hXpos.le]
        congr 1
        field_simp [hbPos.ne']
        ring
      _ ≤ (Y : ℝ) ^ (2 / setup.cutoffPower) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hXpos.le _) hY_34 (by positivity)
  obtain ⟨_hY_one, hlocalY, hfloorY, hgridsY, hunionY, hUY, hLenY, hRadixY, hOuterY,
    hThreshY, hselectionY⟩ := hY₀ (Y : ℝ) hY_thresh
  let grids := fun sel₂ : Fin s => Classical.choice (hgridsY sel₂)
  let positions : GlobalPosition data := fun _ j => position j
  have hinjective : ∀ a, Function.Injective (positions a) := fun _ => hinj
  let bad : Finset (ℕ × ℕ) := Finset.univ.biUnion fun sel₂ : Fin s =>
    Connection.originalTypeIIStageBadPairs data P.natDegree hdeg1 positions
      (fun stage => (grids sel₂ stage).grid) (fun _ => setup.prime) (P.coeff P.natDegree) M
  refine ⟨bad, ?_, ?_, ?_⟩
  · intro pair hpair
    obtain ⟨sel₂, _, hmem⟩ := Finset.mem_biUnion.mp hpair
    have hm := (Connection.mem_originalTypeIIStageBadPairs data P.natDegree hdeg1 positions
      (fun stage => (grids sel₂ stage).grid) (fun _ => setup.prime) (P.coeff P.natDegree)
      M pair.1 pair.2).mp hmem
    exact Finset.mem_product.mpr ⟨hm.1, hm.2.1⟩
  · have hcardLe : (bad.card : ℝ) ≤ ∑ sel₂ : Fin s,
        ((Connection.originalTypeIIStageBadPairs data P.natDegree hdeg1 positions
          (fun stage => (grids sel₂ stage).grid) (fun _ => setup.prime)
          (P.coeff P.natDegree) M).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hleadNonneg : 0 ≤ P.coeff P.natDegree := hlead.le.trans_eq Polynomial.coeff_natDegree.symm
    have hleadCap' : P.coeff P.natDegree ≤ X ^ setup.commonEpsilon := by
      simpa only [Polynomial.coeff_natDegree] using hleadCap
    have hPstage := (hPbounds P hleadNonneg hleadCap' hcoeffBound).2
    have hposStage : ∀ (stage : Stage) (a : Fin data.bases.count) (j : Fin (data.positionCount a)),
        (positions a j : ℝ) ≤ ((Y : ℝ) ^ zeta stage) ^ (omega ^ 4) :=
      fun stage a j => (hposBounds (positions a j : ℝ) (hposCap j)).2 stage
    have hMstage : ∀ stage : Stage,
        ((Y : ℝ) ^ zeta stage) ^ (5000 * modulusConstant data.bases.count P.natDegree) ≤ (M : ℝ) :=
      hstageM
    have hperBad (sel₂ : Fin s) :
        ((Connection.originalTypeIIStageBadPairs data P.natDegree hdeg1 positions
          (fun stage => (grids sel₂ stage).grid) (fun _ => setup.prime)
          (P.coeff P.natDegree) M).card : ℝ) ≤
          CBad sel₂ * (M : ℝ) ^ 2 * Real.rpow X (-params.errorPower) := by
      let fixed := setup.fixedII sel₂
      have hbaseRef : data.bases.base fixed.reference.2.1 = q := rfl
      have hsepRef : baseSeparation data.bases.base fixed.reference.2.1 =
          baseSeparation (fun _ : Fin 1 => q) 0 :=
        (hsepConst fixed.reference.2.1).trans hsep0.symm
      have hPstage' : ∀ stage : Stage, P.coeff P.natDegree ≤
          ((Y : ℝ) ^ zeta stage) ^
            (testOmega P.natDegree (primeProportion (data.bases.base fixed.reference.2.1) setup.prime)
              (baseSeparation data.bases.base fixed.reference.2.1) ^ 4 / 100) := by
        intro stage
        rw [hbaseRef, hsepRef]
        exact hPstage stage
      have hposStage' : ∀ stage a j, (positions a j : ℝ) ≤
          ((Y : ℝ) ^ zeta stage) ^
            (testOmega P.natDegree (primeProportion (data.bases.base fixed.reference.2.1) setup.prime)
              (baseSeparation data.bases.base fixed.reference.2.1) ^ 4) := by
        intro stage a j
        rw [hbaseRef, hsepRef]
        exact hposStage stage a j
      have hleadLow : P.leadingCoeff ≤ P.coeff P.natDegree :=
        le_of_eq Polynomial.coeff_natDegree.symm
      have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
      have hu := (hunionY sel₂ (fun stage => (grids sel₂ stage).grid)
        (fun stage => (grids sel₂ stage).lowerHeight_eq)
        (fun stage => (grids sel₂ stage).retainedHeight_eq)
        (P.coeff P.natDegree) hleadLow hPstage' positions hposStage' M hM hMstage
        (FiniteLaw.uniform (Fin M))).2
      have hfail := hbadPower sel₂ (Y : ℝ) hYone
      have hY_err : (Y : ℝ) ^ (-cBad sel₂) ≤ X ^ (-params.errorPower) := by
        have hp1 := powerSaving_of_inner_lower (X := X) (Y := (Y : ℝ))
          (theta := setup.cutoffPower / 2) (c := cBad sel₂) (defect := 1)
          hXpos hY_12 (hcBad sel₂).le zero_le_one
        have hp2 : X ^ (-(setup.cutoffPower / 2 * cBad sel₂) * 1) ≤ X ^ (-params.errorPower) := by
          apply Real.rpow_le_rpow_of_exponent_le hX1
          have hcLe : badErrorPower ≤ (setup.cutoffPower / 2) * cBad sel₂ :=
            mul_le_mul_of_nonneg_left (finiteStageGain_le cBad sel₂)
              (div_nonneg setup.cutoffPower_pos.le (by norm_num))
          linarith [hbadErrorLe]
        calc
          (Y : ℝ) ^ (-cBad sel₂) = (Y : ℝ) ^ (-cBad sel₂ * 1) := by ring_nf
          _ ≤ X ^ (-(setup.cutoffPower / 2 * cBad sel₂) * 1) := hp1
          _ ≤ X ^ (-params.errorPower) := hp2
      calc
        ((Connection.originalTypeIIStageBadPairs data P.natDegree hdeg1 positions
            (fun stage => (grids sel₂ stage).grid) (fun _ => setup.prime)
            (P.coeff P.natDegree) M).card : ℝ)
            ≤ (M : ℝ) ^ 2 * Connection.typeIIStageFailureSum data P.natDegree hdeg1
                (fun _ : Stage => fixed) (fun _ => setup.prime) (fun _ => localEpsilon fixed)
                zeta (Y : ℝ) := hu
        _ ≤ (M : ℝ) ^ 2 * (CBad sel₂ * (Y : ℝ) ^ (-cBad sel₂)) :=
            mul_le_mul_of_nonneg_left hfail (sq_nonneg _)
        _ ≤ (M : ℝ) ^ 2 * (CBad sel₂ * X ^ (-params.errorPower)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hY_err (hCBad sel₂).le) (sq_nonneg _)
        _ = CBad sel₂ * (M : ℝ) ^ 2 * Real.rpow X (-params.errorPower) := by
            rw [show Real.rpow X (-params.errorPower) = X ^ (-params.errorPower) from rfl]
            ring
    calc
      (bad.card : ℝ) ≤ ∑ sel₂ : Fin s, CBad sel₂ * (M : ℝ) ^ 2 * Real.rpow X (-params.errorPower) :=
          hcardLe.trans (Finset.sum_le_sum (fun sel₂ _ => hperBad sel₂))
      _ = badConstant * (M : ℝ) ^ 2 * Real.rpow X (-params.errorPower) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
      _ ≤ params.constant * (M : ℝ) ^ 2 * Real.rpow X (-params.errorPower) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hXpos.le _)
          exact mul_le_mul_of_nonneg_right hbadConstLe (sq_nonneg _)
  -- Surviving Type-II pair construction
  intro twist htwist first hfirst second hsecond hnotBad
  let inner := pairCutoffInterval interval Y first second
  let A : ℕ := naturalIntervalStart inner.indices
  let L : ℕ := inner.indices.card
  have hcanonical := productCutoff_correlation_canonical_Ico
    (windowTwistedSequence X (fun _ n =>
      Automata.automaticComparisonSequence frames hq (.polynomial P hP hlead) position output n) twist)
    interval Y first second
  have hintervalY : ∀ n ∈ Finset.Ico A (A + L), (Y : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * (Y : ℝ) :=
    fun n hn => ⟨(hcanonical.2 n hn).1, (hcanonical.2 n hn).2.le⟩
  have hintervalRange : ∀ n ∈ Finset.range L,
      (Y : ℝ) ≤ (((A : ℤ) + (n : ℤ) : ℤ) : ℝ) ∧ (((A : ℤ) + (n : ℤ) : ℤ) : ℝ) ≤ 2 * (Y : ℝ) := by
    intro n hn
    have hnIco : A + n ∈ Finset.Ico A (A + L) :=
      Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by linarith [Finset.mem_range.mp hn]⟩
    simpa only [Int.cast_add, Int.cast_natCast, Nat.cast_add] using hintervalY (A + n) hnIco
  have hLY1 : (L : ℝ) ≤ (Y : ℝ) + 1 := originalInterval_length_le_real_scale hYpos.le hintervalRange
  have hLY : (L : ℝ) ≤ 2 * (Y : ℝ) := by linarith
  have hleadNonneg : 0 ≤ P.coeff P.natDegree := hlead.le.trans_eq Polynomial.coeff_natDegree.symm
  have hleadCap' : P.coeff P.natDegree ≤ X ^ setup.commonEpsilon := by
    simpa only [Polynomial.coeff_natDegree] using hleadCap
  have hPcoeffs := (hPbounds P hleadNonneg hleadCap' hcoeffBound).1
  have hposStage : ∀ (stage : Stage) (a : Fin data.bases.count) (j : Fin (data.positionCount a)),
      (positions a j : ℝ) ≤ ((Y : ℝ) ^ zeta stage) ^ (omega ^ 4) :=
    fun stage a j => (hposBounds (positions a j : ℝ) (hposCap j)).2 stage
  let polynomial : LocalLabel shape → ℝ[X] := fun label =>
    scaledInputPolynomial P (twoGroupMultiplier first second label.1 : ℝ)
      (positions label.2.1 label.2.2 : ℝ)
  let constant : Fin 2 → ℝ := fun group =>
    P.coeff P.natDegree * (twoGroupMultiplier first second group : ℝ) ^ (P.natDegree - 1)
  have hpolynomial (label : LocalLabel shape) : (polynomial label).natDegree ≤ setup.cutoffII :=
    (scaledInputPolynomial_natDegree P le_rfl _ _).trans setup.cutoffII_ge
  obtain ⟨stageIdx, active, representation, hstageLe, _hcardEq, hcontrol,
    hbadRows, hgoodRows, _hmeans, htranslation⟩ :=
    hselectionY polynomial constant hpolynomial (originalIntervalCenters (A : ℤ) L)
      (originalIntervalCenters_box hYpos.le hintervalRange)
  have hstageLe' :
      stageIdx ≤ Fintype.card (OriginalLabel (LocalLabel shape) (Fin shape.groups) setup.cutoffII) :=
    hstageLe
  let stage : Stage := ⟨stageIdx, Nat.lt_succ_of_le hstageLe'⟩
  let N : ℝ := (Y : ℝ) ^ zeta stage
  have hN : 1 ≤ N := Real.one_le_rpow hYone (hzeta stage).le
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  let tau : ℝ := rowTau setup.cutoffII stageIdx
  have htauPos : 0 < tau := htau stage
  let U : ℕ := ⌊(Y : ℝ) ^ (2 * tau)⌋₊
  have hUbounds := hUY stage
  have hUpos : 0 < U := hUbounds.1
  let Xlen : ℕ := localOuterLength N
  let Tlen_fun (sel₂ : Fin s) : ℕ := localInnerLength (setup.fixedII sel₂) (localEpsilon (setup.fixedII sel₂)) N
  have hOuterBounds := hOuterY stage
  have hXpos' : 0 < Xlen := by
    simpa only [Xlen, N, localOuterLength, Int.floor_toNat, Real.rpow_two] using hOuterBounds.1
  have hXheight : (Xlen : ℝ) ≤ N ^ 2 := by
    simpa only [Xlen, N, localOuterLength, Int.floor_toNat, Real.rpow_two] using hOuterBounds.2.2
  have : NeZero U := ⟨Nat.ne_of_gt hUpos⟩
  have : NeZero Xlen := ⟨Nat.ne_of_gt hXpos'⟩
  let exceptional := originalBadSet
    (Connection.typeIIRows data P.natDegree setup.cutoffII hdeg1 P positions first second)
    active (originalIntervalCenters (A : ℤ) L) ⌊N ^ (weightF setup.cutoffII setup.budgetII : ℝ)⌋₊
    ((Y : ℝ) ^ (-tau))
  let badIndices := originalBadIndices (A : ℤ) L exceptional
  let center : Fin L → ℤ := fun n => (A : ℤ) + (n.val : ℤ)
  have hcenterBounds (n : Fin L) :
      (Y : ℝ) / 2 ≤ (center n : ℝ) ∧ (center n : ℝ) ≤ 3 * (Y : ℝ) := by
    have hh := hintervalRange n.val (Finset.mem_range.mpr n.isLt)
    dsimp only [center]
    constructor <;> linarith
  have hcenterExact (n : Fin L) :
      (Y : ℝ) ≤ (center n : ℝ) ∧ (center n : ℝ) ≤ 2 * (Y : ℝ) :=
    hintervalRange n.val (Finset.mem_range.mpr n.isLt)
  have hcenterPos (n : Fin L) : 0 < center n := by
    have hh := (hcenterExact n).1
    exact_mod_cast (by linarith : (0 : ℝ) < (center n : ℝ))
  have hnonres (n : Fin L) (hn : n.val ∉ badIndices) :
      RowNonresonance
        (fun a : active =>
          (Connection.typeIIRows data P.natDegree setup.cutoffII hdeg1 P positions first second a.val).eval
            (center n : ℝ)) (N ^ (weightF setup.cutoffII setup.budgetII : ℝ)) ((Y : ℝ) ^ (-tau)) := by
    apply hgoodRows (center n) (originalIntervalCenters_mem (A : ℤ) L n)
    intro hmem
    exact hn ((originalBadIndices_mem_iff (A : ℤ) L exceptional n).mpr hmem)
  have hsumOrder : ∑ a : active, originalOrder setup.cutoffII a.val ≤ setup.budgetII := by
    simpa only [constraintLabel_card] using originalConstraintLabel_card_le active setup.orderSumII_le
  have hgoodStage (sel₂ : Fin s) : ¬ Connection.typeIIPairBad data P.natDegree hdeg1 positions
      (grids sel₂ stage).grid setup.prime (P.coeff P.natDegree) first second := by
    have hnotMem : (first, second) ∉ Connection.originalTypeIIStageBadPairs data P.natDegree hdeg1 positions
        (fun st => (grids sel₂ st).grid) (fun _ => setup.prime) (P.coeff P.natDegree) M := by
      intro hmem
      exact hnotBad (Finset.mem_biUnion.mpr ⟨sel₂, Finset.mem_univ _, hmem⟩)
    exact ((Connection.typeIIStagePairBad_complement data P.natDegree hdeg1 positions
      (fun st => (grids sel₂ st).grid) (fun _ => setup.prime)
      (P.coeff P.natDegree) first second).mp (by
        intro hbadUnion
        apply hnotMem
        exact (Connection.mem_originalTypeIIStageBadPairs data P.natDegree hdeg1 positions
          (fun st => (grids sel₂ st).grid) (fun _ => setup.prime)
          (P.coeff P.natDegree) M first second).mpr ⟨hfirst, hsecond, hbadUnion⟩)) stage
  have hlocalSel (sel₂ : Fin s) :=
    let fixed := setup.fixedII sel₂
    let witness := grids sel₂ stage
    have hbaseRef : data.bases.base fixed.reference.2.1 = q := rfl
    have hsepRef : baseSeparation data.bases.base fixed.reference.2.1 =
        baseSeparation (fun _ : Fin 1 => q) 0 :=
      (hsepConst fixed.reference.2.1).trans hsep0.symm
    have hposStageSel₂ : ∀ a j, (positions a j : ℝ) ≤
        ((Y : ℝ) ^ zeta stage) ^
          (testOmega P.natDegree (primeProportion (data.bases.base fixed.reference.2.1) setup.prime)
            (baseSeparation data.bases.base fixed.reference.2.1) ^ 4) := by
      intro a j
      rw [hbaseRef, hsepRef]
      exact hposStage stage a j
    hlocalY sel₂ stage hYpos witness.grid witness.lowerHeight_eq
      witness.retainedHeight_eq witness.commonMultiplier witness.commonMultiplier_pos
      witness.commonModulus_eq witness.inverse_congruence witness.foreign_divisibility
      witness.commonModulus_le positions hinjective hposStageSel₂ P rfl M hM
      first second hfirst hsecond (hgoodStage sel₂) twist htwist active representation hcontrol
      L center badIndices hLY1 (fun n _ => hcenterBounds n) hnonres
  have hN_scale : X ^ params.scalePower ≤ N := by
    rw [hscaleEq]
    calc
      X ^ setup.scalePower ≤ X ^ ((setup.cutoffPower / 2) * zeta stage) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (setup.scalePower_le_II stage)
      _ = (X ^ (setup.cutoffPower / 2)) ^ zeta stage := by
        rw [← Real.rpow_mul hXpos.le]
      _ ≤ (Y : ℝ) ^ zeta stage :=
        Real.rpow_le_rpow (Real.rpow_nonneg hXpos.le _) hY_12 (hzeta stage).le
  have hN_inv : N ^ (-1 : ℝ) ≤ X ^ (-params.errorPower) := by
    calc
      N ^ (-1 : ℝ) ≤ (X ^ params.scalePower) ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, Real.rpow_neg_one]
        exact inv_anti₀ (Real.rpow_pos_of_pos hXpos _) hN_scale
      _ = X ^ (-params.scalePower) := by
        rw [← Real.rpow_mul hXpos.le]
        ring_nf
      _ ≤ X ^ (-params.errorPower) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (neg_le_neg (herrorLe.trans_eq hscaleEq.symm))
  -- Per `(sel₁, sel₂)` pair, build configuration, substitution, and translation error bound
  have hpiece (sel₁ sel₂ : Fin s) :
      ∃ (cfg : WindowConfiguration (setup.templateII sel₂) X params.scalePower 2 first second twist)
        (sub : WindowSubstitution cfg (Automata.comparisonCellFamily frames hq)
          params.termCap params.constant params.retainedPower params.constant),
        ‖((Y : ℝ) : ℂ)⁻¹ * intervalSum (A : ℤ) L
            (typeIIComparisonPiece frames hq (.polynomial P hP hlead) position output
              sel₁ sel₂ first second twist) -
          windowSubstitutionMean sub‖ ≤
          ((3 : ℝ) ^ setup.budgetII + 1) * N ^ (-1 : ℝ) := by
    let fixed := setup.fixedII sel₂
    let witness := grids sel₂ stage
    let R := polynomialGridReturnModulus fixed setup.prime N
    let D := witness.grid.commonModulus / R
    obtain ⟨hD, hMD, _hweight0, hdata⟩ := hlocalSel sel₂
    have hDheight : (D : ℝ) ≤ N ^ ((weightC setup.cutoffII : ℝ) + 1) := by
      calc
        _ ≤ (witness.grid.commonModulus : ℝ) := by exact_mod_cast witness.quotient_le_common
        _ ≤ N ^ modulusConstant 1 P.natDegree := witness.commonModulus_le
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN (by linarith only [setup.constantII_le])
    have hRheight : (R : ℝ) ≤ N := witness.returnModulus_le.trans (by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hN (by norm_num : (19 / 25 : ℝ) ≤ 1))
    let order : active → ℕ := fun a => originalOrder setup.cutoffII a.val
    let b := constraintDenominator setup.cutoffII representation.denominator
    let coordinates := constraintCoordinates order setup.cutoffII representation.denominator
      D witness.grid.commonModulus representation.denominator_pos hD witness.grid.commonModulus_pos
      (fun a => (originalOrder_bounds hr a.val).2) hMD
    let radius := constraintRadius order setup.cutoffII N
    let value := fun (n : ℤ) (a : active) =>
      (originalRows setup.cutoffII polynomial constant a.val).eval (n : ℝ)
    let weight : ℤ → Fin U → ℝ := fun n u =>
      coordinates.weight radius (value n) (fun _ => 0) ((1 : ℤ) + u.val)
    have hweightAll (n : ℤ) (u : Fin U) : 0 ≤ weight n u :=
      (polynomial_constraintWeight_bounds order setup.cutoffII setup.budgetII
        representation.denominator D witness.grid.commonModulus hr1 setup.budgetII_ge hsumOrder
        representation.denominator_pos hD witness.grid.commonModulus_pos
        (fun a => (originalOrder_bounds hr a.val).2) hMD hN (value n) (fun _ => 0)
        ((1 : ℤ) + u.val)).1
    have hWheight (n : ℤ) (u : Fin U) : weight n u ≤ N ^ (weightG setup.cutoffII setup.budgetII : ℝ) :=
      (polynomial_constraintWeight_bounds order setup.cutoffII setup.budgetII
        representation.denominator D witness.grid.commonModulus hr1 setup.budgetII_ge hsumOrder
        representation.denominator_pos hD witness.grid.commonModulus_pos
        (fun a => (originalOrder_bounds hr a.val).2) hMD hN (value n) (fun _ => 0)
        ((1 : ℤ) + u.val)).2
    let multiplier : Fin shape.groups → ℝ := fun g => (twoGroupMultiplier first second g : ℝ)
    have hfirstPos : 1 ≤ first := hM.trans (Finset.mem_Ico.mp hfirst).1
    have hsecondPos : 1 ≤ second := hM.trans (Finset.mem_Ico.mp hsecond).1
    have hfirstLt : first < 2 * M := (Finset.mem_Ico.mp hfirst).2
    have hsecondLt : second < 2 * M := (Finset.mem_Ico.mp hsecond).2
    have hmultiplier : ∀ i, multiplier i ≠ 0 := fun i => by
      dsimp only [multiplier, twoGroupMultiplier]
      split_ifs <;> positivity
    let posFn : LocalLabel shape → ℝ := fun label => (position label.2.2 : ℝ)
    let datum := polynomialPairDatum shape P rfl multiplier hmultiplier posFn
      (U := U) center b D R (Nat.one_le_pow _ _ representation.denominator_pos) hD
      witness.returnModulus_pos twist htwist
    let cfg : WindowConfiguration (setup.templateII sel₂) X params.scalePower 2 first second twist :=
      { groups_eq := rfl
        scale := N
        scale_ge_two := hlocalThresh.trans (hThreshY stage)
        scale_lower := hN_scale
        grid := witness.grid
        count := Fintype.card (Fin L × Fin U)
        data := originalPairData (originalIntervalMass (Y : ℝ) badIndices)
          (originalIntervalMass_nonneg hYpos.le badIndices)
          (fun n : Fin L => weight (center n))
          (fun n => hweightAll (center n)) datum
        tests := hdata
        center := fun idx => center (originalPairEnumeration L U idx).1
        center_pos := fun idx => hcenterPos (originalPairEnumeration L U idx).1
        multiplier := twoGroupMultiplier first second
        multiplier_pos := fun g => by
          dsimp only [twoGroupMultiplier]
          split_ifs <;> omega
        multiplier_eq := fun g => by
          dsimp only [multiplier, twoGroupMultiplier]
          rcases Nat.eq_zero_or_pos g.val with hg | hg
          · simp only [Fin.ext_iff, Fin.val_zero, hg, ↓reduceIte]
          · have hg1 : g.val = 1 := by
              have := g.isLt
              change g.val < 2 at this
              omega
            simp only [Fin.ext_iff, Fin.val_zero, hg1, one_ne_zero, ↓reduceIte]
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
      have huBound : (uNat : ℝ) ≤ (Y : ℝ) ^ (2 * tau) :=
        huLeU.trans (Nat.floor_le (Real.rpow_nonneg hYpos.le _))
      have hdenom : 1 ≤ representation.denominator := representation.denominator_pos
      have hdenomH : (representation.denominator : ℝ) ≤ N ^ (rowOmega setup.cutoffII ^ 4) :=
        hcontrol.height.1
      have hmultCond : ∀ i : Fin shape.groups, 1 ≤ multiplier i ∧ multiplier i * (Y : ℝ) ≤ 2 * (2 * X) := by
        intro i
        dsimp only [multiplier, twoGroupMultiplier]
        split_ifs
        · refine ⟨by exact_mod_cast hfirstPos, ?_⟩
          have h1 : (first : ℝ) * (Y : ℝ) ≤ (2 * (M : ℝ)) * (Y : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hfirstLt.le) hYpos.le
          have h2 : (2 * (M : ℝ)) * (Y : ℝ) ≤ 2 * (2 * X) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hMYhi.le (by norm_num)
          exact h1.trans h2
        · refine ⟨by exact_mod_cast hsecondPos, ?_⟩
          have h1 : (second : ℝ) * (Y : ℝ) ≤ (2 * (M : ℝ)) * (Y : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hsecondLt.le) hYpos.le
          have h2 : (2 * (M : ℝ)) * (Y : ℝ) ≤ 2 * (2 * X) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hMYhi.le (by norm_num)
          exact h1.trans h2
      have hposCond : ∀ l : LocalLabel shape, 0 ≤ posFn l ∧ posFn l ≤ 2 * X := by
        intro l
        refine ⟨Nat.cast_nonneg _, ?_⟩
        have h1 : (position l.2.2 : ℝ) ≤ X := (hposCap l.2.2).trans (by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX1 setup.commonEpsilon_le_one)
        linarith only [h1, hXpos]
      have hstepPos : 1 ≤ b * D * uNat :=
        Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow _ _ hdenom) hD) huPos
      exact hfloorY sel₂ stage representation.denominator D uNat (b * D * uNat)
        hdenom hD huPos hdenomH hDheight huBound rfl (2 * X) (center nIdx) hX_box_scale
        (hcenterExact nIdx).1 (hcenterExact nIdx).2 multiplier hmultiplier posFn hmultCond hposCond
        R hstepPos witness.returnModulus_pos twist htwist x t label
    obtain ⟨subBase, hsubEq⟩ := hsubII sel₁ sel₂ N (hThreshY stage) X params.scalePower first second twist
      cfg rfl hfloorCfg
    have hconstBase : 0 ≤ baseParams.constant := (by norm_num : (0 : ℝ) ≤ 1).trans baseParams.constant_ge_one
    let sub : WindowSubstitution cfg (Automata.comparisonCellFamily frames hq)
        params.termCap params.constant params.retainedPower params.constant :=
      widenWindowSubstitution subBase (le_of_eq htermEq.symm) hbaseConst
        (le_of_eq hretEq) hbaseConst hconstBase
    have hlenBounds := hLenY sel₂ stage
    have hradBounds := hRadixY sel₂ stage
    have hQpos : 0 < localRadix fixed (localEpsilon fixed) N :=
      (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 4)
        (hradBounds.2 fixed.reference.2.1).2.2).trans_le
          (localBaseRadix_le_selected fixed (localEpsilon fixed) N fixed.reference.2.1)
    have hTpos : 0 < Tlen_fun sel₂ := Nat.pow_pos hQpos
    have : NeZero (Tlen_fun sel₂) := ⟨Nat.ne_of_gt hTpos⟩
    have hTheight : (Tlen_fun sel₂ : ℝ) ≤ N ^ 2 := by
      calc
        (Tlen_fun sel₂ : ℝ) ≤ N := hlenBounds.2
        _ = N * 1 := (mul_one N).symm
        _ ≤ N * N := mul_le_mul_of_nonneg_left hN hNpos.le
        _ = N ^ 2 := (sq N).symm
    have herr := intervalSum_sub_originalPairMean_le fixed setup.cutoffII setup.budgetII hr
      setup.budgetII_ge polynomial constant representation hYpos hN htauPos (hzeta stage)
      D witness.grid.commonModulus R hD witness.grid.commonModulus_pos witness.returnModulus_pos
      hMD witness.commonModulus_factorization hDheight hRheight rfl hXheight hTheight
      (A : ℤ) L hintervalRange hLY exceptional hbadRows htranslation
      (typeIIComparisonPiece frames hq (.polynomial P hP hlead) position output sel₁ sel₂ first second twist)
      (norm_typeIIComparisonPiece_le_one frames hq (.polynomial P hP hlead) position output houtput
        sel₁ sel₂ first second twist)
      weight hweightAll hWheight (fun n u => rfl)
    have hfixedEq : (setup.templateII sel₂).fixed = fixed := rfl
    have hTlenEq : localInnerLength (setup.templateII sel₂).fixed
        (localEpsilon (setup.templateII sel₂).fixed) cfg.scale = Tlen_fun sel₂ := by
      rw [hfixedEq]
    have hmeanEq := typeII_windowSubstitutionMean_eq setup frames output sel₁ sel₂ cfg
      subBase sub hsubEq (fun _ _ _ => rfl) hfloorCfg
      (comparisonTypeIILabelEquiv q hq s hs twistDegree htwistDeg P.natDegree hdeg1)
      (fun _ => rfl) (fun _ => Fin.ext rfl) (fun _ => rfl)
      (L := L) (U := U) (Xlen := Xlen) (Tlen := Tlen_fun sel₂)
      (cutoff := setup.cutoffII) (denom := representation.denominator) (D := D)
      (A := (A : ℤ)) (Y := (Y : ℝ)) (bad := badIndices) (weight := weight)
      rfl rfl hTlenEq
      (fun i => by
        rw [show (Fin.cast rfl i : Fin (Fintype.card (Fin L × Fin U))) = i from Fin.ext rfl]
        dsimp only [cfg, originalPairData, badIndices, center]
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
  choose cfgPair subPair herrPair using hpiece
  -- Assemble the `s * s` transported pieces and sum their error bounds
  let finII : Fin (s * s) → Fin (s + s) := fun k =>
    PolynomialTemplateSetup.indexII (finProdFinEquiv.symm k).2
  refine ⟨{
    pieceCount := s * s
    pieceCount_le := hcap
    templateIndex := finII
    configuration := fun piece =>
      transportWindowConfiguration (setup.templates_indexII (finProdFinEquiv.symm piece).2).symm
        (cfgPair (finProdFinEquiv.symm piece).1 (finProdFinEquiv.symm piece).2)
    substitution := fun piece =>
      transportWindowSubstitution (setup.templates_indexII (finProdFinEquiv.symm piece).2).symm
        (subPair (finProdFinEquiv.symm piece).1 (finProdFinEquiv.symm piece).2)
    translation_error := ?_ }⟩
  have hinnerEq := summationInterval_canonical_Ico inner
  have htypeII_sum :
      ((Y : ℂ)⁻¹ * Arithmetic.rowCorrelation (Finset.Ico Y (2 * Y))
        (Arithmetic.productCutoffKernel
          (windowTwistedSequence X (fun _ n =>
            Automata.automaticComparisonSequence frames hq (.polynomial P hP hlead) position output n)
            twist)
          (interval.indices : Set ℕ)) first second) =
      ∑ piece : Fin (s * s),
        ((Y : ℝ) : ℂ)⁻¹ * intervalSum (A : ℤ) L
          (typeIIComparisonPiece frames hq (.polynomial P hP hlead) position output
            (finProdFinEquiv.symm piece).1 (finProdFinEquiv.symm piece).2 first second twist) := by
    rw [hcanonical.1, ← Finset.mul_sum]
    have hprodSum :
        (∑ piece : Fin (s * s),
          intervalSum (A : ℤ) L
            (typeIIComparisonPiece frames hq (.polynomial P hP hlead) position output
              (finProdFinEquiv.symm piece).1 (finProdFinEquiv.symm piece).2 first second twist)) =
        ∑ sel₁ : Fin s, ∑ sel₂ : Fin s,
          intervalSum (A : ℤ) L
            (typeIIComparisonPiece frames hq (.polynomial P hP hlead) position output
              sel₁ sel₂ first second twist) := by
      rw [Fintype.sum_equiv finProdFinEquiv.symm _
        (fun p : Fin s × Fin s => intervalSum (A : ℤ) L
          (typeIIComparisonPiece frames hq (.polynomial P hP hlead) position output
            p.1 p.2 first second twist))
        (fun _ => rfl), Fintype.sum_prod_type]
    rw [hprodSum]
    dsimp only [intervalSum]
    have hpieces :
        (∑ sel₁ : Fin s, ∑ sel₂ : Fin s,
          ∑ k ∈ Finset.range L,
            typeIIComparisonPiece frames hq (.polynomial P hP hlead) position output
              sel₁ sel₂ first second twist ((A : ℤ) + (k : ℤ))) =
        ∑ k ∈ Finset.range L,
          windowTwistedSequence X (fun _ n =>
            Automata.automaticComparisonSequence frames hq (.polynomial P hP hlead) position output n)
            twist (first * (A + k)) *
          (starRingEnd ℂ) (windowTwistedSequence X (fun _ n =>
            Automata.automaticComparisonSequence frames hq (.polynomial P hP hlead) position output n)
            twist (second * (A + k))) := by
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin s))) (t := Finset.range L)]
      apply Finset.sum_congr rfl
      intro k hk
      have hkIco : A + k ∈ Finset.Ico A (A + L) :=
        Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by linarith [Finset.mem_range.mp hk]⟩
      have hkInner : A + k ∈ inner.indices := hinnerEq.1.symm ▸ hkIco
      have hkFilter : first * (A + k) ∈ interval.indices ∧ second * (A + k) ∈ interval.indices := by
        have hmem : A + k ∈ (Finset.Ico Y (2 * Y)).filter
            (fun n => first * n ∈ interval.indices ∧ second * n ∈ interval.indices) := by
          simpa only [inner, pairCutoffInterval] using hkInner
        exact (Finset.mem_filter.mp hmem).2
      have hXlo1 : X ≤ ((first * (A + k) : ℕ) : ℝ) := interval.lower _ hkFilter.1
      have hXhi1 : ((first * (A + k) : ℕ) : ℝ) < 2 * X := interval.upper _ hkFilter.1
      have hXlo2 : X ≤ ((second * (A + k) : ℕ) : ℝ) := interval.lower _ hkFilter.2
      have hXhi2 : ((second * (A + k) : ℕ) : ℝ) < 2 * X := interval.upper _ hkFilter.2
      have hsumPiece := sum_typeIIComparisonPiece_eq frames hq (.polynomial P hP hlead)
        position output X first second twist (A + k) hXlo1 hXhi1 hXlo2 hXhi2
      simpa only [Int.cast_natCast, Nat.cast_add] using hsumPiece
    have hico_eq :
        (∑ n ∈ Finset.Ico A (A + L),
          windowTwistedSequence X (fun _ m =>
            Automata.automaticComparisonSequence frames hq (.polynomial P hP hlead) position output m)
            twist (first * n) *
          (starRingEnd ℂ) (windowTwistedSequence X (fun _ m =>
            Automata.automaticComparisonSequence frames hq (.polynomial P hP hlead) position output m)
            twist (second * n))) =
        ∑ k ∈ Finset.range L,
          windowTwistedSequence X (fun _ m =>
            Automata.automaticComparisonSequence frames hq (.polynomial P hP hlead) position output m)
            twist (first * (A + k)) *
          (starRingEnd ℂ) (windowTwistedSequence X (fun _ m =>
            Automata.automaticComparisonSequence frames hq (.polynomial P hP hlead) position output m)
            twist (second * (A + k))) := by
      rw [show Finset.Ico A (A + L) = Finset.Ico (0 + A) (L + A) by rw [zero_add, Nat.add_comm],
        ← Finset.sum_Ico_add]
      rw [Nat.Ico_zero_eq_range]
    rw [hico_eq, ← hpieces]
    rfl
  rw [htypeII_sum]
  have hmeanTrans :
      (∑ piece : Fin (s * s),
        windowSubstitutionMean
          (transportWindowSubstitution (setup.templates_indexII (finProdFinEquiv.symm piece).2).symm
            (subPair (finProdFinEquiv.symm piece).1 (finProdFinEquiv.symm piece).2))) =
      ∑ piece : Fin (s * s),
        windowSubstitutionMean
          (subPair (finProdFinEquiv.symm piece).1 (finProdFinEquiv.symm piece).2) := by
    apply Finset.sum_congr rfl
    intro piece _
    exact windowSubstitutionMean_transport
      (setup.templates_indexII (finProdFinEquiv.symm piece).2).symm
      (subPair (finProdFinEquiv.symm piece).1 (finProdFinEquiv.symm piece).2)
  rw [hmeanTrans, ← Finset.sum_sub_distrib]
  calc
    ‖∑ piece : Fin (s * s),
        (((Y : ℝ) : ℂ)⁻¹ * intervalSum (A : ℤ) L
            (typeIIComparisonPiece frames hq (.polynomial P hP hlead) position output
              (finProdFinEquiv.symm piece).1 (finProdFinEquiv.symm piece).2 first second twist) -
          windowSubstitutionMean
            (subPair (finProdFinEquiv.symm piece).1 (finProdFinEquiv.symm piece).2))‖
        ≤ ∑ piece : Fin (s * s),
            ‖((Y : ℝ) : ℂ)⁻¹ * intervalSum (A : ℤ) L
                (typeIIComparisonPiece frames hq (.polynomial P hP hlead) position output
                  (finProdFinEquiv.symm piece).1 (finProdFinEquiv.symm piece).2 first second twist) -
              windowSubstitutionMean
                (subPair (finProdFinEquiv.symm piece).1 (finProdFinEquiv.symm piece).2)‖ :=
            norm_sum_le _ _
    _ ≤ ∑ _piece : Fin (s * s), ((3 : ℝ) ^ setup.budgetII + 1) * N ^ (-1 : ℝ) :=
        Finset.sum_le_sum (fun piece _ =>
          herrPair (finProdFinEquiv.symm piece).1 (finProdFinEquiv.symm piece).2)
    _ = ((s : ℝ) * (s : ℝ) * ((3 : ℝ) ^ setup.budgetII + 1)) * N ^ (-1 : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
        ring
    _ ≤ params.constant * Real.rpow X (-params.errorPower) :=
        mul_le_mul hsumConst hN_inv (Real.rpow_nonneg hNpos.le _)
          (zero_le_one.trans params.constant_ge_one)

end
end GelfondSarnak.AutomataComparison
