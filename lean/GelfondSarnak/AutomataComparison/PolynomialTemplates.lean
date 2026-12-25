import GelfondSarnak.Automata.ProofInputs
import GelfondSarnak.Automata.AutomaticComparisonSequence
import GelfondSarnak.Automata.ComparisonCellFamily
import GelfondSarnak.Automata.UniformAutomaticSubstitution
import GelfondSarnak.Transfer.GlobalShape
import GelfondSarnak.Transfer.OuterParameterChoice
import GelfondSarnak.Transfer.PolynomialRowParameters
import GelfondSarnak.Transfer.PolynomialConcreteConfiguration
import GelfondSarnak.AutomataComparison.ComparisonExpansion
import GelfondSarnak.AutomataComparison.PolynomialFloors

/-!
# Concrete polynomial templates and uniform automatic-substitution budgets

For any base `q ≥ 2`, fixed nonlinear polynomial `P` (`2 ≤ P.natDegree`, `0 < P.leadingCoeff`),
nonempty injective position tuple `position : Fin s → ℕ`, and twist degree `1 ≤ twistDegree`,
this file constructs:

1. The single-base `GlobalData` (`comparisonGlobalData`) and vacuous independence witness;
2. The auxiliary row parameters and common outer exponents `(b, terminalII, epsilon)` via
   `exists_polynomial_two_branch_scales`;
3. Concrete one-group and two-group `LocalFixed` configurations (`polynomialConfiguration`)
   indexed by the selected reference position, assembling into `s + s` `WindowTemplate`s;
4. Uniform `WindowTransferParameters` and eventual `WindowSubstitution` builders for every
   Type-I (`Fin s`) and Type-II (`Fin s × Fin s`) telescoping piece. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace GelfondSarnak.AutomataComparison

noncomputable section
open Classical
open scoped BigOperators
open Polynomial Parameters Targets Filter TestGeometry Transfer PolynomialRows

/-- Single-base global data for the automatic comparison at base `q` with `s` positions. -/
def comparisonGlobalData (q : ℕ) (hq : 2 ≤ q) (s : ℕ) (hs : 1 ≤ s)
    (twistDegree : ℕ) (htwist : 1 ≤ twistDegree) : GlobalData where
  bases :=
    { count := 1
      count_pos := le_rfl
      base := fun _ => q
      base_ge_two := fun _ => hq
      distinct := fun a b _ => Subsingleton.elim a b }
  positionCount := fun _ => s
  positionCount_pos := fun _ => hs
  twistDegree := twistDegree
  twistDegree_pos := htwist

/-- In the single-base comparison geometry, multiplicative independence from all other
bases is vacuously true. -/
theorem comparisonGlobalData_indep (q : ℕ) (hq : 2 ≤ q) (s : ℕ) (hs : 1 ≤ s)
    (twistDegree : ℕ) (htwist : 1 ≤ twistDegree) (shape : LocalShape)
    (hbase : shape.baseCount = 1) (star : Fin shape.baseCount) :
    ∀ a : Fin shape.baseCount, a ≠ star →
      ¬ MultiplicativelyDependent (shape.base a) (shape.base star) := by
  intro a ha
  exact False.elim (ha (Fin.ext (by omega)))

/-- Canonical one-group Type-I `LocalShape` for polynomial inputs. -/
abbrev comparisonShapeI (q : ℕ) (hq : 2 ≤ q) (P : ℝ[X]) (hP : 2 ≤ P.natDegree)
    (s : ℕ) (hs : 1 ≤ s) (twistDegree : ℕ) (htwist : 1 ≤ twistDegree) : LocalShape :=
  globalLocalShape (comparisonGlobalData q hq s hs twistDegree htwist)
    P.natDegree 1 (by omega) (Or.inl rfl)

/-- Canonical two-group Type-II `LocalShape` for polynomial inputs. -/
abbrev comparisonShapeII (q : ℕ) (hq : 2 ≤ q) (P : ℝ[X]) (hP : 2 ≤ P.natDegree)
    (s : ℕ) (hs : 1 ≤ s) (twistDegree : ℕ) (htwist : 1 ≤ twistDegree) : LocalShape :=
  globalLocalShape (comparisonGlobalData q hq s hs twistDegree htwist)
    P.natDegree 2 (by omega) (Or.inr rfl)

/-- Canonical base index `0` for any `LocalShape`. -/
abbrev zeroBase (shape : LocalShape) : Fin shape.baseCount := ⟨0, shape.baseCount_pos⟩

/-- Every `LocalShape` with `baseCount = 1` has `zeroBase shape` as its unique base index. -/
theorem zeroBase_unique {shape : LocalShape} (h : shape.baseCount = 1)
    (a : Fin shape.baseCount) : a = zeroBase shape :=
  Fin.ext (by have := a.isLt; omega)

/-- Monotone widening of a verified `WindowSubstitution` to larger term caps,
larger coefficient/retained constants, and a smaller retained saving exponent. -/
def widenWindowSubstitution {q : ℕ} {input : AdmissibleInput}
    {positions : Finset ℕ} {twistDegree familyCount : ℕ}
    {template : WindowTemplate q input positions twistDegree}
    {X scalePower : ℝ} {groups first second : ℕ} {twist : Polynomial ℝ}
    {configuration : WindowConfiguration template X scalePower groups first second twist}
    {family : WindowCellFamily familyCount}
    {oldCap newCap : ℕ} {oldCoeff newCoeff oldSaving newSaving oldRetained newRetained : ℝ}
    (sub : WindowSubstitution configuration family oldCap oldCoeff oldSaving oldRetained)
    (hcap : oldCap ≤ newCap) (hcoeff : oldCoeff ≤ newCoeff)
    (hsaving : newSaving ≤ oldSaving) (hret : oldRetained ≤ newRetained)
    (hret0 : 0 ≤ oldRetained) :
    WindowSubstitution configuration family newCap newCoeff newSaving newRetained where
  termCount := sub.termCount
  termCount_le := sub.termCount_le.trans hcap
  assignment := sub.assignment
  coefficient := sub.coefficient
  coefficient_mass index := (sub.coefficient_mass index).trans hcoeff
  translated := sub.translated
  exact_expansion := sub.exact_expansion
  retained term := Automata.windowRetainedTest_mono_constants configuration.grid _
    hsaving hret hret0 (sub.retained term)

/-- Canonical identification of Type-I local labels with `Fin s` for `comparisonGlobalData`. -/
def comparisonTypeILabelEquiv (q : ℕ) (hq : 2 ≤ q) (s : ℕ) (hs : 1 ≤ s)
    (twistDegree : ℕ) (htwist : 1 ≤ twistDegree) (degree : ℕ) (hd : 1 ≤ degree) :
    LocalLabel (globalLocalShape (comparisonGlobalData q hq s hs twistDegree htwist)
      degree 1 hd (Or.inl rfl)) ≃ Fin s where
  toFun label := label.2.2
  invFun j := (⟨0, by change 0 < 1; omega⟩, ⟨⟨0, by change 0 < 1; omega⟩, j⟩)
  left_inv label := by
    rcases label with ⟨⟨g, hg⟩, ⟨⟨a, ha⟩, j⟩⟩
    change g < 1 at hg
    change a < 1 at ha
    obtain rfl : g = 0 := by omega
    obtain rfl : a = 0 := by omega
    rfl
  right_inv _ := rfl

/-- Canonical identification of Type-II local labels with `Fin 2 × Fin s` for
`comparisonGlobalData`. -/
def comparisonTypeIILabelEquiv (q : ℕ) (hq : 2 ≤ q) (s : ℕ) (hs : 1 ≤ s)
    (twistDegree : ℕ) (htwist : 1 ≤ twistDegree) (degree : ℕ) (hd : 1 ≤ degree) :
    LocalLabel (globalLocalShape (comparisonGlobalData q hq s hs twistDegree htwist)
      degree 2 hd (Or.inr rfl)) ≃ Fin 2 × Fin s where
  toFun label := (label.1, label.2.2)
  invFun p := (p.1, ⟨⟨0, by change 0 < 1; omega⟩, p.2⟩)
  left_inv label := by
    rcases label with ⟨g, ⟨⟨a, ha⟩, j⟩⟩
    change a < 1 at ha
    obtain rfl : a = 0 := by omega
    rfl
  right_inv _ := rfl

/-- Bundled fixed parameters, outer scales, `LocalFixed` configurations, and `WindowTemplate`s
for polynomial inputs before any growing scale `X` or automaton choice. -/
structure PolynomialTemplateSetup (q : ℕ) (hq : 2 ≤ q)
    (P : ℝ[X]) (hP : 2 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (s : ℕ) (hs : 1 ≤ s) (position : Fin s → ℕ) (hinj : Function.Injective position)
    (twistDegree : ℕ) (htwist : 1 ≤ twistDegree) where
  prime : ℕ
  prime_prime : prime.Prime
  prime_dvd : prime ∣ q
  cutoffI : ℕ
  budgetI : ℕ
  terminalI : ℝ
  cutoffI_ge : P.natDegree ≤ cutoffI
  constantI_le : modulusConstant 1 P.natDegree ≤ (weightC cutoffI : ℝ)
  rowOmegaI_le : rowOmega cutoffI ≤
    testOmega P.natDegree (primeProportion q prime)
      (baseSeparation (fun _ : Fin 1 => q) 0)
  budgetI_ge : cutoffI + 10 ≤ budgetI
  orderSumI_le :
    (∑ a : OriginalLabel (LocalLabel (globalLocalShape
      (comparisonGlobalData q hq s hs twistDegree htwist)
      P.natDegree 1 (by omega) (Or.inl rfl))) (Fin 1) cutoffI,
      originalOrder cutoffI a) ≤ budgetI
  terminalI_pos : 0 < terminalI
  terminalI_le_one : terminalI ≤ 1
  terminalI_bound : terminalI ≤ rowTau cutoffI
    (Fintype.card (OriginalLabel (LocalLabel (globalLocalShape
      (comparisonGlobalData q hq s hs twistDegree htwist)
      P.natDegree 1 (by omega) (Or.inl rfl))) (Fin 1) cutoffI)) /
    (10000 * budgetI * rowHeightExponent cutoffI budgetI)
  cutoffII : ℕ
  budgetII : ℕ
  initTerminalII : ℝ
  cutoffII_ge : P.natDegree ≤ cutoffII
  constantII_le : modulusConstant 1 P.natDegree ≤ (weightC cutoffII : ℝ)
  rowOmegaII_le : rowOmega cutoffII ≤
    testOmega P.natDegree (primeProportion q prime)
      (baseSeparation (fun _ : Fin 1 => q) 0)
  budgetII_ge : cutoffII + 10 ≤ budgetII
  orderSumII_le :
    (∑ a : OriginalLabel (LocalLabel (globalLocalShape
      (comparisonGlobalData q hq s hs twistDegree htwist)
      P.natDegree 2 (by omega) (Or.inr rfl))) (Fin 2) cutoffII,
      originalOrder cutoffII a) ≤ budgetII
  initTerminalII_pos : 0 < initTerminalII
  initTerminalII_le_one : initTerminalII ≤ 1
  initTerminalII_bound : initTerminalII ≤ rowTau cutoffII
    (Fintype.card (OriginalLabel (LocalLabel (globalLocalShape
      (comparisonGlobalData q hq s hs twistDegree htwist)
      P.natDegree 2 (by omega) (Or.inr rfl))) (Fin 2) cutoffII)) /
    (10000 * budgetII * rowHeightExponent cutoffII budgetII)
  cutoffPower : ℝ
  cutoffPower_pos : 0 < cutoffPower
  cutoffPower_le : cutoffPower ≤ 1 / 4
  terminalII : ℝ
  terminalII_pos : 0 < terminalII
  terminalII_le_init : terminalII ≤ initTerminalII
  terminalII_le_one : terminalII ≤ 1
  terminalII_bound : terminalII ≤ rowTau cutoffII
    (Fintype.card (OriginalLabel (LocalLabel (globalLocalShape
      (comparisonGlobalData q hq s hs twistDegree htwist)
      P.natDegree 2 (by omega) (Or.inr rfl))) (Fin 2) cutoffII)) /
    (10000 * budgetII * rowHeightExponent cutoffII budgetII)
  commonEpsilon : ℝ
  commonEpsilon_pos : 0 < commonEpsilon
  commonEpsilon_le_one : commonEpsilon ≤ 1
  commonEpsilon_le_half : commonEpsilon ≤ cutoffPower / 2
  stageI_bounds : ∀ stage : Fin (Fintype.card (OriginalLabel (LocalLabel (globalLocalShape
      (comparisonGlobalData q hq s hs twistDegree htwist)
      P.natDegree 1 (by omega) (Or.inl rfl))) (Fin 1) cutoffI) + 1),
    let z := rowZeta cutoffI budgetI (Fintype.card (OriginalLabel (LocalLabel (globalLocalShape
      (comparisonGlobalData q hq s hs twistDegree htwist)
      P.natDegree 1 (by omega) (Or.inl rfl))) (Fin 1) cutoffI)) terminalI stage.val
    0 < z ∧
    cutoffPower ≤ testAlpha P.natDegree (primeProportion q prime) * z /
      (10 ^ 6 * (P.natDegree : ℝ)) ∧
    commonEpsilon ≤ cutoffPower *
      testOmega P.natDegree (primeProportion q prime)
        (baseSeparation (fun _ : Fin 1 => q) 0) ^ 4 * z / 1000
  stageII_bounds : ∀ stage : Fin (Fintype.card (OriginalLabel (LocalLabel (globalLocalShape
      (comparisonGlobalData q hq s hs twistDegree htwist)
      P.natDegree 2 (by omega) (Or.inr rfl))) (Fin 2) cutoffII) + 1),
    let z := rowZeta cutoffII budgetII (Fintype.card (OriginalLabel (LocalLabel (globalLocalShape
      (comparisonGlobalData q hq s hs twistDegree htwist)
      P.natDegree 2 (by omega) (Or.inr rfl))) (Fin 2) cutoffII)) terminalII stage.val
    0 < z ∧
    z ≤ cutoffPower / (20000 * modulusConstant 1 P.natDegree) ∧
    commonEpsilon ≤ cutoffPower *
      testOmega P.natDegree (primeProportion q prime)
        (baseSeparation (fun _ : Fin 1 => q) 0) ^ 4 * z / 1000
  lengthI : Fin s → ℝ
  lengthI_pos : ∀ sel, 0 < lengthI sel
  hlengthI : ∀ (sel : Fin s)
      (a : Fin (comparisonShapeI q hq P hP s hs twistDegree htwist).baseCount),
    bottomExponent (zeroBase _) P.natDegree
      (testRho P.natDegree (primeProportion q prime))
      (testAlpha P.natDegree (primeProportion q prime))
      (polynomialBeta (comparisonShapeI q hq P hP s hs twistDegree htwist)) a + 1 < lengthI sel
  factsI : ∀ sel : Fin s,
    PolynomialConfigurationFacts
      (comparisonShapeI q hq P hP s hs twistDegree htwist)
      (zeroBase _) sel cutoffI prime (lengthI sel)
      (polynomialConfiguration
        (comparisonShapeI q hq P hP s hs twistDegree htwist)
        (zeroBase _) sel hP cutoffI cutoffI_ge
        (fun a ha => False.elim (ha (zeroBase_unique rfl a)))
        prime_prime prime_dvd (lengthI sel) (hlengthI sel))
  windowI_margin : ∀ (sel : Fin s) (stage : Fin (Fintype.card (OriginalLabel (LocalLabel
      (comparisonShapeI q hq P hP s hs twistDegree htwist)) (Fin 1) cutoffI) + 1)),
    polynomialStageTruncationExponent P.natDegree 0 (2 / cutoffPower) <
      rowZeta cutoffI budgetI (Fintype.card (OriginalLabel (LocalLabel
        (comparisonShapeI q hq P hP s hs twistDegree htwist)) (Fin 1) cutoffI)) terminalI stage.val *
      (polynomialConfiguration
        (comparisonShapeI q hq P hP s hs twistDegree htwist)
        (zeroBase _) sel hP cutoffI cutoffI_ge
        (fun a ha => False.elim (ha (zeroBase_unique rfl a)))
        prime_prime prime_dvd (lengthI sel) (hlengthI sel)).windowLength
  lengthII : Fin s → ℝ
  lengthII_pos : ∀ sel, 0 < lengthII sel
  hlengthII : ∀ (sel : Fin s)
      (a : Fin (comparisonShapeII q hq P hP s hs twistDegree htwist).baseCount),
    bottomExponent (zeroBase _) P.natDegree
      (testRho P.natDegree (primeProportion q prime))
      (testAlpha P.natDegree (primeProportion q prime))
      (polynomialBeta (comparisonShapeII q hq P hP s hs twistDegree htwist)) a + 1 < lengthII sel
  factsII : ∀ sel : Fin s,
    PolynomialConfigurationFacts
      (comparisonShapeII q hq P hP s hs twistDegree htwist)
      (zeroBase _) sel cutoffII prime (lengthII sel)
      (polynomialConfiguration
        (comparisonShapeII q hq P hP s hs twistDegree htwist)
        (zeroBase _) sel hP cutoffII cutoffII_ge
        (fun a ha => False.elim (ha (zeroBase_unique rfl a)))
        prime_prime prime_dvd (lengthII sel) (hlengthII sel))
  windowII_margin : ∀ (sel : Fin s) (stage : Fin (Fintype.card (OriginalLabel (LocalLabel
      (comparisonShapeII q hq P hP s hs twistDegree htwist)) (Fin 2) cutoffII) + 1)),
    polynomialStageTruncationExponent P.natDegree 0 (2 / cutoffPower) <
      rowZeta cutoffII budgetII (Fintype.card (OriginalLabel (LocalLabel
        (comparisonShapeII q hq P hP s hs twistDegree htwist)) (Fin 2) cutoffII)) terminalII stage.val *
      (polynomialConfiguration
        (comparisonShapeII q hq P hP s hs twistDegree htwist)
        (zeroBase _) sel hP cutoffII cutoffII_ge
        (fun a ha => False.elim (ha (zeroBase_unique rfl a)))
        prime_prime prime_dvd (lengthII sel) (hlengthII sel)).windowLength

/-- Extract the concrete Type-I `LocalFixed` for selected position `sel : Fin s`. -/
def PolynomialTemplateSetup.fixedI {q : ℕ} {hq : 2 ≤ q}
    {P : ℝ[X]} {hP : 2 ≤ P.natDegree} {hlead : 0 < P.leadingCoeff}
    {s : ℕ} {hs : 1 ≤ s} {position : Fin s → ℕ} {hinj : Function.Injective position}
    {twistDegree : ℕ} {htwist : 1 ≤ twistDegree}
    (setup : PolynomialTemplateSetup q hq P hP hlead s hs position hinj twistDegree htwist)
    (sel : Fin s) :
    LocalFixed (comparisonShapeI q hq P hP s hs twistDegree htwist) :=
  polynomialConfiguration
    (comparisonShapeI q hq P hP s hs twistDegree htwist)
    (zeroBase _) sel hP setup.cutoffI setup.cutoffI_ge
    (fun a ha => False.elim (ha (zeroBase_unique rfl a)))
    setup.prime_prime setup.prime_dvd (setup.lengthI sel) (setup.hlengthI sel)

/-- Extract the concrete Type-II `LocalFixed` for selected position `sel : Fin s`. -/
def PolynomialTemplateSetup.fixedII {q : ℕ} {hq : 2 ≤ q}
    {P : ℝ[X]} {hP : 2 ≤ P.natDegree} {hlead : 0 < P.leadingCoeff}
    {s : ℕ} {hs : 1 ≤ s} {position : Fin s → ℕ} {hinj : Function.Injective position}
    {twistDegree : ℕ} {htwist : 1 ≤ twistDegree}
    (setup : PolynomialTemplateSetup q hq P hP hlead s hs position hinj twistDegree htwist)
    (sel : Fin s) :
    LocalFixed (comparisonShapeII q hq P hP s hs twistDegree htwist) :=
  polynomialConfiguration
    (comparisonShapeII q hq P hP s hs twistDegree htwist)
    (zeroBase _) sel hP setup.cutoffII setup.cutoffII_ge
    (fun a ha => False.elim (ha (zeroBase_unique rfl a)))
    setup.prime_prime setup.prime_dvd (setup.lengthII sel) (setup.hlengthII sel)

/-- Type-I `WindowTemplate` indexed by `sel : Fin s`. -/
def PolynomialTemplateSetup.templateI {q : ℕ} {hq : 2 ≤ q}
    {P : ℝ[X]} {hP : 2 ≤ P.natDegree} {hlead : 0 < P.leadingCoeff}
    {s : ℕ} {hs : 1 ≤ s} {position : Fin s → ℕ} {hinj : Function.Injective position}
    {twistDegree : ℕ} {htwist : 1 ≤ twistDegree}
    (setup : PolynomialTemplateSetup q hq P hP hlead s hs position hinj twistDegree htwist)
    (sel : Fin s) :
    WindowTemplate q (.polynomial P hP hlead) (Finset.univ.image position) twistDegree where
  shape := globalLocalShape (comparisonGlobalData q hq s hs twistDegree htwist)
    P.natDegree 1 (by omega) (Or.inl rfl)
  one_base := rfl
  base_eq _ := rfl
  twistDegree_eq := rfl
  fixed := setup.fixedI sel
  position _ j := position j
  position_injective _ := hinj
  position_image _ := rfl
  powerOrder _ := 0
  input_order := rfl

/-- Type-II `WindowTemplate` indexed by `sel₂ : Fin s`. -/
def PolynomialTemplateSetup.templateII {q : ℕ} {hq : 2 ≤ q}
    {P : ℝ[X]} {hP : 2 ≤ P.natDegree} {hlead : 0 < P.leadingCoeff}
    {s : ℕ} {hs : 1 ≤ s} {position : Fin s → ℕ} {hinj : Function.Injective position}
    {twistDegree : ℕ} {htwist : 1 ≤ twistDegree}
    (setup : PolynomialTemplateSetup q hq P hP hlead s hs position hinj twistDegree htwist)
    (sel₂ : Fin s) :
    WindowTemplate q (.polynomial P hP hlead) (Finset.univ.image position) twistDegree where
  shape := globalLocalShape (comparisonGlobalData q hq s hs twistDegree htwist)
    P.natDegree 2 (by omega) (Or.inr rfl)
  one_base := rfl
  base_eq _ := rfl
  twistDegree_eq := rfl
  fixed := setup.fixedII sel₂
  position _ j := position j
  position_injective _ := hinj
  position_image _ := rfl
  powerOrder _ := 0
  input_order := rfl

/-- Combined `s + s` family of polynomial Type-I (`inl`) and Type-II (`inr`) templates. -/
def PolynomialTemplateSetup.templates {q : ℕ} {hq : 2 ≤ q}
    {P : ℝ[X]} {hP : 2 ≤ P.natDegree} {hlead : 0 < P.leadingCoeff}
    {s : ℕ} {hs : 1 ≤ s} {position : Fin s → ℕ} {hinj : Function.Injective position}
    {twistDegree : ℕ} {htwist : 1 ≤ twistDegree}
    (setup : PolynomialTemplateSetup q hq P hP hlead s hs position hinj twistDegree htwist) :
    Fin (s + s) → WindowTemplate q (.polynomial P hP hlead) (Finset.univ.image position) twistDegree :=
  Fin.addCases setup.templateI setup.templateII

/-- Index of `templateI sel` inside `setup.templates`. -/
def PolynomialTemplateSetup.indexI {s : ℕ} (sel : Fin s) : Fin (s + s) :=
  Fin.castAdd s sel

/-- Index of `templateII sel₂` inside `setup.templates`. -/
def PolynomialTemplateSetup.indexII {s : ℕ} (sel₂ : Fin s) : Fin (s + s) :=
  Fin.natAdd s sel₂

@[simp] theorem PolynomialTemplateSetup.templates_indexI {q : ℕ} {hq : 2 ≤ q}
    {P : ℝ[X]} {hP : 2 ≤ P.natDegree} {hlead : 0 < P.leadingCoeff}
    {s : ℕ} {hs : 1 ≤ s} {position : Fin s → ℕ} {hinj : Function.Injective position}
    {twistDegree : ℕ} {htwist : 1 ≤ twistDegree}
    (setup : PolynomialTemplateSetup q hq P hP hlead s hs position hinj twistDegree htwist)
    (sel : Fin s) :
    setup.templates (PolynomialTemplateSetup.indexI sel) = setup.templateI sel := by
  simp [PolynomialTemplateSetup.templates, PolynomialTemplateSetup.indexI]

@[simp] theorem PolynomialTemplateSetup.templates_indexII {q : ℕ} {hq : 2 ≤ q}
    {P : ℝ[X]} {hP : 2 ≤ P.natDegree} {hlead : 0 < P.leadingCoeff}
    {s : ℕ} {hs : 1 ≤ s} {position : Fin s → ℕ} {hinj : Function.Injective position}
    {twistDegree : ℕ} {htwist : 1 ≤ twistDegree}
    (setup : PolynomialTemplateSetup q hq P hP hlead s hs position hinj twistDegree htwist)
    (sel₂ : Fin s) :
    setup.templates (PolynomialTemplateSetup.indexII sel₂) = setup.templateII sel₂ := by
  unfold PolynomialTemplateSetup.templates PolynomialTemplateSetup.indexII
  rw [Fin.addCases_right]

/-- Common positive `scalePower` valid across all Type-I and Type-II row stages. -/
def PolynomialTemplateSetup.scalePower {q : ℕ} {hq : 2 ≤ q}
    {P : ℝ[X]} {hP : 2 ≤ P.natDegree} {hlead : 0 < P.leadingCoeff}
    {s : ℕ} {hs : 1 ≤ s} {position : Fin s → ℕ} {hinj : Function.Injective position}
    {twistDegree : ℕ} {htwist : 1 ≤ twistDegree}
    (setup : PolynomialTemplateSetup q hq P hP hlead s hs position hinj twistDegree htwist) : ℝ :=
  min
    (finiteStageGain fun stage : Fin (Fintype.card (OriginalLabel (LocalLabel
        (comparisonShapeI q hq P hP s hs twistDegree htwist)) (Fin 1) setup.cutoffI) + 1) =>
      (setup.cutoffPower / 2) *
        rowZeta setup.cutoffI setup.budgetI
          (Fintype.card (OriginalLabel (LocalLabel
            (comparisonShapeI q hq P hP s hs twistDegree htwist)) (Fin 1) setup.cutoffI))
          setup.terminalI stage.val)
    (finiteStageGain fun stage : Fin (Fintype.card (OriginalLabel (LocalLabel
        (comparisonShapeII q hq P hP s hs twistDegree htwist)) (Fin 2) setup.cutoffII) + 1) =>
      (setup.cutoffPower / 2) *
        rowZeta setup.cutoffII setup.budgetII
          (Fintype.card (OriginalLabel (LocalLabel
            (comparisonShapeII q hq P hP s hs twistDegree htwist)) (Fin 2) setup.cutoffII))
          setup.terminalII stage.val)

theorem PolynomialTemplateSetup.scalePower_pos {q : ℕ} {hq : 2 ≤ q}
    {P : ℝ[X]} {hP : 2 ≤ P.natDegree} {hlead : 0 < P.leadingCoeff}
    {s : ℕ} {hs : 1 ≤ s} {position : Fin s → ℕ} {hinj : Function.Injective position}
    {twistDegree : ℕ} {htwist : 1 ≤ twistDegree}
    (setup : PolynomialTemplateSetup q hq P hP hlead s hs position hinj twistDegree htwist) :
    0 < setup.scalePower := by
  apply lt_min
  · apply finiteStageGain_pos
    intro stage
    exact mul_pos (div_pos setup.cutoffPower_pos (by norm_num)) (setup.stageI_bounds stage).1
  · apply finiteStageGain_pos
    intro stage
    exact mul_pos (div_pos setup.cutoffPower_pos (by norm_num)) (setup.stageII_bounds stage).1

theorem PolynomialTemplateSetup.scalePower_le_I {q : ℕ} {hq : 2 ≤ q}
    {P : ℝ[X]} {hP : 2 ≤ P.natDegree} {hlead : 0 < P.leadingCoeff}
    {s : ℕ} {hs : 1 ≤ s} {position : Fin s → ℕ} {hinj : Function.Injective position}
    {twistDegree : ℕ} {htwist : 1 ≤ twistDegree}
    (setup : PolynomialTemplateSetup q hq P hP hlead s hs position hinj twistDegree htwist)
    (stage : Fin (Fintype.card (OriginalLabel (LocalLabel
      (comparisonShapeI q hq P hP s hs twistDegree htwist)) (Fin 1) setup.cutoffI) + 1)) :
    setup.scalePower ≤ (setup.cutoffPower / 2) *
      rowZeta setup.cutoffI setup.budgetI
        (Fintype.card (OriginalLabel (LocalLabel
          (comparisonShapeI q hq P hP s hs twistDegree htwist)) (Fin 1) setup.cutoffI))
        setup.terminalI stage.val :=
  (min_le_left _ _).trans (finiteStageGain_le _ stage)

theorem PolynomialTemplateSetup.scalePower_le_II {q : ℕ} {hq : 2 ≤ q}
    {P : ℝ[X]} {hP : 2 ≤ P.natDegree} {hlead : 0 < P.leadingCoeff}
    {s : ℕ} {hs : 1 ≤ s} {position : Fin s → ℕ} {hinj : Function.Injective position}
    {twistDegree : ℕ} {htwist : 1 ≤ twistDegree}
    (setup : PolynomialTemplateSetup q hq P hP hlead s hs position hinj twistDegree htwist)
    (stage : Fin (Fintype.card (OriginalLabel (LocalLabel
      (comparisonShapeII q hq P hP s hs twistDegree htwist)) (Fin 2) setup.cutoffII) + 1)) :
    setup.scalePower ≤ (setup.cutoffPower / 2) *
      rowZeta setup.cutoffII setup.budgetII
        (Fintype.card (OriginalLabel (LocalLabel
          (comparisonShapeII q hq P hP s hs twistDegree htwist)) (Fin 2) setup.cutoffII))
        setup.terminalII stage.val :=
  (min_le_right _ _).trans (finiteStageGain_le _ stage)

/-- Paper: b:mb-parameters, b:sp-rows, b:sp-avoid. Every admissible nonlinear
polynomial configuration has a concrete `PolynomialTemplateSetup`, constructed prior
to any scale, interval, or automaton choice. -/
theorem exists_polynomialTemplateSetup (q : ℕ) (hq : 2 ≤ q)
    (P : ℝ[X]) (hP : 2 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (s : ℕ) (hs : 1 ≤ s) (position : Fin s → ℕ) (hinj : Function.Injective position)
    (twistDegree : ℕ) (htwist : 1 ≤ twistDegree) :
    Nonempty (PolynomialTemplateSetup q hq P hP hlead s hs position hinj twistDegree htwist) := by
  let p := Nat.minFac q
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpdvd : p ∣ q := Nat.minFac_dvd q
  let data := comparisonGlobalData q hq s hs twistDegree htwist
  let shapeI := comparisonShapeI q hq P hP s hs twistDegree htwist
  let shapeII := comparisonShapeII q hq P hP s hs twistDegree htwist
  have hindepI : ∀ a : Fin shapeI.baseCount, a ≠ zeroBase shapeI →
      ¬ MultiplicativelyDependent (shapeI.base a) (shapeI.base (zeroBase shapeI)) :=
    fun a ha => False.elim (ha (zeroBase_unique rfl a))
  have hindepII : ∀ a : Fin shapeII.baseCount, a ≠ zeroBase shapeII →
      ¬ MultiplicativelyDependent (shapeII.base a) (shapeII.base (zeroBase shapeII)) :=
    fun a ha => False.elim (ha (zeroBase_unique rfl a))
  obtain ⟨cutoffI, budgetI, terminalI, hcutoffI, hCI, homegaI, hBI, hcountI,
    htIpos, htIone, htIbound⟩ :=
    exists_polynomial_row_parameters shapeI (zeroBase shapeI) hP hindepI hp hpdvd
  obtain ⟨cutoffII, budgetII, initTerminalII, hcutoffII, hCII, homegaII, hBII, hcountII,
    htIIpos, htIIone, htIIbound⟩ :=
    exists_polynomial_row_parameters shapeII (zeroBase shapeII) hP hindepII hp hpdvd
  let stagesI := Fintype.card (OriginalLabel (LocalLabel shapeI) (Fin shapeI.groups) cutoffI)
  let stagesII := Fintype.card (OriginalLabel (LocalLabel shapeII) (Fin shapeII.groups) cutoffII)
  let lambda := primeProportion q p
  let sep := baseSeparation (fun _ : Fin 1 => q) 0
  let alpha := testAlpha P.natDegree lambda
  let omega := testOmega P.natDegree lambda sep
  let C1 := modulusConstant 1 P.natDegree
  have hlambda : 0 < lambda := primeProportion_pos hq hp hpdvd
  have hlambda1 : lambda ≤ 1 := (primeProportion_bounds hq p).2
  have hsep : 0 < sep := baseSeparation_pos (fun _ : Fin 1 => q) (fun _ => hq) 0
    (fun a ha => False.elim (ha (Subsingleton.elim a 0)))
  have halpha : 0 < alpha := (testAlpha_bounds hP hlambda hlambda1).1
  have homega : 0 < omega := (testOmega_bounds hP hlambda hlambda1 hsep).1
  have hC1 : 0 < C1 := by
    have hlo := modulusConstant_lower 1 hP
    have hdeg := degreeConstant_ge_one hP
    dsimp only [C1]
    linarith
  obtain ⟨b, terminalII, epsilon, hb, hbSmall, _htermEq, htIInew_pos, htIInew_le,
    heps_pos, heps_one, heps_half, hstagesI, hstagesII⟩ :=
    exists_polynomial_two_branch_scales P.natDegree cutoffI budgetI stagesI
      cutoffII budgetII stagesII (by omega) hcutoffI hcutoffII
      halpha homega hC1 htIpos htIIpos
  let zetaI : Fin (stagesI + 1) → ℝ := fun stage => rowZeta cutoffI budgetI stagesI terminalI stage.val
  let zetaII : Fin (stagesII + 1) → ℝ := fun stage => rowZeta cutoffII budgetII stagesII terminalII stage.val
  have hkappa : 0 ≤ 2 / b := by positivity
  have hI_all : ∀ sel : Fin s, ∃ length : ℝ, 0 < length ∧
      ∃ hlen : ∀ a, bottomExponent (zeroBase shapeI) P.natDegree (testRho P.natDegree lambda) alpha
        (polynomialBeta shapeI) a + 1 < length,
      let fixed := polynomialConfiguration shapeI (zeroBase shapeI) sel hP cutoffI hcutoffI hindepI hp hpdvd length hlen
      PolynomialConfigurationFacts shapeI (zeroBase shapeI) sel cutoffI p length fixed ∧
      ∀ stage, polynomialStageTruncationExponent P.natDegree 0 (2 / b) <
        zetaI stage * fixed.windowLength :=
    fun sel => exists_polynomial_concrete_configuration shapeI (zeroBase shapeI) sel hP cutoffI hcutoffI
      hindepI hp hpdvd 0 (2 / b) le_rfl hkappa zetaI (fun stage => (hstagesI stage).1)
  have hII_all : ∀ sel : Fin s, ∃ length : ℝ, 0 < length ∧
      ∃ hlen : ∀ a, bottomExponent (zeroBase shapeII) P.natDegree (testRho P.natDegree lambda) alpha
        (polynomialBeta shapeII) a + 1 < length,
      let fixed := polynomialConfiguration shapeII (zeroBase shapeII) sel hP cutoffII hcutoffII hindepII hp hpdvd length hlen
      PolynomialConfigurationFacts shapeII (zeroBase shapeII) sel cutoffII p length fixed ∧
      ∀ stage, polynomialStageTruncationExponent P.natDegree 0 (2 / b) <
        zetaII stage * fixed.windowLength :=
    fun sel => exists_polynomial_concrete_configuration shapeII (zeroBase shapeII) sel hP cutoffII hcutoffII
      hindepII hp hpdvd 0 (2 / b) le_rfl hkappa zetaII (fun stage => (hstagesII stage).1)
  choose lengthI hlenI_pos hlenI factsI hwinI using hI_all
  choose lengthII hlenII_pos hlenII factsII hwinII using hII_all
  refine ⟨{
    prime := p
    prime_prime := hp
    prime_dvd := hpdvd
    cutoffI := cutoffI
    budgetI := budgetI
    terminalI := terminalI
    cutoffI_ge := hcutoffI
    constantI_le := hCI
    rowOmegaI_le := homegaI
    budgetI_ge := hBI
    orderSumI_le := hcountI
    terminalI_pos := htIpos
    terminalI_le_one := htIone
    terminalI_bound := htIbound
    cutoffII := cutoffII
    budgetII := budgetII
    initTerminalII := initTerminalII
    cutoffII_ge := hcutoffII
    constantII_le := hCII
    rowOmegaII_le := homegaII
    budgetII_ge := hBII
    orderSumII_le := hcountII
    initTerminalII_pos := htIIpos
    initTerminalII_le_one := htIIone
    initTerminalII_bound := htIIbound
    cutoffPower := b
    cutoffPower_pos := hb
    cutoffPower_le := hbSmall
    terminalII := terminalII
    terminalII_pos := htIInew_pos
    terminalII_le_init := htIInew_le
    terminalII_le_one := htIInew_le.trans htIIone
    terminalII_bound := htIInew_le.trans htIIbound
    commonEpsilon := epsilon
    commonEpsilon_pos := heps_pos
    commonEpsilon_le_one := heps_one
    commonEpsilon_le_half := heps_half
    stageI_bounds := hstagesI
    stageII_bounds := hstagesII
    lengthI := lengthI
    lengthI_pos := hlenI_pos
    hlengthI := hlenI
    factsI := fun sel => factsI sel
    windowI_margin := fun sel stage => hwinI sel stage
    lengthII := lengthII
    lengthII_pos := hlenII_pos
    hlengthII := hlenII
    factsII := fun sel => factsII sel
    windowII_margin := fun sel stage => hwinII sel stage
  }⟩

/-- Uniform `WindowTransferParameters` and local `WindowSubstitution` constructors
for every Type-I (`Fin s`) and Type-II (`Fin s × Fin s`) polynomial piece at one
common `atTop` threshold on the local scale `N`. -/
theorem exists_polynomialComparison_uniform_substitutions
    {q : ℕ} {hq : 2 ≤ q}
    {P : ℝ[X]} {hP : 2 ≤ P.natDegree} {hlead : 0 < P.leadingCoeff}
    {s : ℕ} {hs : 1 ≤ s} {position : Fin s → ℕ} {hinj : Function.Injective position}
    {twistDegree : ℕ} {htwist : 1 ≤ twistDegree}
    (setup : PolynomialTemplateSetup q hq P hP hlead s hs position hinj twistDegree htwist)
    {S : Fin s → Type*} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
    {M : ∀ j, Automata.Automaton q (S j)} (frames : ∀ j, Automata.ResetFrame (M j))
    (output : ∀ j, S j → ℂ) (houtput : ∀ j state, ‖output j state‖ ≤ 1)
    (hzero : ∀ j state, output j ((M j).step ⟨0, by omega⟩ state) = output j state) :
    ∃ (parameters : WindowTransferParameters) (localThreshold : ℝ),
      parameters.cutoffPower = setup.cutoffPower ∧
      parameters.scalePower = setup.scalePower ∧
      parameters.errorPower = setup.scalePower ∧
      ((s : ℝ) * (s : ℝ) + (s : ℝ)) * ((3 : ℝ) ^ max setup.budgetI setup.budgetII + 1) ≤
        parameters.constant ∧
      (s + s * s) ≤ parameters.configurationCap ∧
      2 ≤ localThreshold ∧
      (∀ (sel : Fin s) (N : ℝ), localThreshold ≤ N →
        ∀ (X scalePower : ℝ) (first second : ℕ) (twist : ℝ[X])
          (configuration : WindowConfiguration (setup.templateI sel) X scalePower 1 first second twist),
          configuration.scale = N → Automata.originalAutomaticFloorBounds configuration →
          ∃ sub : WindowSubstitution configuration (Automata.comparisonCellFamily frames hq)
              parameters.termCap parameters.constant parameters.retainedPower parameters.constant,
            sub.translated = fun index x t =>
              Automata.automaticLocalProduct frames hq
                (uniformOutputMap output) (uniformOutputTest output)
                (fun label => label.2.2)
                (fun label => comparisonRowKindAt sel label.2.2)
                (fun _ => 0)
                (configuration.data.datum index) x.val t.val) ∧
      (∀ (sel₁ sel₂ : Fin s) (N : ℝ), localThreshold ≤ N →
        ∀ (X scalePower : ℝ) (first second : ℕ) (twist : ℝ[X])
          (configuration : WindowConfiguration (setup.templateII sel₂) X scalePower 2 first second twist),
          configuration.scale = N → Automata.originalAutomaticFloorBounds configuration →
          ∃ sub : WindowSubstitution configuration (Automata.comparisonCellFamily frames hq)
              parameters.termCap parameters.constant parameters.retainedPower parameters.constant,
            sub.translated = fun index x t =>
              Automata.automaticLocalProduct frames hq
                (uniformOutputMap output) (uniformOutputTest output)
                (fun label => label.2.2)
                (fun label => if label.1.val = 0
                  then comparisonRowKindAt sel₁ label.2.2
                  else comparisonRowKindAt sel₂ label.2.2)
                (fun label => label.1.val)
                (configuration.data.datum index) x.val t.val) := by
  have hkindI (sel : Fin s) :
      comparisonRowKindAt sel (setup.templateI sel).fixed.reference.2.2 = .balanced := by
    have href : (setup.templateI sel).fixed.reference =
        polynomialReference (setup.templateI sel).shape (zeroBase _) sel :=
      (setup.factsI sel).reference_eq
    change comparisonRowKindAt sel ((setup.templateI sel).fixed.reference).2.2 = .balanced
    rw [href]
    exact comparisonRowKindAt_self sel
  have hkindII (sel₁ sel₂ : Fin s) :
      (if (setup.templateII sel₂).fixed.reference.1.val = 0
        then comparisonRowKindAt sel₁ (setup.templateII sel₂).fixed.reference.2.2
        else comparisonRowKindAt sel₂ (setup.templateII sel₂).fixed.reference.2.2) = .balanced := by
    have href : (setup.templateII sel₂).fixed.reference =
        polynomialReference (setup.templateII sel₂).shape (zeroBase _) sel₂ :=
      (setup.factsII sel₂).reference_eq
    rw [href]
    change (if (⟨(setup.templateII sel₂).shape.groups - 1, _⟩ :
        Fin (setup.templateII sel₂).shape.groups).val = 0
      then comparisonRowKindAt sel₁ sel₂
      else comparisonRowKindAt sel₂ sel₂) = .balanced
    have hgroups : (setup.templateII sel₂).shape.groups = 2 := rfl
    simp [hgroups, comparisonRowKindAt_self]
  have hautoI (sel : Fin s) :=
    Automata.exists_eventual_automaticWindowSubstitution frames hq
      (uniformOutputMap output) (uniformOutputTest output)
      (norm_uniformOutputTest_le_one output houtput)
      (uniformOutputMap_zero_invariant hq output hzero)
      (setup.templateI sel)
      (fun label => label.2.2)
      (fun label => comparisonRowKindAt sel label.2.2)
      (fun _ => 0)
      (hkindI sel)
  have hautoII (p : Fin s × Fin s) :=
    Automata.exists_eventual_automaticWindowSubstitution frames hq
      (uniformOutputMap output) (uniformOutputTest output)
      (norm_uniformOutputTest_le_one output houtput)
      (uniformOutputMap_zero_invariant hq output hzero)
      (setup.templateII p.2)
      (fun label => label.2.2)
      (fun label => if label.1.val = 0
        then comparisonRowKindAt p.1 label.2.2
        else comparisonRowKindAt p.2 label.2.2)
      (fun label => label.1.val)
      (hkindII p.1 p.2)
  choose savingI constI capI hsavingI hconstI heventI using hautoI
  choose savingII constII capII hsavingII hconstII heventII using hautoII
  obtain ⟨threshI, hthreshI⟩ := eventually_atTop.mp (eventually_all.mpr heventI)
  obtain ⟨threshII, hthreshII⟩ := eventually_atTop.mp (eventually_all.mpr heventII)
  let retainedPower : ℝ := min (finiteStageGain savingI) (finiteStageGain savingII)
  have hretPower : 0 < retainedPower := lt_min
    (finiteStageGain_pos savingI hsavingI) (finiteStageGain_pos savingII hsavingII)
  let errorConst : ℝ :=
    ((s : ℝ) * (s : ℝ) + (s : ℝ)) * ((3 : ℝ) ^ max setup.budgetI setup.budgetII + 1)
  let maxConstI : ℝ := ∑ sel : Fin s, constI sel
  let maxConstII : ℝ := ∑ p : Fin s × Fin s, constII p
  let maxCapI : ℕ := ∑ sel : Fin s, capI sel
  let maxCapII : ℕ := ∑ p : Fin s × Fin s, capII p
  let constant : ℝ := max 1 (max errorConst (max maxConstI maxConstII))
  let termCap : ℕ := max maxCapI maxCapII
  let localThreshold : ℝ := max 2 (max threshI threshII)
  let parameters : WindowTransferParameters :=
    { cutoffPower := setup.cutoffPower
      cutoffPower_pos := setup.cutoffPower_pos
      cutoffPower_le := setup.cutoffPower_le
      scalePower := setup.scalePower
      scalePower_pos := setup.scalePower_pos
      errorPower := setup.scalePower
      errorPower_pos := setup.scalePower_pos
      retainedPower := retainedPower
      retainedPower_pos := hretPower
      constant := constant
      constant_ge_one := le_max_left _ _
      configurationCap := s + s * s
      termCap := termCap
      threshold := 3
      threshold_ge_three := le_rfl }
  refine ⟨parameters, localThreshold, rfl, rfl, rfl, ?_, le_rfl, le_max_left _ _, ?_, ?_⟩
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · intro sel N hN X scalePower first second twist configuration hscale hfloor
    have hNI : threshI ≤ N := (le_max_left _ _).trans ((le_max_right 2 _).trans hN)
    obtain ⟨sub, hsub⟩ := hthreshI N hNI sel X scalePower 1 first second twist configuration hscale hfloor
    have hcapLe : capI sel ≤ parameters.termCap := by
      apply Nat.le_trans _ (le_max_left _ _)
      exact Finset.single_le_sum (f := capI) (fun _ _ => Nat.zero_le _) (Finset.mem_univ sel)
    have hconstLe : constI sel ≤ parameters.constant := by
      apply le_trans _ ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      exact Finset.single_le_sum (fun i _ => (hconstI i).le) (Finset.mem_univ sel)
    have hsavLe : parameters.retainedPower ≤ savingI sel :=
      (min_le_left _ _).trans (finiteStageGain_le savingI sel)
    exact ⟨widenWindowSubstitution sub hcapLe hconstLe hsavLe hconstLe (hconstI sel).le, hsub⟩
  · intro sel₁ sel₂ N hN X scalePower first second twist configuration hscale hfloor
    have hNII : threshII ≤ N := (le_max_right _ _).trans ((le_max_right 2 _).trans hN)
    obtain ⟨sub, hsub⟩ := hthreshII N hNII (sel₁, sel₂) X scalePower 2 first second twist
      configuration hscale hfloor
    have hcapLe : capII (sel₁, sel₂) ≤ parameters.termCap := by
      apply Nat.le_trans _ (le_max_right _ _)
      exact Finset.single_le_sum (f := capII) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (sel₁, sel₂))
    have hconstLe : constII (sel₁, sel₂) ≤ parameters.constant := by
      apply le_trans _ ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      exact Finset.single_le_sum (fun i _ => (hconstII i).le) (Finset.mem_univ (sel₁, sel₂))
    have hsavLe : parameters.retainedPower ≤ savingII (sel₁, sel₂) :=
      (min_le_right _ _).trans (finiteStageGain_le savingII (sel₁, sel₂))
    exact ⟨widenWindowSubstitution sub hcapLe hconstLe hsavLe hconstLe (hconstII _).le, hsub⟩

end
end GelfondSarnak.AutomataComparison
