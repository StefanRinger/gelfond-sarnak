import GelfondSarnak.Targets.GlobalForInputs
import GelfondSarnak.Arithmetic.WeightProgressions
import GelfondSarnak.Local.OriginalLowerPopulation
import GelfondSarnak.Local.OriginalUpperModel
import GelfondSarnak.Local.HistorySigns
import GelfondSarnak.Local.AffineStaticPopulation
import GelfondSarnak.Local.OffsetArcBudgets
import GelfondSarnak.Power.Taylor

/-!
# Window substitution in the verified one- and two-group configurations

This file states the window transfer `b:thm-window-transfer`. The translated integrand is an exact
finite expansion on the original labelled windows. Original polynomial models, grids, positive data
measures, and all four tests are supplied before the cell values are substituted. A reconstruction
error is the translation and true-floor error estimated before, never a local-contraction or
Type-I/II estimate.

The retained-window input is the norm-averaged Haar cube on the actual copied
retained population. It uses the original individual offset bounds, including
the event, and the original distinguished label after all products at that
label have been taken. No free factor depending on an inner variable occurs.

All structural lists, error exponents, coefficient budgets and thresholds in
`WindowPreparation` are fixed before the growing scale, intervals, multiplier
boxes and twist coefficients. The statement has one input-class parameter.
-/

set_option autoImplicit false

noncomputable section

open Classical MeasureTheory
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.Targets

open Local Parameters

/-- Paper: window:substitution. A cell table is read through the
original circle readout. Its unused entries above `Q` play no role. -/
def windowCellValue (Q : ℕ) (cell : ℕ → ℂ) (x : ℝ) : ℂ :=
  cell (windowReadout Q x)

/-- Paper: window:substitution. Equal original cell readouts give
equal substituted values, independently of the values assigned to cells. -/
theorem windowCellValue_eq_of_readout_eq (Q : ℕ) (cell : ℕ → ℂ)
    {x y : ℝ} (h : windowReadout Q x = windowReadout Q y) :
    windowCellValue Q cell x = windowCellValue Q cell y :=
  congrArg cell h

/-- Paper: window:substitution. Products at the same label and
height are combined into one cell table before the substitution rule applies. -/
theorem windowCellValue_mul (Q : ℕ) (first second : ℕ → ℂ) (x : ℝ) :
    windowCellValue Q (fun v => first v * second v) x =
      windowCellValue Q first x * windowCellValue Q second x := rfl

/-- Paper: window:substitution. Conjugation preserves the original
cell partition and is applied to the already combined table. -/
theorem windowCellValue_conj (Q : ℕ) (cell : ℕ → ℂ) (x : ℝ) :
    windowCellValue Q (fun v => conj (cell v)) x =
      conj (windowCellValue Q cell x) := rfl

/-- A fixed finite family of cell tables, indexed by the original radix. -/
abbrev WindowCellFamily (familyCount : ℕ) := ℕ → Fin familyCount → ℕ → ℂ

/-- The unit bound is imposed only on actual cells. -/
def WindowCellFamily.Bounded {familyCount : ℕ}
    (family : WindowCellFamily familyCount) : Prop :=
  ∀ (Q : ℕ) (index : Fin familyCount) (v : ℕ), v < Q → ‖family Q index v‖ ≤ 1

/-- One of the finitely many original fixed configurations. Its base,
positions, distinguished label and retained set are fixed before scale and
cell choices. The power-order list is the literal Taylor-order list used by
the two-group preparation; polynomial inputs do not use that list. -/
structure WindowTemplate (q : ℕ) (input : AdmissibleInput)
    (positions : Finset ℕ) (twistDegree : ℕ) where
  shape : LocalShape
  one_base : shape.baseCount = 1
  base_eq : ∀ a, shape.base a = q
  twistDegree_eq : shape.twistDegree = twistDegree
  fixed : LocalFixed shape
  position : (a : Fin shape.baseCount) → Fin (shape.positionCount a) → ℕ
  position_injective : ∀ a, Function.Injective (position a)
  position_image : ∀ a, Finset.univ.image (position a) = positions
  powerOrder : ℕ → ℕ
  input_order :
    match input with
    | .polynomial polynomial _ _ => shape.degree = polynomial.natDegree
    | .power _ exponent _ _ _ =>
        powerOrder 0 = shape.degree ∧
          ∀ h ≤ ⌊exponent⌋₊, powerOrder h ≤ shape.degree - h

/-- The literal original model evaluated at its local displacement.
For polynomials this is the unchanged original polynomial. For powers the
one-group model expands in `z + j/m`; the two-group model first expands in
the original position and then uses the fixed selected Taylor orders. -/
def windowOriginalModel {q : ℕ} {input : AdmissibleInput}
    {positions : Finset ℕ} {twistDegree : ℕ}
    (template : WindowTemplate q input positions twistDegree)
    (multiplier : ℕ) (center : ℤ) (position : ℕ) (z : ℝ) : ℝ :=
  match input with
  | .polynomial polynomial _ _ =>
      polynomial.eval ((multiplier : ℝ) * ((center : ℝ) + z) + position)
  | .power scale exponent _ _ _ =>
      if template.shape.groups = 1 then
        scale * Real.rpow (multiplier : ℝ) exponent *
          PowerTransfer.powerTaylor exponent template.shape.degree (center : ℝ)
            (z + (position : ℝ) / multiplier)
      else
        ∑ h ∈ Finset.range (⌊exponent⌋₊ + 1),
          (position : ℝ) ^ h * scale * PowerTransfer.powerBinomial exponent h *
            Real.rpow (multiplier : ℝ) (exponent - h) *
              PowerTransfer.powerTaylor (exponent - h) (template.powerOrder h) (center : ℝ) z

/-- The unique substituted factor at every existing original label and
height. No extra label or height and no extra inner amplitude is present. -/
def windowSubstitutedProduct {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) (cell : LocalLabel shape → ℕ → ℕ → ℂ)
    (datum : LocalDatum shape) (x t : ℕ) : ℂ :=
  ∏ label : LocalLabel shape,
    ∏ height ∈ Finset.Icc 1 (localUpperHeight fixed epsilon N label.2.1),
      windowCellValue (localBaseRadix fixed epsilon N label.2.1) (cell label height)
        (((datum.polynomial label).eval ((x : ℝ) + (datum.step : ℝ) * (t : ℝ))) /
          (localBaseRadix fixed epsilon N label.2.1 : ℝ) ^ height)

/-- The exact original two-variable mean after replacement of cell values. -/
def windowSubstitutedInnerMean {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) (cell : LocalLabel shape → ℕ → ℕ → ℂ)
    (datum : LocalDatum shape) : ℂ :=
  (∑ x : Fin (localOuterLength N), ∑ t : Fin (localInnerLength fixed epsilon N),
    e (datum.twist.eval ((x.val : ℝ) + (datum.step : ℝ) * (t.val : ℝ))) *
      windowSubstitutedProduct fixed epsilon N cell datum x.val t.val) /
    ((localOuterLength N : ℂ) * (localInnerLength fixed epsilon N : ℂ))

/-- The actual terminal copy type, including the affine single-leaf case. -/
abbrev WindowTerminalCopy {shape : LocalShape} (fixed : LocalFixed shape) :=
  UpperCopyIndex (originalUpperDirections fixed) (originalUpperStageCount fixed)

/-- Paper: b:thm-window-transfer, b:sp-iteration. The same terminal
copy definition gives exactly the original affine pair cube when the selected
local Taylor degree is one. Nonintegral-power inputs may use this case. -/
theorem windowTerminalCopy_affine {shape : LocalShape} (fixed : LocalFixed shape)
    (hdegree : shape.degree = 1) :
    WindowTerminalCopy fixed = AffinePairCopy (originalUpperDirections fixed 0) := by
  simp only [WindowTerminalCopy, originalUpperStageCount, hdegree, ite_true,
    UpperCopyIndex, AffinePairCopy]

/-- Paper: b:thm-window-transfer, b:sp-iteration. The one-stage
static signs are precisely the original affine mask signs, including every
conjugated copy and the empty mask. -/
theorem window_oneStage_copies_eq_affineStaticCopies (directions : ℕ → ℕ)
    (copy : PUnit × Finset (Fin (directions 0))) :
    upperPatternCopies directions 1 copy = affineStaticCopies (directions 0) copy := by
  simp only [upperPatternCopies, upperCopyParity, affineStaticCopies, Nat.zero_add]

/-- The full copied retained population of the local theorem; it contains precisely the
retained labels at the original selected height. -/
abbrev WindowRetainedIndex {shape : LocalShape} {fixed : LocalFixed shape}
    {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N) :=
  Fin (Fintype.card (OriginalRetainedPopulation (WindowTerminalCopy fixed) grid))

/-- The distinguished original label in the zero copy is not reselected. -/
def windowRetainedReference {shape : LocalShape} {fixed : LocalFixed shape}
    {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N) : WindowRetainedIndex grid :=
  referencePopulationIndex grid
    (zeroUpperCopyIndex (originalUpperDirections fixed) (originalUpperStageCount fixed))

/-- The lower cube has one direction per actual discarded factor and one
neutral padding direction, exactly as in the lower conclusion of the local theorem.
In particular, the empty discarded population still gives a genuine cube. -/
def windowLowerCubeSize {shape : LocalShape} {fixed : LocalFixed shape}
    {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N) : ℕ :=
  Fintype.card (OriginalDiscardedPopulation (WindowTerminalCopy fixed) grid) + 1

/-- The retained product includes the exact static conjugation of every
original upper copy. Products at each original label have already been taken. -/
def windowRetainedProduct {shape : LocalShape} {fixed : LocalFixed shape}
    {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (cell : LocalLabel shape → ℕ → ℕ → ℂ)
    (offset : WindowRetainedIndex grid → ℝ) (x : UnitAddCircle) : ℂ :=
  ∏ index : WindowRetainedIndex grid,
    let pair := retainedPopulationEnum (WindowTerminalCopy fixed) grid index
    conjugatePow
      (upperPatternCopies (originalUpperDirections fixed) (originalUpperStageCount fixed)
        pair.1).parity
      (windowCellValue (localRadix fixed (localEpsilon fixed) N)
        (cell pair.2.val.1 pair.2.val.2) (circleRepresentative x + offset index))

/-- Paper: b:lem-randomoffsets, b:thm-window-transfer.
The norm is taken after integrating the base point and before integrating
the cube increments. The result is subsequently averaged over original data. -/
def windowRetainedCorrelation {shape : LocalShape} {fixed : LocalFixed shape}
    {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (cell : LocalLabel shape → ℕ → ℕ → ℂ)
    (offset : WindowRetainedIndex grid → ℝ) : ℝ :=
  ∫ z : Fin (windowLowerCubeSize grid) → UnitAddCircle,
    ‖∫ x : UnitAddCircle,
      ∏ vertex : CubeVertex (windowLowerCubeSize grid),
        conjugatePow vertex.card
          (windowRetainedProduct grid cell offset (x + ∑ i ∈ vertex, z i))‖

/-- Paper: b:lem-randomoffsets, b:thm-window-transfer.
The sole additional analytic input for replacement cell values: the
random-offset conclusion for the actual copied retained functions, with
`Q₀ = Q`, a fixed positive exponent, the original finite measure and its
individual event-intersected offset bounds. The numerical marginal constant is the one of the
upper and lower copies in the local theorem. -/
def WindowRetainedTest {shape : LocalShape} {fixed : LocalFixed shape}
    {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (cell : LocalLabel shape → ℕ → ℕ → ℂ) (zeta constant : ℝ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (measure : Measure Ω) [IsFiniteMeasure measure],
    measure.real Set.univ ≤ fixed.massBound →
    ∀ (event : Set Ω) (offset : Ω → WindowRetainedIndex grid → ℝ),
      (∀ point, offset point (windowRetainedReference grid) = 0) →
      (∀ index, index ≠ windowRetainedReference grid →
        OriginalMarginalBound measure event
          (fun point => windowResiduesModulo
            (localRadix_positive fixed (localEpsilon fixed) N)
            (localRadix fixed (localEpsilon fixed) N) (offset point) index)
          (2 * originalOffsetArcConstant fixed.offsetBound fixed.massBound)) →
      (∫ point in event, windowRetainedCorrelation grid cell (offset point) ∂measure) ≤
        constant * Real.rpow (localRadix fixed (localEpsilon fixed) N : ℝ) (-zeta)

/-- A verified original configuration at one scale, before replacement cell
values or expansion coefficients are supplied. The models are tied to the
fixed input, original positions and actual one- or two-group multipliers.
Its original positive data measure is retained literally in every expansion. -/
structure WindowConfiguration {q : ℕ} {input : AdmissibleInput}
    {positions : Finset ℕ} {twistDegree : ℕ}
    (template : WindowTemplate q input positions twistDegree)
    (X scalePower : ℝ) (groups first second : ℕ) (twist : Polynomial ℝ) where
  groups_eq : template.shape.groups = groups
  scale : ℝ
  scale_ge_two : 2 ≤ scale
  scale_lower : Real.rpow X scalePower ≤ scale
  grid : LocalGrid template.fixed (localEpsilon template.fixed) scale
  count : ℕ
  data : LocalData template.shape count
  tests : LocalHypotheses grid data
  center : Fin count → ℤ
  center_pos : ∀ index, 0 < center index
  multiplier : Fin template.shape.groups → ℕ
  multiplier_pos : ∀ group, 1 ≤ multiplier group
  multiplier_eq : ∀ group, multiplier group = if group.val = 0 then first else second
  model_eq : ∀ (index : Fin count) (label : LocalLabel template.shape) (z : ℝ),
    ((data.datum index).polynomial label).eval z =
      windowOriginalModel template (multiplier label.1) (center index)
        (template.position label.2.1 label.2.2) z
  twist_eq : ∀ (index : Fin count) (z : ℝ),
    (data.datum index).twist.eval z =
      ∑ group, (-1 : ℝ) ^ group.val *
        twist.eval ((multiplier group : ℝ) * ((center index : ℝ) + z))

/-- The bounded finite cell expansion on one unchanged verified
configuration. The exact equality is pointwise before any inner average.
Coefficients depend on original data alone; their total absolute mass is
bounded before all scales. The displayed cell at the distinguished original
label is the one used by `retained`, after all same-label products. -/
structure WindowSubstitution {q : ℕ} {input : AdmissibleInput}
    {positions : Finset ℕ} {twistDegree familyCount : ℕ}
    {template : WindowTemplate q input positions twistDegree}
    {X scalePower : ℝ} {groups first second : ℕ} {twist : Polynomial ℝ}
    (configuration : WindowConfiguration template X scalePower groups first second twist)
    (family : WindowCellFamily familyCount) (termCap : ℕ)
    (coefficientBound zeta retainedConstant : ℝ) where
  termCount : ℕ
  termCount_le : termCount ≤ termCap
  assignment : Fin termCount → LocalLabel template.shape → ℕ → Fin familyCount
  coefficient : Fin termCount → Fin configuration.count → ℂ
  coefficient_mass : ∀ index, ∑ term, ‖coefficient term index‖ ≤ coefficientBound
  translated : Fin configuration.count → Fin (localOuterLength configuration.scale) →
    Fin (localInnerLength template.fixed (localEpsilon template.fixed) configuration.scale) → ℂ
  exact_expansion : ∀ index x t,
    translated index x t =
      ∑ term, coefficient term index *
        e ((configuration.data.datum index).twist.eval
          ((x.val : ℝ) + ((configuration.data.datum index).step : ℝ) * (t.val : ℝ))) *
        windowSubstitutedProduct template.fixed (localEpsilon template.fixed)
          configuration.scale
          (fun label height => family
            (localBaseRadix template.fixed (localEpsilon template.fixed)
              configuration.scale label.2.1) (assignment term label height))
          (configuration.data.datum index) x.val t.val
  retained : ∀ term,
    WindowRetainedTest configuration.grid
      (fun label height => family
        (localBaseRadix template.fixed (localEpsilon template.fixed)
          configuration.scale label.2.1) (assignment term label height))
      zeta retainedConstant

/-- The complete original complex weighted mean. No norm or conditional
renormalization is inserted into the exact representation. -/
def windowSubstitutionMean {q : ℕ} {input : AdmissibleInput}
    {positions : Finset ℕ} {twistDegree familyCount : ℕ}
    {template : WindowTemplate q input positions twistDegree}
    {X scalePower : ℝ} {groups first second : ℕ} {twist : Polynomial ℝ}
    {configuration : WindowConfiguration template X scalePower groups first second twist}
    {family : WindowCellFamily familyCount} {termCap : ℕ}
    {coefficientBound zeta retainedConstant : ℝ}
    (substitution : WindowSubstitution configuration family termCap
      coefficientBound zeta retainedConstant) : ℂ :=
  ∑ index, (configuration.data.mass index : ℂ) *
    ((∑ x : Fin (localOuterLength configuration.scale),
      ∑ t : Fin (localInnerLength template.fixed (localEpsilon template.fixed) configuration.scale),
        substitution.translated index x t) /
      ((localOuterLength configuration.scale : ℂ) *
        (localInnerLength template.fixed (localEpsilon template.fixed) configuration.scale : ℂ)))

/-- Fixed parameters for all configurations and scales in the substitution
rule. Every exponent is strictly positive and the Type-I cutoff obeys the
unchanged common-weight-transfer range. -/
structure WindowTransferParameters where
  cutoffPower : ℝ
  cutoffPower_pos : 0 < cutoffPower
  cutoffPower_le : cutoffPower ≤ 1 / 4
  scalePower : ℝ
  scalePower_pos : 0 < scalePower
  errorPower : ℝ
  errorPower_pos : 0 < errorPower
  retainedPower : ℝ
  retainedPower_pos : 0 < retainedPower
  constant : ℝ
  constant_ge_one : 1 ≤ constant
  configurationCap : ℕ
  termCap : ℕ
  threshold : ℝ
  threshold_ge_three : 3 ≤ threshold

/-- A bounded number of exact original cell expansions, plus only the
already estimated weighted-translation and true-floor error. The source
scalar is an actual normalized Type-I sum or original pair correlation. -/
structure WindowTranslation {q : ℕ} {input : AdmissibleInput}
    {positions : Finset ℕ} {twistDegree familyCount templateCount : ℕ}
    (templates : Fin templateCount → WindowTemplate q input positions twistDegree)
    (family : WindowCellFamily familyCount) (parameters : WindowTransferParameters)
    (X : ℝ) (groups first second : ℕ) (twist : Polynomial ℝ) (source : ℂ) where
  pieceCount : ℕ
  pieceCount_le : pieceCount ≤ parameters.configurationCap
  templateIndex : Fin pieceCount → Fin templateCount
  configuration : ∀ piece,
    WindowConfiguration (templates (templateIndex piece)) X parameters.scalePower
      groups first second twist
  substitution : ∀ piece,
    WindowSubstitution (configuration piece) family parameters.termCap
      parameters.constant parameters.retainedPower parameters.constant
  translation_error :
    ‖source - ∑ piece, windowSubstitutionMean (substitution piece)‖ ≤
      parameters.constant * Real.rpow X (-parameters.errorPower)

/-- The original bounded sequence on its dyadic range, with its polynomial
twist. Its extension by zero makes the global unit bound literal. -/
def windowTwistedSequence (X : ℝ) (sequence : ℝ → ℕ → ℂ)
    (twist : Polynomial ℝ) (n : ℕ) : ℂ :=
  if X ≤ (n : ℝ) ∧ (n : ℝ) < 2 * X then
    sequence X n * e (twist.eval (n : ℝ)) else 0

/-- Restriction to one actual arithmetic progression after twisting. -/
def windowProgressionSequence (X : ℝ) (sequence : ℝ → ℕ → ℂ)
    (twist : Polynomial ℝ) (modulus : ℕ) (residue : ZMod modulus) (n : ℕ) : ℂ :=
  if (n : ZMod modulus) = residue then windowTwistedSequence X sequence twist n else 0

/-- Paper: b:thm-window-transfer, window:substitution.
The hypotheses are the literal translations and their original exceptions,
uniform in every subinterval, multiplier box and polynomial twist. Type II
uses the original complete product box and deletes a set of bounded original
pair density; no good-pair conditioning occurs. Every surviving pair has an
exact expansion with the same original four tests and retained-window input.
No Type-I/II bound is contained in this proposition. -/
def WindowPreparation {q : ℕ} {input : AdmissibleInput}
    {positions : Finset ℕ} {twistDegree familyCount templateCount : ℕ}
    (templates : Fin templateCount → WindowTemplate q input positions twistDegree)
    (family : WindowCellFamily familyCount) (parameters : WindowTransferParameters)
    (sequence : ℝ → ℕ → ℂ) : Prop :=
  (∀ X : ℝ, parameters.threshold ≤ X → ∀ twist : Polynomial ℝ,
    twist.natDegree ≤ twistDegree → ∀ interval : Arithmetic.SummationInterval X,
    ∀ multiplier : ℕ, 1 ≤ multiplier →
      (multiplier : ℝ) ≤ (Real.rpow X parameters.cutoffPower) ^ 2 →
      Nonempty (WindowTranslation templates family parameters X 1 multiplier multiplier twist
        (((multiplier : ℂ) / X) *
          Arithmetic.typeISum (windowTwistedSequence X sequence twist) interval multiplier))) ∧
  (∀ X : ℝ, parameters.threshold ≤ X → ∀ interval : Arithmetic.SummationInterval X,
    ∀ M Y : ℕ, 1 ≤ M → 1 ≤ Y →
      Real.rpow X parameters.cutoffPower / 2 < (M : ℝ) →
      Real.rpow X parameters.cutoffPower / 2 < (Y : ℝ) →
      X / 4 < (M : ℝ) * (Y : ℝ) → (M : ℝ) * (Y : ℝ) < 2 * X →
      ∃ bad : Finset (ℕ × ℕ),
        bad ⊆ (Finset.Ico M (2 * M)).product (Finset.Ico M (2 * M)) ∧
        (bad.card : ℝ) ≤ parameters.constant * (M : ℝ) ^ 2 *
          Real.rpow X (-parameters.errorPower) ∧
        ∀ twist : Polynomial ℝ, twist.natDegree ≤ twistDegree →
        ∀ first ∈ Finset.Ico M (2 * M), ∀ second ∈ Finset.Ico M (2 * M),
          (first, second) ∉ bad →
          Nonempty (WindowTranslation templates family parameters X 2 first second twist
            ((Y : ℂ)⁻¹ * Arithmetic.rowCorrelation (Finset.Ico Y (2 * Y))
              (Arithmetic.productCutoffKernel (windowTwistedSequence X sequence twist)
                (interval.indices : Set ℕ)) first second)))

/-- The dyadic conclusion includes the genuine norm Type-II interface,
all five arithmetic weights, all intervals and progressions, and the sharper
prime error. The constants precede every twist coefficient and progression. -/
def WindowDyadicConclusion (parameters : WindowTransferParameters)
    (sequence : ℝ → ℕ → ℂ) (twistDegree : ℕ) : Prop :=
  ∃ eta constant threshold : ℝ,
    0 < eta ∧ 0 < constant ∧ parameters.threshold ≤ threshold ∧
    ∀ X : ℝ, threshold ≤ X → ∀ twist : Polynomial ℝ,
      twist.natDegree ≤ twistDegree → ∀ modulus : ℕ, 1 ≤ modulus →
      ∀ residue : ZMod modulus,
        Arithmetic.TypeIEstimate X (Real.rpow X parameters.cutoffPower)
          (Real.rpow X (-eta)) constant
          (windowProgressionSequence X sequence twist modulus residue) ∧
        Arithmetic.TypeIIEstimate X (Real.rpow X parameters.cutoffPower)
          (Real.rpow X (-eta)) constant
          (windowProgressionSequence X sequence twist modulus residue) ∧
        ∀ (interval : Arithmetic.SummationInterval X) (weight : ArithmeticWeight),
          ‖Arithmetic.weightedIntervalSum
            (windowProgressionSequence X sequence twist modulus residue) interval weight‖ ≤
            constant * Real.rpow X (1 - eta) /
              (if weight = .prime then Real.log X else 1)

/-- Exact dyadic assembly of a family of bounded dyadic sequences. If the
same original sequence is used at every scale this is that sequence on all
positive indices. -/
def windowDyadicSequence (sequence : ℝ → ℕ → ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else sequence ((2 : ℕ) ^ Nat.log 2 n : ℝ) n

/-- The associated global arithmetic sum, with both interval and
progression cutoffs kept verbatim. -/
def windowGlobalSum (sequence : ℝ → ℕ → ℂ) (twist : Polynomial ℝ)
    (cut : ProgressionCut) (weight : ArithmeticWeight) (N : ℕ) : ℂ :=
  ∑ n ∈ cut.indices N,
    (weight.value n : ℂ) * windowDyadicSequence sequence n * e (twist.eval (n : ℝ))

/-- The final dyadic-summation clause, including arbitrary progression
moduli, all five weights and the prime-start factor `1 / log N`. -/
def WindowGlobalConclusion (sequence : ℝ → ℕ → ℂ) (twistDegree : ℕ) : Prop :=
  ∃ (eta constant : ℝ) (threshold : ℕ),
    0 < eta ∧ 0 < constant ∧ 2 ≤ threshold ∧
    ∀ N : ℕ, threshold ≤ N → ∀ twist : Polynomial ℝ,
      twist.natDegree ≤ twistDegree → ∀ (cut : ProgressionCut) (weight : ArithmeticWeight),
        ‖windowGlobalSum sequence twist cut weight N‖ ≤
          constant * Real.rpow (N : ℝ) (1 - eta) /
            (if weight = .prime then Real.log (N : ℝ) else 1)

/-- Paper: b:thm-window-transfer.
The configuration-bound window substitution rule, with the input class as
its only external parameter. Proved for all inputs as `windowTransfer_allInputs` in
`Transfer/AllInputsWindowTransfer.lean`. The analytic input in the premise is the retained
random-offset estimate; all remaining premises specify the original verified configurations, exact
cell substitutions and already paid translation errors. The conclusion contains both bilinear
estimates and all five weighted forms. -/
def WindowTransfer (inputs : AdmissibleInput → Prop) : Prop :=
  ∀ input : AdmissibleInput, inputs input → ∀ q : ℕ, 2 ≤ q →
    ∀ (positions : Finset ℕ) (twistDegree : ℕ), 1 ≤ twistDegree →
    ∀ (templateCount : ℕ)
      (templates : Fin templateCount → WindowTemplate q input positions twistDegree)
      (familyCount : ℕ) (family : WindowCellFamily familyCount),
      family.Bounded → ∀ sequence : ℝ → ℕ → ℂ,
      (∀ (X : ℝ) (n : ℕ), X ≤ (n : ℝ) → (n : ℝ) < 2 * X → ‖sequence X n‖ ≤ 1) →
      ∀ parameters : WindowTransferParameters,
        WindowPreparation templates family parameters sequence →
          WindowDyadicConclusion parameters sequence twistDegree ∧
          WindowGlobalConclusion sequence twistDegree

/-- Paper: b:thm-window-transfer. Restricting the input class
preserves every configuration, translation and conclusion quantifier. -/
theorem WindowTransfer.mono {first second : AdmissibleInput → Prop}
    (transfer : WindowTransfer second)
    (included : ∀ input, first input → second input) : WindowTransfer first := by
  intro input hinput
  exact transfer input (included input hinput)

/-- Paper: b:thm-window-transfer. Polynomial and nonintegral-power proofs combine into the
statement for all inputs. -/
theorem windowTransfer_all_of_polynomial_and_power
    (polynomialTransfer : WindowTransfer polynomialInputs)
    (powerTransfer : WindowTransfer powerInputs) : WindowTransfer allInputs := by
  intro input _
  cases input with
  | polynomial polynomial hdegree hleading =>
      exact polynomialTransfer (.polynomial polynomial hdegree hleading) True.intro
  | power scale exponent hscale hexponent hnoninteger =>
      exact powerTransfer (.power scale exponent hscale hexponent hnoninteger) True.intro

end GelfondSarnak.Targets
