import GelfondSarnak.AutomaticOrbits.WindowMulti
import GelfondSarnak.ArithmeticTools.Statements

/-!
# The local window theorem for two readouts of one model (interface)

Paper, `appendices/integer-fixed.tex`, proof of Proposition `b:fixed-dilation-correlation`:

* paragraph "A pure power plus a constant": "We use one model `U(z)=A(n+Lz)^s` common to the two
  dilations. At each window the two actual readouts have arguments
  `c U(z)/Q_a^h + (C+b_a)/Q_a^h`, `d U(z)/Q_a^h + (C+b_a)/Q_a^h`. Thus the full product is exact,
  since the fixed constant is added before the digit extraction. The reference at the selected
  height is the `c` factor. We verify first the tests for the model and then give the changes to
  the proof of Theorem `b:local-window` for these readouts." Test (ii) holds "with zero residual"
  (`s ≥ 2`; `s = 1`); "There is one retained model and (iv) is empty."
* paragraph "Changes to local elimination for two readouts": upper elimination with one direction
  for the product of the two readouts of a discarded label, lower elimination with the lower draw on
  the model slope, and the closing: "After translating the Haar base point to make the first
  `c`-offset zero, the other `c`-offsets are `c r_j mod 1`. Their `Q`-cell masses are `O_c(Q^{-1})`
  since each cell pulls back to `c` arcs under multiplication by `c`. The `d`-offsets need no
  condition. Lemma `b:two-slopes` now applies with cube dimension one plus the number `J_0` of
  discarded lower copies. This number and the counts of offsets are bounded independently of `p,p'`
  because the model was fixed first."
* Theorem `b:local-window` (`appendices/integer-local.tex`) for the tests (i)–(iv), Lemma
  `b:z1-cells` (`appendices/integer-automata.tex`) for the cell form, Lemma `b:two-slopes`
  (`appendices/integer-window.tex`, `ArithmeticTools.TwoSlopesTableBound`) as the closing
  tool.

This file contains definitions only (it asserts nothing except the compatibility lemma
`DilTwoHypotheses.toLocalHypotheses`).

* `dilTwoWindowProduct`, `dilTwoInnerMean`, `dilTwoContractionQuantity`: the product of all
  windows, each window carrying one cell table for the `c`-readout and one for the `d`-readout of
  the same model polynomial, and the data integral of its inner mean (outside the norm, with a
  data-only amplitude, as in `b:local-window`).
* `DilTwoHypotheses`: the four tests of `b:local-window` for the model, with zero residual in
  test (ii) and one common model polynomial for all labels.
* `DilTwoRetainedTest`: the retained-window input, Lemma `b:two-slopes` for the copied retained
  `c`- and `d`-tables with cube dimension `n + 1 ≤ cubeCap + 1` and at most `copyCap` copies of
  each slope.
* `DilTwoLocalConclusionAt`, `DilTwoReadoutLocalStatement`: the changed local theorem.
* `DilTwoTemplate`, `DilTwoConfiguration`, `DilTwoSubstitution`, `DilTwoTranslation`: the
  translation records (the two-readout analogues of `CmpTemplate`, …, `CmpTranslation`).
-/

set_option autoImplicit false

noncomputable section
open Classical Filter
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.AutomaticOrbits
open Targets Parameters Local Transfer

/-! ## The two-readout window product -/

/-- The exponent `ℓ` of the reference radix, `localRadix fixed ε N = q_*^ℓ` (definitionally). -/
def dilTwoRadixExponent {shape : LocalShape} (fixed : LocalFixed shape) (epsilon N : ℝ) : ℕ :=
  (Int.floor (epsilon * (Real.log N /
    Real.log (shape.base fixed.reference.2.1 : ℝ)))).toNat

/-- Paper: `integer-fixed.tex`, "A pure power plus a constant": "At each window the two actual
readouts have arguments `c U(z)/Q_a^h + (C+b_a)/Q_a^h`, `d U(z)/Q_a^h + (C+b_a)/Q_a^h`. Thus the
full product is exact, since the fixed constant is added before the digit extraction."

The model of a label is its datum polynomial, evaluated at `x + d t`; the constants `shiftC`,
`shiftD` are added before the digit extraction. Every original label and height carries one cell
table for each of the two readouts. -/
def dilTwoWindowProduct {shape : LocalShape} (fixed : LocalFixed shape) (epsilon N : ℝ)
    (c d : ℕ) (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ) (datum : LocalDatum shape)
    (shiftC shiftD : LocalLabel shape → ℝ) (x t : ℕ) : ℂ :=
  ∏ label : LocalLabel shape,
    ∏ height ∈ Finset.Icc 1 (localUpperHeight fixed epsilon N label.2.1),
      windowCellValue (localBaseRadix fixed epsilon N label.2.1) (tableC ⟨label, height⟩)
          (((c : ℝ) * (datum.polynomial label).eval ((x : ℝ) + (datum.step : ℝ) * (t : ℝ)) +
              shiftC label) / (localBaseRadix fixed epsilon N label.2.1 : ℝ) ^ height) *
        windowCellValue (localBaseRadix fixed epsilon N label.2.1) (tableD ⟨label, height⟩)
          (((d : ℝ) * (datum.polynomial label).eval ((x : ℝ) + (datum.step : ℝ) * (t : ℝ)) +
              shiftD label) / (localBaseRadix fixed epsilon N label.2.1 : ℝ) ^ height)

/-- The independent uniform mean in the two inner sample variables `x ∈ [Z]`, `t ∈ [T]`, with the
twist `e(D(x + d t))` of `b:local-window`. -/
def dilTwoInnerMean {shape : LocalShape} (fixed : LocalFixed shape) (epsilon N : ℝ)
    (c d : ℕ) (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ) (datum : LocalDatum shape)
    (shiftC shiftD : LocalLabel shape → ℝ) : ℂ :=
  (∑ x : Fin (localOuterLength N), ∑ t : Fin (localInnerLength fixed epsilon N),
    e (datum.twist.eval ((x.val : ℝ) + (datum.step : ℝ) * (t.val : ℝ))) *
      dilTwoWindowProduct fixed epsilon N c d tableC tableD datum shiftC shiftD x.val t.val) /
    ((localOuterLength N : ℂ) * (localInnerLength fixed epsilon N : ℂ))

/-- The data integral of the inner means, outside the norm, with a data-only amplitude
("The assertion remains valid with any factor of modulus at most one that is measurable in the
data and constant in the inner variables", `b:local-window`). The constants may depend on the
data point. -/
def dilTwoContractionQuantity {shape : LocalShape} (fixed : LocalFixed shape) (epsilon N : ℝ)
    (c d : ℕ) (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ) {count : ℕ}
    (data : LocalData shape count) (shiftC shiftD : Fin count → LocalLabel shape → ℝ)
    (amplitude : Fin count → ℂ) : ℝ :=
  ∑ index : Fin count, data.mass index *
    ‖amplitude index * dilTwoInnerMean fixed epsilon N c d tableC tableD (data.datum index)
      (shiftC index) (shiftD index)‖

/-! ## The tests for the model -/

/-- Paper: `integer-fixed.tex`: "Test (ii) holds with slope `D'(BU)'(x)` and zero residual",
"The slope and leading coefficient both equal `AL` with zero residual, giving (ii)", and
"Lower stability for the actual readouts holds with `max(eQ_aΔ, Q_a^{-1})` since the
residual vanishes". Test (ii) of `b:local-window` (`LocalAffineForm`) with remainder zero:
the congruence modulo `M_0` holds exactly at every integer `|t| ≤ 3T`. -/
def DilTwoExactAffineForm {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    {count : ℕ} (data : LocalData shape count) (slopes : LocalSlopes shape count N) : Prop :=
  ∀ index : Fin count, 0 < data.mass index →
    ∀ x : Fin (localOuterLength N),
      (∀ label ∈ fixed.retained, slopes index x label = slopes index x fixed.reference) ∧
      ∀ z : ℤ, |(z : ℝ)| ≤ 2 * N ^ 2 →
        Int.ModEq ((data.datum index).returnModulus : ℤ) z (x.val : ℤ) →
        ∀ (label : LocalLabel shape) (t : ℤ),
          |(t : ℝ)| ≤ 3 * (localInnerLength fixed epsilon N : ℝ) →
          ∃ multiple : ℤ,
            ((data.datum index).polynomial label).eval
                ((z : ℝ) + ((data.datum index).step : ℝ) * (t : ℝ)) =
              ((data.datum index).polynomial label).eval (z : ℝ) +
                slopes index x label * (t : ℝ) + (multiple : ℝ) * (grid.commonModulus : ℝ)

/-- Paper: `integer-fixed.tex`, "We verify first the tests for the model": the hypotheses of
`b:local-window` (`LocalHypotheses`) for the model `U` (multiplier one), with

* one model common to all labels ("We use one model `U(z)` common to the two dilations"; the
  bases differ only by the constants added before the digit extraction),
* zero residual in test (ii) (`DilTwoExactAffineForm`).

Tests (i) (`LocalRootTests`), (iii) (`LocalSlopeTests`, near and mixed tests for the model slopes)
and (iv) (`LocalOffsetTests`) and the data mass bound are literally those of `b:local-window`. -/
def DilTwoHypotheses {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    {count : ℕ} (data : LocalData shape count) : Prop :=
  (∀ (index : Fin count) (label : LocalLabel shape),
    (data.datum index).polynomial label = (data.datum index).polynomial fixed.reference) ∧
  (∑ index : Fin count, data.mass index) ≤ fixed.massBound ∧
  (∀ index : Fin count, 0 < data.mass index →
    ((data.datum index).returnModulus : ℝ) ≤ Real.rpow N (19 / 25 : ℝ) ∧
      LocalRootTests grid (data.datum index)) ∧
  (∃ slopes : LocalSlopes shape count N,
    DilTwoExactAffineForm grid data slopes ∧ LocalSlopeTests grid data slopes) ∧
  LocalOffsetTests grid data

/-- The two-readout hypotheses contain the original local hypotheses (remainder zero). -/
theorem DilTwoHypotheses.toLocalHypotheses {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} {grid : LocalGrid fixed epsilon N}
    {count : ℕ} {data : LocalData shape count} (h : DilTwoHypotheses grid data) :
    LocalHypotheses grid data := by
  obtain ⟨_, hmass, hroot, ⟨slopes, haffine, hslope⟩, hoffset⟩ := h
  refine ⟨hmass, hroot, ⟨slopes, ?_, hslope⟩, hoffset⟩
  intro index hpositive x
  obtain ⟨hretained, hexact⟩ := haffine index hpositive x
  refine ⟨hretained, ?_⟩
  intro z hz hmod label
  refine ⟨0, by simp, ?_, ?_⟩
  · intro t ht
    obtain ⟨multiple, hmultiple⟩ := hexact z hz hmod label t ht
    exact ⟨multiple, by rw [hmultiple]; simp⟩
  · intro u _
    simp only [Polynomial.eval_zero, abs_zero]
    positivity

/-! ## The retained-window input: Lemma `b:two-slopes` -/

/-- Paper: `integer-fixed.tex`, with Lemma `b:two-slopes`
(`appendices/integer-window.tex`). The retained window of the two-readout local theorem is the
reference label at the retained height; after the upper and lower elimination its copies give
`B(x) = ∏_j F_j(cx + β_j) ∏_j F'_j(dx + β'_j)`, `F_j` the (conjugated) `c`-table and `F'_j` the
(conjugated) `d`-table of the retained window, "cube dimension one plus the number `J_0` of
discarded lower copies". The input is `ArithmeticTools.TwoSlopesTableBound` (the conclusion
`E[1_E 𝒜(B)] ≤ max(1,C) K Q^{-ζ}` for every Haar model, every law of the offsets with the
marginal bounds for the `c`-offsets and no condition on the `d`-offsets), for every cube
dimension `n + 1` with `n ≤ cubeCap`, all numbers `J, J' ≤ copyCap` of copies, every choice of
the copy with offset zero and all conjugation parities. `Q = q^ℓ` is the reference radix. -/
def DilTwoRetainedTest (q ℓ c d : ℕ) (hq : 2 ≤ q) (cellC cellD : ℕ → ℂ)
    (cubeCap copyCap : ℕ) (zeta constant : ℝ) : Prop :=
  ∀ n : ℕ, n ≤ cubeCap → ∀ J J' : ℕ, J ≤ copyCap → J' ≤ copyCap →
    ∀ (selected : Fin J) (parity : Fin J → ℕ) (parity' : Fin J' → ℕ),
      ArithmeticTools.TwoSlopesTableBound.{0, 0} n q ℓ c d hq selected
        (fun j v => conjugatePow (parity j) (cellC v))
        (fun j v => conjugatePow (parity' j) (cellD v))
        zeta constant

/-! ## The changed local theorem -/

/-- Paper: Theorem `b:local-window` with the "Changes to local elimination for two readouts"
(`integer-fixed.tex`), in the cell form of Lemma `b:z1-cells`, at a fixed admissible
`ε` with fixed caps `cubeCap`, `copyCap` for the cube dimension and the numbers of retained
copies ("This number and the counts of offsets are bounded independently of `p,p'` because the
model was fixed first").

For multipliers `c > d ≥ 1`, coprime to each other and to every base (in the application
`c = p^s`, `d = p'^s` or `c = p`, `d = p'`), and for a fixed retained exponent `ζ` and constant:
there are a gain and a constant such that for every large `N`, every grid, all cell tables of
modulus at most one on the actual cells whose retained `c`- and `d`-tables pass
`DilTwoRetainedTest`, every finite data measure satisfying the tests for the model
(`DilTwoHypotheses`), all constants added before the digit extraction and every data-only
amplitude of modulus at most one, the data integral of the two-readout inner means is at most
`constant · Q^{-gain}`. -/
def DilTwoLocalConclusionAt {shape : LocalShape} (fixed : LocalFixed shape) (epsilon : ℝ)
    (cubeCap copyCap : ℕ) : Prop :=
  ∀ c d : ℕ, 1 ≤ d → d < c → Nat.Coprime c d →
    (∀ a : Fin shape.baseCount, Nat.Coprime c (shape.base a) ∧ Nat.Coprime d (shape.base a)) →
  ∀ zeta retainedConstant : ℝ, 0 < zeta → 0 ≤ retainedConstant →
  ∃ gain constant : ℝ, 0 < gain ∧ 0 < constant ∧
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed epsilon N)
      (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ),
      (∀ j ∈ originalFullWindows fixed epsilon N, ∀ v,
        v < localBaseRadix fixed epsilon N j.1.2.1 → ‖tableC j v‖ ≤ 1 ∧ ‖tableD j v‖ ≤ 1) →
      DilTwoRetainedTest (shape.base fixed.reference.2.1) (dilTwoRadixExponent fixed epsilon N)
        c d (shape.base_ge_two fixed.reference.2.1)
        (tableC ⟨fixed.reference, grid.retainedHeight⟩)
        (tableD ⟨fixed.reference, grid.retainedHeight⟩) cubeCap copyCap
        zeta retainedConstant →
      ∀ (count : ℕ) (data : LocalData shape count), DilTwoHypotheses grid data →
      ∀ (shiftC shiftD : Fin count → LocalLabel shape → ℝ) (amplitude : Fin count → ℂ),
        (∀ index, ‖amplitude index‖ ≤ 1) →
        dilTwoContractionQuantity fixed epsilon N c d tableC tableD data shiftC shiftD
            amplitude ≤
          constant * (localRadix fixed epsilon N : ℝ) ^ (-gain)

/-- Paper: the local window theorem for two readouts `cU`, `dU` of one model `U`
(`integer-fixed.tex`, "A pure power plus a constant" and "Changes to local elimination for two
readouts"; Theorem `b:local-window`; Lemma `b:two-slopes` as closing tool).

The shape of the paper: one group (one model), one label per base ("a single label per base"),
the retained set is the reference label alone ("There is one retained model and (iv) is empty").
For every positive cap there is an admissible `ε ≤ cap` ("Choose `ε_0` by the tree … decreased
to at most …") with caps for the cube dimension and the copy counts, at which
`DilTwoLocalConclusionAt` holds. -/
def DilTwoReadoutLocalStatement : Prop :=
  ∀ (shape : LocalShape) (fixed : LocalFixed shape),
    shape.groups = 1 → (∀ a, shape.positionCount a = 1) → fixed.retained = {fixed.reference} →
    ∀ cap : ℝ, 0 < cap →
      ∃ (epsilon : ℝ) (cubeCap copyCap : ℕ), 0 < epsilon ∧ epsilon ≤ cap ∧
        DilTwoLocalConclusionAt fixed epsilon cubeCap copyCap

/-! ## Two-readout translations -/

/-- A fixed two-readout local configuration type: one-group shape with one label per base and the
reference as the only retained label, an admissible `ε` and the caps of the local theorem. -/
structure DilTwoTemplate where
  shape : LocalShape
  fixed : LocalFixed shape
  groups_eq : shape.groups = 1
  positionCount_eq : ∀ a, shape.positionCount a = 1
  retained_eq : fixed.retained = {fixed.reference}
  epsilon : ℝ
  epsilon_pos : 0 < epsilon
  cubeCap : ℕ
  copyCap : ℕ

/-- A verified two-readout configuration at one scale: grid, data measure, the tests for the
model, and the constants added before the digit extraction ("The term `C+b_a` only adds a
constant at each argument"). -/
structure DilTwoConfiguration (template : DilTwoTemplate) (X scalePower : ℝ) where
  scale : ℝ
  scale_ge_two : 2 ≤ scale
  scale_lower : X ^ scalePower ≤ scale
  grid : LocalGrid template.fixed template.epsilon scale
  count : ℕ
  data : LocalData template.shape count
  tests : DilTwoHypotheses grid data
  shiftC : Fin count → LocalLabel template.shape → ℝ
  shiftD : Fin count → LocalLabel template.shape → ℝ

/-- An exact finite cell expansion on a two-readout configuration: every term has a `c`-table and
a `d`-table on all windows, of modulus at most one, whose retained tables pass
`DilTwoRetainedTest`; the coefficients depend on the data only and have bounded total mass. -/
structure DilTwoSubstitution {template : DilTwoTemplate} {X scalePower : ℝ}
    (configuration : DilTwoConfiguration template X scalePower) (c d termCap : ℕ)
    (coefficientBound zeta retainedConstant : ℝ) where
  termCount : ℕ
  termCount_le : termCount ≤ termCap
  tableC : Fin termCount → OriginalWindowIndex template.shape → ℕ → ℂ
  tableD : Fin termCount → OriginalWindowIndex template.shape → ℕ → ℂ
  table_bounded : ∀ term j v,
    v < localBaseRadix template.fixed template.epsilon configuration.scale j.1.2.1 →
      ‖tableC term j v‖ ≤ 1 ∧ ‖tableD term j v‖ ≤ 1
  coefficient : Fin termCount → Fin configuration.count → ℂ
  coefficient_mass : ∀ index, ∑ term, ‖coefficient term index‖ ≤ coefficientBound
  translated : Fin configuration.count → Fin (localOuterLength configuration.scale) →
    Fin (localInnerLength template.fixed template.epsilon configuration.scale) → ℂ
  exact_expansion : ∀ index x t,
    translated index x t =
      ∑ term, coefficient term index *
        (e ((configuration.data.datum index).twist.eval
          ((x.val : ℝ) + ((configuration.data.datum index).step : ℝ) * (t.val : ℝ))) *
        dilTwoWindowProduct template.fixed template.epsilon configuration.scale c d
          (tableC term) (tableD term) (configuration.data.datum index)
          (configuration.shiftC index) (configuration.shiftD index) x.val t.val)
  retained : ∀ term,
    DilTwoRetainedTest (template.shape.base template.fixed.reference.2.1)
      (dilTwoRadixExponent template.fixed template.epsilon configuration.scale) c d
      (template.shape.base_ge_two template.fixed.reference.2.1)
      (tableC term ⟨template.fixed.reference, configuration.grid.retainedHeight⟩)
      (tableD term ⟨template.fixed.reference, configuration.grid.retainedHeight⟩)
      template.cubeCap template.copyCap zeta retainedConstant

/-- The complete original weighted mean of a two-readout substitution. -/
def dilTwoSubstitutionMean {template : DilTwoTemplate} {X scalePower : ℝ}
    {configuration : DilTwoConfiguration template X scalePower} {c d termCap : ℕ}
    {coefficientBound zeta retainedConstant : ℝ}
    (substitution : DilTwoSubstitution configuration c d termCap coefficientBound zeta
      retainedConstant) : ℂ :=
  ∑ index, (configuration.data.mass index : ℂ) *
    ((∑ x : Fin (localOuterLength configuration.scale),
      ∑ t : Fin (localInnerLength template.fixed template.epsilon configuration.scale),
        substitution.translated index x t) /
      ((localOuterLength configuration.scale : ℂ) *
        (localInnerLength template.fixed template.epsilon configuration.scale : ℂ)))

/-- A bounded number of exact two-readout cell expansions approximating a source scalar, up to
the already estimated translation error. The fixed parameters are those of `CmpParameters`. -/
structure DilTwoTranslation {templateCount : ℕ} (templates : Fin templateCount → DilTwoTemplate)
    (c d : ℕ) (parameters : CmpParameters) (X : ℝ) (source : ℂ) where
  pieceCount : ℕ
  pieceCount_le : pieceCount ≤ parameters.configurationCap
  templateIndex : Fin pieceCount → Fin templateCount
  configuration : ∀ piece,
    DilTwoConfiguration (templates (templateIndex piece)) X parameters.scalePower
  substitution : ∀ piece,
    DilTwoSubstitution (configuration piece) c d parameters.termCap parameters.constant
      parameters.retainedPower parameters.constant
  translation_error :
    ‖source - ∑ piece, dilTwoSubstitutionMean (substitution piece)‖ ≤
      parameters.constant * X ^ (-parameters.errorPower)

end GelfondSarnak.AutomaticOrbits
