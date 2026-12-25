module

public import GelfondSarnak.Targets.Common
public import GelfondSarnak.Foundation.Defect

@[expose] public section

/-!
# The full local multigrid target

This file spells out all four tests in the local theorem. In particular,
the data integration remains outside the complex norm, the scale is real,
the original offset marginals are unconditional, and no restriction is put
on the translation step or on the lower polynomial and twist coefficients.
-/

set_option autoImplicit false

open scoped BigOperators

namespace GelfondSarnak
namespace Targets

noncomputable section

/-- The finite index shape of the local window theorem. Repeated bases are permitted. -/
structure LocalShape where
  degree : ℕ
  degree_pos : 1 ≤ degree
  twistDegree : ℕ
  groups : ℕ
  groups_one_or_two : groups = 1 ∨ groups = 2
  baseCount : ℕ
  baseCount_pos : 1 ≤ baseCount
  base : Fin baseCount → ℕ
  base_ge_two : ∀ a, 2 ≤ base a
  positionCount : Fin baseCount → ℕ
  positionCount_pos : ∀ a, 1 ≤ positionCount a

/-- A group, a base, and a position label in that base. -/
abbrev LocalLabel (shape : LocalShape) :=
  Fin shape.groups × (Σ a : Fin shape.baseCount, Fin (shape.positionCount a))

/-- Fixed parameters chosen before the local constants and the digit weights. -/
structure LocalFixed (shape : LocalShape) where
  heightScale : Fin shape.baseCount → ℝ
  heightScale_pos : ∀ a, 0 < heightScale a
  windowLength : ℝ
  windowLength_large : ∀ a, heightScale a + 1 < windowLength
  testPower : ℝ
  testPower_pos : 0 < testPower
  testPower_le : testPower ≤ 1 / 10
  reference : LocalLabel shape
  reference_last_group : reference.1.val + 1 = shape.groups
  retained : Finset (LocalLabel shape)
  reference_mem : reference ∈ retained
  retained_group_base : ∀ label ∈ retained,
    label.1 = reference.1 ∧ label.2.1 = reference.2.1
  massBound : ℝ
  massBound_pos : 0 < massBound
  badBound : ℝ
  badBound_pos : 0 < badBound
  offsetBound : ℝ
  offsetBound_pos : 0 < offsetBound

/-- The parameter `lambda_*` used by the non-affine tree. -/
def LocalFixed.lambdaStar {shape : LocalShape} (fixed : LocalFixed shape) : ℝ :=
  fixed.testPower / (100 * (shape.degree : ℝ))

/-- The parameter `kappa` used by the non-affine tree. -/
def LocalFixed.kappa {shape : LocalShape} (fixed : LocalFixed shape) : ℝ :=
  fixed.lambdaStar / (2 : ℝ) ^ shape.degree

/-- The selected window radix. At the positive scales in the local window theorem the
integer exponent is nonnegative, so `toNat` retains the exact floor. -/
def localRadix {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) : ℕ :=
  shape.base fixed.reference.2.1 ^
    (Int.floor (epsilon * (Real.log N /
      Real.log (shape.base fixed.reference.2.1 : ℝ)))).toNat

/-- The radix in each base. -/
def localBaseRadix {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) (a : Fin shape.baseCount) : ℕ :=
  shape.base a ^ (Int.floor (Real.log (localRadix fixed epsilon N : ℝ) /
    Real.log (shape.base a : ℝ))).toNat

/-- The number of windows retained in the periodic product for each base. -/
def localUpperHeight {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) (a : Fin shape.baseCount) : ℕ :=
  (Int.ceil (fixed.windowLength * (Real.log N /
    Real.log (localBaseRadix fixed epsilon N a : ℝ)))).toNat

/-- The number of outer integer samples at real local scale `N`. -/
def localOuterLength (N : ℝ) : ℕ := (Int.floor (N ^ 2)).toNat

/-- The number of inner samples, exactly `Q^300`. -/
def localInnerLength {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) : ℕ :=
  localRadix fixed epsilon N ^ 300

/-- The lower heights and common modulus are fixed across all data points,
but may vary with the scale and the digit weights. -/
structure LocalGrid {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) where
  lowerHeight : Fin shape.baseCount → ℕ
  lowerHeight_pos : ∀ a, 1 ≤ lowerHeight a
  lowerHeight_near : ∀ a,
    |(lowerHeight a : ℝ) - fixed.heightScale a *
      (Real.log N / Real.log (localBaseRadix fixed epsilon N a : ℝ))| ≤
        (shape.degree : ℝ) + 5
  retainedHeight : ℕ
  retainedHeight_pos : 1 ≤ retainedHeight
  retainedHeight_le : retainedHeight ≤ lowerHeight fixed.reference.2.1
  commonModulus : ℕ
  commonModulus_pos : 1 ≤ commonModulus
  lowerModulus_dvd : ∀ a,
    localBaseRadix fixed epsilon N a ^ lowerHeight a ∣ commonModulus

/-- The selected lower modulus `T_*`. -/
def LocalGrid.targetModulus {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) : ℕ :=
  localRadix fixed epsilon N ^ grid.retainedHeight

/-- The polynomial data at a single point of the outer data measure. -/
structure LocalDatum (shape : LocalShape) where
  polynomial : LocalLabel shape → Polynomial ℝ
  exactDegree : ∀ label, (polynomial label).natDegree = shape.degree
  leading : Fin shape.groups → ℝ
  leading_eq : ∀ label, (polynomial label).leadingCoeff = leading label.1
  step : ℕ
  step_pos : 1 ≤ step
  returnModulus : ℕ
  returnModulus_pos : 1 ≤ returnModulus
  twist : Polynomial ℝ
  twistDegree_le : twist.natDegree ≤ shape.twistDegree

/-- An arbitrary finite nonnegative data measure. It need not have total mass
one; it may be empty or have zero weights. -/
structure LocalData (shape : LocalShape) (count : ℕ) where
  mass : Fin count → ℝ
  mass_nonneg : ∀ index, 0 ≤ mass index
  datum : Fin count → LocalDatum shape

/-- One general strongly additive weight for each base and position. Only the
entries below the corresponding base will ever be read. -/
abbrev LocalWeights (shape : LocalShape) :=
  (a : Fin shape.baseCount) → Fin (shape.positionCount a) → ℕ → ℝ

/-- The data-dependent slopes occurring in both the second and third tests. -/
abbrev LocalSlopes (shape : LocalShape) (count : ℕ) (N : ℝ) :=
  Fin count → Fin (localOuterLength N) → LocalLabel shape → ℝ

/-- The expression tested at the root of the local parameter tree. -/
def localRootExpression {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    (datum : LocalDatum shape) (group : Fin shape.groups)
    (a : Fin shape.baseCount) (height : ℕ) (k l : ℤ) : ℝ :=
  (datum.returnModulus : ℝ) ^ shape.degree *
    ((k : ℝ) * datum.leading group /
        (localBaseRadix fixed epsilon N a : ℝ) ^ height +
      (l : ℝ) * datum.leading fixed.reference.1 /
        (grid.targetModulus : ℝ))

/-- Paper: b:sp-root. All mixed root tests, with the separate affine
frequency range and the permitted zero value of the first frequency. -/
def LocalRootTests {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    (datum : LocalDatum shape) : Prop :=
  if shape.degree = 1 then
    datum.returnModulus = 1 ∧
    ∀ (group : Fin shape.groups) (a : Fin shape.baseCount) (height : ℕ),
      grid.lowerHeight a < height → height ≤ localUpperHeight fixed epsilon N a →
      ∀ k l : ℤ,
        |(k : ℝ)| ≤ (localRadix fixed epsilon N : ℝ) ^ 30 →
        1 ≤ |(l : ℝ)| → |(l : ℝ)| ≤ (localRadix fixed epsilon N : ℝ) ^ 30 →
        ((localRadix fixed epsilon N : ℝ) ^ 100)⁻¹ ≤
          circleNorm (localRootExpression grid datum group a height k l)
  else
    ∀ (group : Fin shape.groups) (a : Fin shape.baseCount) (height : ℕ),
      grid.lowerHeight a < height → height ≤ localUpperHeight fixed epsilon N a →
      ∀ k l : ℤ,
        |(k : ℝ)| ≤ Real.rpow N fixed.testPower →
        1 ≤ |(l : ℝ)| → |(l : ℝ)| ≤ Real.rpow N fixed.testPower →
        Real.rpow N (-(1 / 2 : ℝ)) ≤
          circleNorm (localRootExpression grid datum group a height k l)

/-- Paper: b:sp-lowform. Real congruence means an integer multiple of
`M_0`; the small remainder is bounded on the entire real interval. -/
def LocalAffineForm {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    {count : ℕ} (data : LocalData shape count) (slopes : LocalSlopes shape count N) : Prop :=
  ∀ index : Fin count, 0 < data.mass index →
    ∀ x : Fin (localOuterLength N),
      (∀ label ∈ fixed.retained, slopes index x label = slopes index x fixed.reference) ∧
      ∀ z : ℤ, |(z : ℝ)| ≤ 2 * N ^ 2 →
        Int.ModEq ((data.datum index).returnModulus : ℤ) z (x.val : ℤ) →
        ∀ label : LocalLabel shape,
          ∃ remainder : Polynomial ℝ,
            remainder.natDegree ≤ shape.degree ∧
            (∀ t : ℤ, |(t : ℝ)| ≤ 3 * (localInnerLength fixed epsilon N : ℝ) →
              ∃ multiple : ℤ,
                ((data.datum index).polynomial label).eval
                    ((z : ℝ) + ((data.datum index).step : ℝ) * (t : ℝ)) =
                  ((data.datum index).polynomial label).eval (z : ℝ) +
                    slopes index x label * (t : ℝ) + remainder.eval (t : ℝ) +
                    (multiple : ℝ) * (grid.commonModulus : ℝ)) ∧
            (∀ u : ℝ, |u| ≤ 3 * (localInnerLength fixed epsilon N : ℝ) →
              |remainder.eval u| ≤ ((localRadix fixed epsilon N : ℝ) ^ 10)⁻¹)

/-- Whether a lower pair is among the retained labels and within eight
heights of the selected height. The difference is an integer difference. -/
def LocalNear {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    (label : LocalLabel shape) (height : ℕ) : Prop :=
  label ∈ fixed.retained ∧ |(height : ℤ) - (grid.retainedHeight : ℤ)| ≤ 8

/-- The mass of a finite event under the original data measure and uniform
outer sample. No conditional or reweighted offset law is used. -/
def localEventMass {shape : LocalShape} {count : ℕ} (data : LocalData shape count)
    (N : ℝ) (event : Finset (Fin count × Fin (localOuterLength N))) : ℝ :=
  ∑ index : Fin count, data.mass index *
    ((∑ x : Fin (localOuterLength N), if (index, x) ∈ event then (1 : ℝ) else 0) /
      (localOuterLength N : ℝ))

/-- Paper: b:sp-marg, b:sp-mix. All lower slope tests hold outside one
original-measure event, simultaneously in every lower label and height. -/
def LocalSlopeTests {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    {count : ℕ} (data : LocalData shape count) (slopes : LocalSlopes shape count N) : Prop :=
  ∃ event : Finset (Fin count × Fin (localOuterLength N)),
    localEventMass data N event ≤ fixed.badBound / (localRadix fixed epsilon N : ℝ) ∧
    ∀ (index : Fin count), 0 < data.mass index →
      ∀ x : Fin (localOuterLength N), (index, x) ∉ event →
      ∀ (label : LocalLabel shape) (height : ℕ),
        1 ≤ height → height ≤ grid.lowerHeight label.2.1 →
        (LocalNear grid label height → ∀ k : ℤ,
          1 ≤ |(k : ℝ)| → |(k : ℝ)| ≤ (localRadix fixed epsilon N : ℝ) ^ 30 →
          ((localRadix fixed epsilon N : ℝ) ^ 40)⁻¹ ≤
            circleNorm ((k : ℝ) * slopes index x label /
              (localBaseRadix fixed epsilon N label.2.1 : ℝ) ^ height)) ∧
        (¬ LocalNear grid label height → ∀ k l : ℤ,
          1 ≤ |(k : ℝ)| → |(k : ℝ)| ≤ (localRadix fixed epsilon N : ℝ) ^ 8 →
          1 ≤ |(l : ℝ)| → |(l : ℝ)| ≤ (localRadix fixed epsilon N : ℝ) ^ 8 →
          ((localRadix fixed epsilon N : ℝ) ^ 50)⁻¹ ≤
            circleNorm ((k : ℝ) * slopes index x label /
                (localBaseRadix fixed epsilon N label.2.1 : ℝ) ^ height +
              (l : ℝ) * slopes index x fixed.reference / (grid.targetModulus : ℝ)))

/-- The original one-offset mass in a half-open circle arc. -/
def localOffsetMass {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    {count : ℕ} (data : LocalData shape count) (label : LocalLabel shape)
    (arc : CircleArc) : ℝ := by
  classical
  exact ∑ index : Fin count, data.mass index *
    ((∑ x : Fin (localOuterLength N),
      if arc.contains ((((data.datum index).polynomial label).eval (x.val : ℝ) -
          ((data.datum index).polynomial fixed.reference).eval (x.val : ℝ)) /
          (grid.targetModulus : ℝ)) then (1 : ℝ) else 0) /
      (localOuterLength N : ℝ))

/-- Paper: b:sp-base. Only the unconditional, original offset marginals
are assumed; the reference label itself is excluded. -/
def LocalOffsetTests {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    {count : ℕ} (data : LocalData shape count) : Prop :=
  ∀ label ∈ fixed.retained, label ≠ fixed.reference → ∀ arc : CircleArc,
    localOffsetMass grid data label arc ≤
      fixed.offsetBound * (arc.length + ((localRadix fixed epsilon N : ℝ) ^ 3)⁻¹)

/-- The four local tests and the explicit bounds for the original data mass.
The same chosen slopes occur in the affine and lower-slope tests. -/
def LocalHypotheses {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    {count : ℕ} (data : LocalData shape count) : Prop :=
  (∑ index : Fin count, data.mass index) ≤ fixed.massBound ∧
  (∀ index : Fin count, 0 < data.mass index →
    ((data.datum index).returnModulus : ℝ) ≤ Real.rpow N (19 / 25 : ℝ) ∧
      LocalRootTests grid (data.datum index)) ∧
  (∃ slopes : LocalSlopes shape count N,
    LocalAffineForm grid data slopes ∧ LocalSlopeTests grid data slopes) ∧
  LocalOffsetTests grid data

/-- The local product of all signed windows at a pair of integer samples. -/
def localWindowProduct {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) (weights : LocalWeights shape) (datum : LocalDatum shape)
    (x t : ℕ) : ℂ :=
  ∏ label : LocalLabel shape,
    ∏ height ∈ Finset.Icc 1 (localUpperHeight fixed epsilon N label.2.1),
      digitWindow (shape.base label.2.1) (localBaseRadix fixed epsilon N label.2.1)
        (fun digit => (-1 : ℝ) ^ label.1.val * weights label.2.1 label.2.2 digit)
        (((datum.polynomial label).eval ((x : ℝ) + (datum.step : ℝ) * (t : ℝ))) /
          (localBaseRadix fixed epsilon N label.2.1 : ℝ) ^ height)

/-- The independent uniform mean in the two inner sample variables. -/
def localInnerMean {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) (weights : LocalWeights shape) (datum : LocalDatum shape) : ℂ :=
  (∑ x : Fin (localOuterLength N), ∑ t : Fin (localInnerLength fixed epsilon N),
    e (datum.twist.eval ((x.val : ℝ) + (datum.step : ℝ) * (t.val : ℝ))) *
      localWindowProduct fixed epsilon N weights datum x.val t.val) /
    ((localOuterLength N : ℂ) * (localInnerLength fixed epsilon N : ℂ))

/-- The data integral stays outside the complex norm. The extra amplitude
is data measurable and independent of both inner sample variables. -/
def localContractionQuantity {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) (weights : LocalWeights shape) {count : ℕ}
    (data : LocalData shape count) (amplitude : Fin count → ℂ) : ℝ :=
  ∑ index : Fin count, data.mass index *
    ‖amplitude index * localInnerMean fixed epsilon N weights (data.datum index)‖

/-- Paper: b:local-window, b:sp-loc. The constants and the threshold precede the
weights, all grid choices, and all finite data spaces. This is the complete local statement,
including the data-measurable unit-amplitude extension; it is proved in
`Local/LocalWindowTheorem.lean`.
-/
def LocalConclusion (shape : LocalShape) (fixed : LocalFixed shape) : Prop :=
  ∃ (epsilon c C : ℝ) (N₀ : ℕ),
    0 < epsilon ∧ 0 < c ∧ 0 < C ∧ 2 ≤ N₀ ∧
    ∀ N : ℝ, (N₀ : ℝ) ≤ N →
      (∀ a : Fin shape.baseCount, 4 ≤ localBaseRadix fixed epsilon N a) ∧
      ∀ (grid : LocalGrid fixed epsilon N) (weights : LocalWeights shape),
        (∀ (a : Fin shape.baseCount) (j : Fin (shape.positionCount a)), weights a j 0 = 0) →
        ∀ (count : ℕ) (data : LocalData shape count),
          LocalHypotheses grid data → ∀ amplitude : Fin count → ℂ,
            (∀ index, ‖amplitude index‖ ≤ 1) →
            localContractionQuantity fixed epsilon N weights data amplitude ≤
              C * Real.rpow (localRadix fixed epsilon N : ℝ)
                (-c * carryDefect (shape.base fixed.reference.2.1)
                  (weights fixed.reference.2.1 fixed.reference.2.2))

end
end Targets
end GelfondSarnak
