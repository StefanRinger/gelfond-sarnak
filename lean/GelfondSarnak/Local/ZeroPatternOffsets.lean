module

public import GelfondSarnak.Local.SubstitutionTheorem

@[expose] public section

/-! # The all-zero offset pattern under the original data and tree laws -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Local

open Classical Parameters Targets Filter
open scoped BigOperators

/-- The literal untranslated offset evaluated at any integer argument. -/
def originalOffsetAt {shape : LocalShape} {fixed : LocalFixed shape} {epsilon N : ℝ}
    (grid : LocalGrid fixed epsilon N) (datum : LocalDatum shape)
    (label : LocalLabel shape) (z : ℤ) : ℝ :=
  ((datum.polynomial label).eval (z : ℝ) -
    (datum.polynomial fixed.reference).eval (z : ℝ)) / grid.targetModulus

/-- The all-zero cube pattern keeps the two original polynomials at the same actual substituted
input. -/
def zeroPatternOffsetMass {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    {count : ℕ} (data : LocalData shape count)
    (hpos : ∀ k, 0 < originalInputLength fixed N k) (label : LocalLabel shape) (arc : CircleArc) : ℝ :=
  ∑ index, data.mass index * (originalTreeLaw fixed N hpos).real (fun v =>
    if arc.contains (originalOffsetAt grid (data.datum index) label
      (actualTreeTranslation fixed hs grid (data.datum index) (originalSampleInput fixed N v))) then 1 else 0)

/-- The same original mass restricted to any good event, without renormalization. -/
def zeroPatternRestrictedOffsetMass {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    {count : ℕ} (data : LocalData shape count)
    (hpos : ∀ k, 0 < originalInputLength fixed N k)
    (good : Fin count → OriginalTreeSample fixed N → Prop)
    (label : LocalLabel shape) (arc : CircleArc) : ℝ :=
  ∑ index, data.mass index * (originalTreeLaw fixed N hpos).real (fun v =>
    if good index v ∧ arc.contains (originalOffsetAt grid (data.datum index) label
      (actualTreeTranslation fixed hs grid (data.datum index) (originalSampleInput fixed N v))) then 1 else 0)

/-- Paper: b:sp-subs, b:sp-base. Undoing the complete actual substitution costs at most the original
total data mass times `Q^-4`, even for discontinuous arc indicators. -/
theorem eventually_zeroPatternOffsetMass_comparison {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (count : ℕ) (data : LocalData shape count),
      (∀ index, 0 < data.mass index →
        (data.datum index).returnModulus ≤ N ^ (19 / 25 : ℝ) ∧
        LocalRootTests grid (data.datum index)) →
      ∀ (hpos : ∀ k, 0 < originalInputLength fixed N k) (label : LocalLabel shape) (arc : CircleArc),
        zeroPatternOffsetMass fixed hs grid data hpos label arc ≤ localOffsetMass grid data label arc +
          (∑ index, data.mass index) * ((localRadix fixed (localEpsilon fixed) N : ℝ) ^ 4)⁻¹ := by
  filter_upwards [eventually_original_tree_substitution_real fixed hs] with N hsubs
  intro grid count data hroot hpos label arc
  have heach (index : Fin count) :
      data.mass index * (originalTreeLaw fixed N hpos).real (fun v =>
        if arc.contains (originalOffsetAt grid (data.datum index) label
          (actualTreeTranslation fixed hs grid (data.datum index) (originalSampleInput fixed N v))) then 1 else 0) ≤
      data.mass index *
        (((∑ z : Fin (localOuterLength N),
          if arc.contains (originalOffsetAt grid (data.datum index) label (z.val : ℤ)) then (1 : ℝ) else 0) /
          localOuterLength N) + ((localRadix fixed (localEpsilon fixed) N : ℝ) ^ 4)⁻¹) := by
    by_cases hz : data.mass index = 0
    · simp [hz]
    · have hp : 0 < data.mass index := lt_of_le_of_ne (data.mass_nonneg index) (Ne.symm hz)
      have h := hsubs grid (data.datum index) (hroot index hp).2 (hroot index hp).1 hpos
        (fun z => if arc.contains (originalOffsetAt grid (data.datum index) label z) then (1 : ℝ) else 0)
        (fun z => by split_ifs <;> norm_num)
      apply mul_le_mul_of_nonneg_left _ (data.mass_nonneg index)
      have hle := (abs_le.1 h).2
      linarith
  apply (Finset.sum_le_sum (fun index _ => heach index)).trans
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  apply le_of_eq
  congr 1

/-- Paper: b:sp-base. An arbitrary good-event restriction preserves the original all-zero-pattern
upper marginal mass, with no division by the good-event mass. -/
theorem zeroPatternRestrictedOffsetMass_le {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    {count : ℕ} (data : LocalData shape count)
    (hpos : ∀ k, 0 < originalInputLength fixed N k)
    (good : Fin count → OriginalTreeSample fixed N → Prop)
    (label : LocalLabel shape) (arc : CircleArc) :
    zeroPatternRestrictedOffsetMass fixed hs grid data hpos good label arc ≤
      zeroPatternOffsetMass fixed hs grid data hpos label arc := by
  apply Finset.sum_le_sum
  intro index _
  apply mul_le_mul_of_nonneg_left _ (data.mass_nonneg index)
  apply FiniteLaw.real_mono
  intro v
  split_ifs <;> simp_all

/-- Paper: b:sp-base, original offset marginals in b:local-window. The original unconditional offset
test controls the all-zero pattern after the true tree substitution and after any good-event
restriction. -/
theorem eventually_zeroPattern_original_marginal {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (count : ℕ) (data : LocalData shape count), LocalHypotheses grid data →
      ∀ (hpos : ∀ k, 0 < originalInputLength fixed N k)
      (good : Fin count → OriginalTreeSample fixed N → Prop)
      (label : LocalLabel shape), label ∈ fixed.retained → label ≠ fixed.reference → ∀ arc : CircleArc,
        zeroPatternRestrictedOffsetMass fixed hs grid data hpos good label arc ≤
          fixed.offsetBound * (arc.length + ((localRadix fixed (localEpsilon fixed) N : ℝ) ^ 3)⁻¹) +
          fixed.massBound * ((localRadix fixed (localEpsilon fixed) N : ℝ) ^ 4)⁻¹ := by
  filter_upwards [eventually_zeroPatternOffsetMass_comparison fixed hs] with N hcompare
  intro grid count data hh hpos good label hlabel hne arc
  apply (zeroPatternRestrictedOffsetMass_le fixed hs grid data hpos good label arc).trans
  apply (hcompare grid count data hh.2.1 hpos label arc).trans
  apply add_le_add (hh.2.2.2 label hlabel hne arc)
  exact mul_le_mul_of_nonneg_right hh.1 (by positivity)

end GelfondSarnak.Local
