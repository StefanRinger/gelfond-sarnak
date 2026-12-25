module

public import GelfondSarnak.Local.AffineOriginalDraw
public import GelfondSarnak.Local.OriginalWindowFactors
public import GelfondSarnak.Local.UpperAllocation

@[expose] public section

/-! # The affine stage selects laws with the actual mixed-test offset property -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets Drawing

/-- Paper: b:sp-upperdraw. Membership in the original upper
population supplies exactly the strict lower and closed upper height bounds. -/
theorem originalUpperWindow_heights {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) (j : OriginalWindowIndex shape)
    (hj : j ∈ originalUpperWindows grid) :
    grid.lowerHeight j.1.2.1 < j.2 ∧ j.2 ≤ localUpperHeight fixed epsilon N j.1.2.1 := by
  simpa only [originalUpperWindows, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Ioc] using hj

/-- The selected affine original law retains both the cancellation
support and the mixed-test offset estimate in its defining specification. -/
def selectedAffineOriginalLaw {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) (datum : LocalDatum shape)
    (hs : shape.degree = 1) (hroot : LocalRootTests grid datum)
    (hQ : 4 ≤ localRadix fixed epsilon N)
    (j : OriginalWindowIndex shape) (hj : j ∈ originalUpperWindows grid) :
    FiniteLaw (AffineOriginalDrawSample fixed epsilon N) :=
  (local_affine_original_draw grid datum hs hroot hQ j.1.1 j.1.2.1 j.2
    (originalUpperWindow_heights grid j hj).1 (originalUpperWindow_heights grid j hj).2).choose

/-- Paper: b:sp-upperdraw. The genuinely selected affine law
has the original support-return estimate at its original upper slope. -/
theorem selectedAffineOriginalLaw_support {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) (datum : LocalDatum shape)
    (hs : shape.degree = 1) (hroot : LocalRootTests grid datum)
    (hQ : 4 ≤ localRadix fixed epsilon N) (j : OriginalWindowIndex shape)
    (hj : j ∈ originalUpperWindows grid)
    (p p' : AffineOriginalDrawSample fixed epsilon N)
    (hp : 0 < (selectedAffineOriginalLaw grid datum hs hroot hQ j hj).weight p)
    (hp' : 0 < (selectedAffineOriginalLaw grid datum hs hroot hQ j hj).weight p') :
    circleNorm (((p.val : ℝ) - p'.val) *
      (datum.leading j.1.1 / (localBaseRadix fixed epsilon N j.1.2.1 : ℝ) ^ j.2)) ≤
      2 / (localRadix fixed epsilon N : ℝ) ^ 2 :=
  (local_affine_original_draw grid datum hs hroot hQ j.1.1 j.1.2.1 j.2
    (originalUpperWindow_heights grid j hj).1 (originalUpperWindow_heights grid j hj).2).choose_spec.1 p p' hp hp'

/-- Paper: b:sp-upperdraw, b:sp-base. This is the offset estimate
for the very same selected affine law, including arbitrary lower
coefficients, original base points and reference offsets. -/
theorem selectedAffineOriginalLaw_offset {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) (datum : LocalDatum shape)
    (hs : shape.degree = 1) (hroot : LocalRootTests grid datum)
    (hQ : 4 ≤ localRadix fixed epsilon N) (j : OriginalWindowIndex shape)
    (hj : j ∈ originalUpperWindows grid)
    (label : LocalLabel shape) (hlabel : label ∈ fixed.retained)
    (start referenceValue : ℝ) (arc : ArcSet) :
    |(selectedAffineOriginalLaw grid datum hs hroot hQ j hj).real (fun p =>
      if ((((datum.polynomial label).eval (start + (p.val : ℝ)) - referenceValue) /
        grid.targetModulus : ℝ) : UnitAddCircle) ∈ arc.carrier then 1 else 0) - arc.length| ≤
      5 * (localRadix fixed epsilon N : ℝ) ^ (-(4 : ℝ)) :=
  (local_affine_original_draw grid datum hs hroot hQ j.1.1 j.1.2.1 j.2
    (originalUpperWindow_heights grid j hj).1 (originalUpperWindow_heights grid j hj).2).choose_spec.2.2
    label hlabel start referenceValue arc

/-- Every direction, including unused twist directions, is given a
genuine original affine law with its mixed-test offset guarantee. -/
def affineOriginalFamily {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) (datum : LocalDatum shape)
    (hs : shape.degree = 1) (hroot : LocalRootTests grid datum)
    (hQ : 4 ≤ localRadix fixed epsilon N) (a : ℕ)
    (fallback : OriginalWindowIndex shape) (hfallback : fallback ∈ originalUpperWindows grid) :
    Fin a → FiniteLaw (AffineOriginalDrawSample fixed epsilon N) :=
  allocatedUpperFamily (originalUpperWindows grid) a
    (fun j hj => selectedAffineOriginalLaw grid datum hs hroot hQ j hj)
    (selectedAffineOriginalLaw grid datum hs hroot hQ fallback hfallback)

/-- Paper: b:sp-iteration. Each ordinary affine upper window
is assigned its own genuine original mixed-test drawing law. -/
theorem affineOriginalFamily_assigned {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) (datum : LocalDatum shape)
    (hs : shape.degree = 1) (hroot : LocalRootTests grid datum)
    (hQ : 4 ≤ localRadix fixed epsilon N) {a : ℕ} (ha : 0 < a)
    (hcard : (originalUpperWindows grid).card ≤ a)
    (fallback : OriginalWindowIndex shape) (hfallback : fallback ∈ originalUpperWindows grid)
    (j : OriginalWindowIndex shape) (hj : j ∈ originalUpperWindows grid) :
    affineOriginalFamily grid datum hs hroot hQ a fallback hfallback
      (allocatedUpperDirection (originalUpperWindows grid) ha hcard j) =
      selectedAffineOriginalLaw grid datum hs hroot hQ j hj :=
  allocatedUpperFamily_assigned _ ha hcard _ _ j hj

/-- Paper: b:sp-iteration. Ordinary and padding affine directions
all retain a genuine selected original law; no arbitrary fallback is used. -/
theorem affineOriginalFamily_is_selected {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) (datum : LocalDatum shape)
    (hs : shape.degree = 1) (hroot : LocalRootTests grid datum)
    (hQ : 4 ≤ localRadix fixed epsilon N) {a : ℕ}
    (fallback : OriginalWindowIndex shape) (hfallback : fallback ∈ originalUpperWindows grid)
    (i : Fin a) : ∃ j, ∃ hj : j ∈ originalUpperWindows grid,
      affineOriginalFamily grid datum hs hroot hQ a fallback hfallback i =
        selectedAffineOriginalLaw grid datum hs hroot hQ j hj := by
  unfold affineOriginalFamily allocatedUpperFamily
  split_ifs with hi
  · exact ⟨_, (originalUpperWindows grid).equivFin.symm ⟨i.val, hi⟩ |>.property, rfl⟩
  · exact ⟨fallback, hfallback, rfl⟩

/-- Paper: b:sp-base. Every actually allocated affine direction
has the original offset discrepancy, including all extra twist directions. -/
theorem affineOriginalFamily_offset {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) (datum : LocalDatum shape)
    (hs : shape.degree = 1) (hroot : LocalRootTests grid datum)
    (hQ : 4 ≤ localRadix fixed epsilon N) {a : ℕ}
    (fallback : OriginalWindowIndex shape) (hfallback : fallback ∈ originalUpperWindows grid)
    (i : Fin a) (label : LocalLabel shape) (hlabel : label ∈ fixed.retained)
    (start referenceValue : ℝ) (arc : ArcSet) :
    |(affineOriginalFamily grid datum hs hroot hQ a fallback hfallback i).real (fun p =>
      if ((((datum.polynomial label).eval (start + (p.val : ℝ)) - referenceValue) /
        grid.targetModulus : ℝ) : UnitAddCircle) ∈ arc.carrier then 1 else 0) - arc.length| ≤
      5 * (localRadix fixed epsilon N : ℝ) ^ (-(4 : ℝ)) := by
  obtain ⟨j, hj, heq⟩ := affineOriginalFamily_is_selected grid datum hs hroot hQ fallback hfallback i
  rw [heq]
  exact selectedAffineOriginalLaw_offset grid datum hs hroot hQ j hj label hlabel start referenceValue arc

/-- Paper: b:sp-iteration. The same chosen affine law gives the
required return for every nonzero sample of the full original pair product. -/
theorem selectedAffineOriginalLaw_list_support {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) (datum : LocalDatum shape)
    (hs : shape.degree = 1) (hroot : LocalRootTests grid datum)
    (hQ : 4 ≤ localRadix fixed epsilon N) (j : OriginalWindowIndex shape)
    (hj : j ∈ originalUpperWindows grid)
    (laws : List (FiniteLaw (AffineOriginalDrawSample fixed epsilon N))) (direction : Fin laws.length)
    (hlaw : laws.get direction = selectedAffineOriginalLaw grid datum hs hroot hQ j hj)
    (draw : DrawSamples (localRadix fixed epsilon N ^ 200) laws.length)
    (hdraw : (drawProductLaw laws).weight draw ≠ 0) :
    circleNorm ((drawVector draw direction : ℝ) *
      (datum.leading j.1.1 / (localBaseRadix fixed epsilon N j.1.2.1 : ℝ) ^ j.2)) ≤
      2 / (localRadix fixed epsilon N : ℝ) ^ 2 := by
  have hpair := drawProductLaw_coordinate_support laws draw hdraw direction
  rw [hlaw] at hpair
  have hp := lt_of_le_of_ne ((selectedAffineOriginalLaw grid datum hs hroot hQ j hj).nonneg
    (drawPairVector draw direction).1) hpair.1.symm
  have hp' := lt_of_le_of_ne ((selectedAffineOriginalLaw grid datum hs hroot hQ j hj).nonneg
    (drawPairVector draw direction).2) hpair.2.symm
  have h := selectedAffineOriginalLaw_support grid datum hs hroot hQ j hj _ _ hp hp'
  rw [drawVector_eq_pairVector]
  simpa only [drawDifference, drawStep, Int.cast_sub, Int.cast_add, Int.cast_natCast,
    Int.cast_one, add_sub_add_right_eq_sub] using h

/-- Paper: b:sp-base. Every nonzero original affine cube pattern
has its original marginal under the very same independent pair laws that
are used for upper elimination. No separate law is substituted. -/
theorem affineOriginalFamily_pair_offset {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) (datum : LocalDatum shape)
    (hs : shape.degree = 1) (hroot : LocalRootTests grid datum)
    (hQ : 4 ≤ localRadix fixed epsilon N) {a : ℕ}
    (fallback : OriginalWindowIndex shape) (hfallback : fallback ∈ originalUpperWindows grid)
    (mask : Finset (Fin a)) (hmask : mask.Nonempty)
    (label : LocalLabel shape) (hlabel : label ∈ fixed.retained)
    (start referenceValue : ℝ) (arc : ArcSet) :
    (FiniteLaw.independent (fun i =>
      (affineOriginalFamily grid datum hs hroot hQ a fallback hfallback i).prod
        (affineOriginalFamily grid datum hs hroot hQ a fallback hfallback i))).real
      (fun draw => if ((((datum.polynomial label).eval (start + cubePairShift mask draw) - referenceValue) /
        grid.targetModulus : ℝ) : UnitAddCircle) ∈ arc.carrier then 1 else 0) ≤
      arc.length + 5 * (localRadix fixed epsilon N : ℝ) ^ (-(4 : ℝ)) := by
  obtain ⟨i, hi⟩ := hmask
  have h := independent_pair_offset_bound
    (affineOriginalFamily grid datum hs hroot hQ a fallback hfallback)
    mask i hi (datum.polynomial label) start 1 referenceValue grid.targetModulus arc
    (arc.length + 5 * (localRadix fixed epsilon N : ℝ) ^ (-(4 : ℝ))) (fun base => by
      have hd := affineOriginalFamily_offset grid datum hs hroot hQ fallback hfallback i label hlabel base referenceValue arc
      have hb := (abs_le.mp hd).2
      simp only [one_mul]
      linarith)
  simpa only [one_mul] using h

end GelfondSarnak.Local
