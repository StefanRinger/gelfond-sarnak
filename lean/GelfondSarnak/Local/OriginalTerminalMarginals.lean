module

public import GelfondSarnak.Local.ModelLowerOffsets
public import GelfondSarnak.Local.OriginalTerminalUniformLaw
public import GelfondSarnak.Local.OffsetArcBudgets
public import GelfondSarnak.Local.OriginalLowerConclusion

@[expose] public section

/-! # Every literal terminal offset obeys the required original marginal bound -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GelfondSarnak.Local
open Classical Parameters Targets Drawing Probability Filter MeasureTheory Set
open scoped BigOperators

/-- Paper: b:sp-base. Under the complete genuine joint kernel, the zero-pattern offset has exactly
the original substituted marginal, even though its actual terminal input contains the full original
uniform history. -/
theorem originalTerminal_zero_mass {shape : LocalShape} (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree)
    {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N) (weights : LocalWeights shape)
    {count : ℕ} (data : LocalData shape count) (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
    (hpos : ∀ k, 0 < originalInputLength fixed N k)
    [MeasurableSpace (OriginalUpperHistory fixed N)] [MeasurableSingletonClass (OriginalUpperHistory fixed N)]
    (label : LocalLabel shape) (arc : CircleArc) :
    (originalExtendedMeasure data hpos (originalUpperJointKernel fixed hs grid weights data hQ)).real
      {p | arc.contains (originalTerminalOffset fixed hs grid weights (data.datum p.1) hQ
        (zeroUpperCopyIndex (originalUpperDirections fixed) (leafCount fixed)) label p.2.1 p.2.2)} =
      zeroPatternOffsetMass fixed hs grid data hpos label arc := by
  rw [originalExtendedMeasure_apply]
  simp only [Set.mem_setOf_eq, originalTerminalOffset_zero, originalUpperJointKernel,
    causalJointLaw_real, originalTerminalInput, FiniteLaw.real_const, UpperIterationModel.uniforms,
    originalUpperModel]
  with_unfolding_all unfold UpperIterationModel.uniforms
  with_unfolding_all simp only [FiniteLaw.real_const]
  unfold zeroPatternOffsetMass
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (data.mass i * ·)
  let F : OriginalTreeSample fixed N → ℝ := fun v => if arc.contains
    (originalOffsetAt grid (data.datum i) label
      (actualTreeTranslation fixed hs grid (data.datum i) (originalSampleInput fixed N v))) then 1 else 0
  apply Eq.trans ?_ (original_terminal_uniform_marginal fixed N hpos F)
  apply congrArg (originalTreeLaw fixed N hpos).real
  funext v
  apply congrArg (uniformHistoryLaw.{0,0} (fun _ => upperUniformLaw
    (originalUpperPoolLength fixed N) (originalUpperPoolLength_pos fixed N)) (leafCount fixed)).real
  funext u
  let model := originalUpperModel fixed hs grid weights (data.datum i) (originalSampleInput fixed N v) hQ
  let law := frozenDrawingLaw.{0,0,0,0} model.kernel (leafCount fixed) u
  apply Eq.trans ?_ (FiniteLaw.real_const law (F (originalReplaceLeaves fixed N v (originalUpperTerminalSample fixed N u))))
  apply congrArg law.real
  funext d
  exact ite_cond_congr rfl

/-- Paper: b:sp-base. The actual terminal zero-pattern offsets satisfy their original arc tests
under the unchanged complete measure and arbitrary good-event restriction. -/
theorem eventually_originalTerminal_zero_mass_bound {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (weights : LocalWeights shape) (count : ℕ) (data : LocalData shape count), LocalHypotheses grid data →
      ∀ (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N) (hpos : ∀ k, 0 < originalInputLength fixed N k)
        (_ : MeasurableSpace (OriginalUpperHistory fixed N)) (_ : MeasurableSingletonClass (OriginalUpperHistory fixed N))
        (good : Set (OriginalExtendedState fixed N count (OriginalUpperHistory fixed N)))
        (label : LocalLabel shape), label ∈ fixed.retained → label ≠ fixed.reference → ∀ arc : CircleArc,
      (originalExtendedMeasure data hpos (originalUpperJointKernel fixed hs grid weights data hQ)).real
        (good ∩ {p | arc.contains (originalTerminalOffset fixed hs grid weights (data.datum p.1) hQ
          (zeroUpperCopyIndex (originalUpperDirections fixed) (leafCount fixed)) label p.2.1 p.2.2)}) ≤
        fixed.offsetBound * (arc.length + ((localRadix fixed (localEpsilon fixed) N : ℝ) ^ 3)⁻¹) +
          fixed.massBound * ((localRadix fixed (localEpsilon fixed) N : ℝ) ^ 4)⁻¹ := by
  filter_upwards [eventually_zeroPatternOffsetMass_comparison fixed hs] with N hcompare
  intro grid weights count data hh hQ hpos _ _ good label hlabel hne arc
  apply (measureReal_mono inter_subset_right).trans
  rw [originalTerminal_zero_mass]
  apply (hcompare grid count data hh.2.1 hpos label arc).trans
  exact add_le_add (hh.2.2.2 label hlabel hne arc)
    (mul_le_mul_of_nonneg_right hh.1 (by positivity))

/-- Paper: b:sp-base, b:lem-randomoffsets. Every nonreference retained coordinate of the exact
terminal datum has the required original residue marginal under the complete original measure. Both
zero and nonzero patterns are proved, and the bound is independent of every chosen remainder
polynomial. -/
theorem eventually_originalTerminal_marginals {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (weights : LocalWeights shape) (count : ℕ) (data : LocalData shape count), LocalHypotheses grid data →
      ∀ (slopes : LocalSlopes shape count N)
        (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N) (hpos : ∀ k, 0 < originalInputLength fixed N k)
        (_ : MeasurableSpace (OriginalUpperHistory fixed N)) (_ : MeasurableSingletonClass (OriginalUpperHistory fixed N))
        (good : Set (OriginalExtendedState fixed N count (OriginalUpperHistory fixed N)))
        (hadmissible : ∀ h : OriginalUpperHistory fixed N, ∀ copy : OriginalTerminalCopy fixed,
          AdmissibleLeafShift fixed N (originalHistoryLeafShifts fixed N (leafCount fixed) h.1 copy))
        (rg : OriginalExtendedState fixed N count (OriginalUpperHistory fixed N) →
          Fin (Fintype.card (OriginalRetainedPopulation (OriginalTerminalCopy fixed) grid)) → Polynomial ℝ)
        (dg : OriginalExtendedState fixed N count (OriginalUpperHistory fixed N) →
          Fin (Fintype.card (OriginalDiscardedPopulation (OriginalTerminalCopy fixed) grid)) → Polynomial ℝ),
      ∀ j : Fin (Fintype.card (OriginalRetainedPopulation (OriginalTerminalCopy fixed) grid)),
        j ≠ referencePopulationIndex grid (zeroUpperCopyIndex (originalUpperDirections fixed) (leafCount fixed)) →
        OriginalMarginalBound (originalExtendedMeasure data hpos (originalUpperJointKernel fixed hs grid weights data hQ)) good
          (fun p => windowResiduesModulo (localRadix_positive fixed (localEpsilon fixed) N)
            (localRadix fixed (localEpsilon fixed) N)
            (originalTerminalLowerDatum hs grid data slopes hadmissible p (rg p) (dg p)).retainedOffsets j)
          (2 * originalOffsetArcConstant fixed.offsetBound fixed.massBound) := by
  filter_upwards [eventually_originalTerminal_zero_mass_bound fixed hs,
    eventually_originalTerminal_nonzero_mass_bound fixed hs] with N hzero hnonzero
  intro grid weights count data hh slopes hQ hpos _ _ good hadmissible rg dg j hj
  apply original_marginal_of_pattern_arc_bounds _ good (localRadix_positive fixed (localEpsilon fixed) N)
    (fun p => (originalTerminalLowerDatum hs grid data slopes hadmissible p (rg p) (dg p)).retainedOffsets) j
    fixed.offsetBound fixed.massBound fixed.offsetBound_pos.le fixed.massBound_pos.le
  intro arc
  let pair := retainedPopulationEnum (OriginalTerminalCopy fixed) grid j
  have hlabel : pair.2.val.1 ∈ fixed.retained := (Finset.mem_filter.1 pair.2.property).2.1
  have heq : (fun p : OriginalExtendedState fixed N count (OriginalUpperHistory fixed N) =>
      (originalTerminalLowerDatum hs grid data slopes hadmissible p (rg p) (dg p)).retainedOffsets j) =
      (fun p => originalTerminalOffset fixed hs grid weights (data.datum p.1) hQ pair.1 pair.2.val.1 p.2.1 p.2.2) := by
    funext p
    exact originalTerminalLowerDatum_offset hs grid weights data slopes hQ hadmissible p (rg p) (dg p) j
  simp_rw [show ∀ p, (originalTerminalLowerDatum hs grid data slopes hadmissible p (rg p) (dg p)).retainedOffsets j =
    originalTerminalOffset fixed hs grid weights (data.datum p.1) hQ pair.1 pair.2.val.1 p.2.1 p.2.2 from congrFun heq]
  by_cases hc : pair.1 = zeroUpperCopyIndex (originalUpperDirections fixed) (leafCount fixed)
  · left
    have hne : pair.2.val.1 ≠ fixed.reference := fun hl => hj (retainedPopulation_reference_unique grid _ j hc hl)
    rw [hc]
    exact hzero grid weights count data hh hQ hpos _ _ good pair.2.val.1 hlabel hne arc
  · right
    exact hnonzero grid weights count data hh hQ hpos _ _ good pair.1 hc pair.2.val.1 hlabel arc

end GelfondSarnak.Local
