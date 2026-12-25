module

public import GelfondSarnak.Local.ModelLowerData
public import GelfondSarnak.Local.ModelOffsetMoments
public import GelfondSarnak.Local.OriginalExtendedMarginals

@[expose] public section

/-! # Exact original terminal offsets and their genuine nonzero arc bounds -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GelfondSarnak.Local
open Classical Parameters Targets Drawing Probability Filter MeasureTheory Set
open scoped BigOperators

/-- The literal original copied offset, measured from the untouched reference polynomial at the
actual terminal input. -/
def originalTerminalOffset {shape : LocalShape} (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree)
    {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N) (weights : LocalWeights shape)
    (datum : LocalDatum shape) (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
    (copy : OriginalTerminalCopy fixed) (label : LocalLabel shape)
    (v : OriginalTreeSample fixed N) (h : OriginalUpperHistory fixed N) : ℝ :=
  let model := originalUpperModel fixed hs grid weights datum (originalSampleInput fixed N v) hQ
  let X := actualTreeTranslation fixed hs grid datum (originalSampleInput fixed N (originalTerminalInput fixed N v h))
  ((datum.polynomial label).eval ((X + (model.copies (leafCount fixed) h.1 copy).offset : ℤ) : ℝ) -
    (datum.polynomial fixed.reference).eval (X : ℝ)) / grid.targetModulus

/-- Paper: b:sp-base. The actual all-zero terminal pattern is the original unshifted offset at its
true terminal original input. -/
theorem originalTerminalOffset_zero {shape : LocalShape} (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree)
    {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N) (weights : LocalWeights shape)
    (datum : LocalDatum shape) (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
    (label : LocalLabel shape) (v : OriginalTreeSample fixed N) (h : OriginalUpperHistory fixed N) :
    originalTerminalOffset fixed hs grid weights datum hQ
      (zeroUpperCopyIndex (originalUpperDirections fixed) (leafCount fixed)) label v h =
      originalOffsetAt grid datum label (actualTreeTranslation fixed hs grid datum
        (originalSampleInput fixed N (originalTerminalInput fixed N v h))) := by
  simp only [originalTerminalOffset, UpperIterationModel.copies, upperHistoryCopies_zero,
    add_zero, originalOffsetAt, originalUpperModel]

/-- Paper: b:sp-lowform. The retained coordinates of every actual terminal datum are exactly its
original copied offsets, independently of the chosen remainder polynomials. -/
theorem originalTerminalLowerDatum_offset {shape : LocalShape} {fixed : LocalFixed shape}
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (weights : LocalWeights shape) {count : ℕ} (data : LocalData shape count) (slopes : LocalSlopes shape count N)
    (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
    (hadmissible : ∀ h : OriginalUpperHistory fixed N, ∀ copy : OriginalTerminalCopy fixed,
      AdmissibleLeafShift fixed N (originalHistoryLeafShifts fixed N (leafCount fixed) h.1 copy))
    (p : OriginalExtendedState fixed N count (OriginalUpperHistory fixed N))
    (rg : Fin (Fintype.card (OriginalRetainedPopulation (OriginalTerminalCopy fixed) grid)) → Polynomial ℝ)
    (dg : Fin (Fintype.card (OriginalDiscardedPopulation (OriginalTerminalCopy fixed) grid)) → Polynomial ℝ)
    (j : Fin (Fintype.card (OriginalRetainedPopulation (OriginalTerminalCopy fixed) grid))) :
    (originalTerminalLowerDatum hs grid data slopes hadmissible p rg dg).retainedOffsets j =
      originalTerminalOffset fixed hs grid weights (data.datum p.1) hQ
        (retainedPopulationEnum (OriginalTerminalCopy fixed) grid j).1
        (retainedPopulationEnum (OriginalTerminalCopy fixed) grid j).2.val.1 p.2.1 p.2.2 := by
  have ho := originalUpperModel_terminal_copy_offsets fixed hs grid weights (data.datum p.1) p.2.1 hQ p.2.2
  have hp := originalCopyLeafOffsets_start fixed hs grid (data.datum p.1)
    (originalTerminalInput fixed N p.2.1 p.2.2) _ _ ho
    (retainedPopulationEnum (OriginalTerminalCopy fixed) grid j).1
  dsimp only [originalTerminalLowerDatum, originalPopulationLowerDatum, cubeLowerDatum,
    retainedPopulationWindows, CubeLowerWindow.start, originalTerminalOffset]
  rw [hp]

/-- Paper: b:sp-base. A retained coordinate other than the distinguished reference either has a
nonzero pattern or has a different original retained label. -/
theorem retainedPopulation_reference_unique {κ : Type*} [Fintype κ] {shape : LocalShape}
    {fixed : LocalFixed shape} {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    (zeroCopy : κ) (j : Fin (Fintype.card (OriginalRetainedPopulation κ grid)))
    (hc : (retainedPopulationEnum κ grid j).1 = zeroCopy)
    (hl : (retainedPopulationEnum κ grid j).2.val.1 = fixed.reference) :
    j = referencePopulationIndex grid zeroCopy := by
  apply (retainedPopulationEnum κ grid).injective
  rw [retainedPopulationEnum_reference]
  apply Prod.ext hc
  apply Subtype.ext
  have hh := (Finset.mem_filter.1 (retainedPopulationEnum κ grid j).2.property).2.2
  exact Sigma.ext hl (by simpa only [heq_eq_eq] using hh)

/-- Paper: b:sp-base. The complete actual chronological joint kernel satisfies the nonzero-pattern
arc bound after all independent uniform inputs are averaged, with the original history dependence
retained. -/
theorem eventually_originalTerminal_nonzero_kernel_bound {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (weights : LocalWeights shape) (count : ℕ) (data : LocalData shape count),
      (∀ i, 0 < data.mass i → LocalRootTests grid (data.datum i)) →
      ∀ (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N) (copy : OriginalTerminalCopy fixed),
      copy ≠ zeroUpperCopyIndex (originalUpperDirections fixed) (leafCount fixed) →
      ∀ (label : LocalLabel shape), label ∈ fixed.retained → ∀ arc : CircleArc,
      ∀ i, 0 < data.mass i → ∀ v : OriginalTreeSample fixed N,
      (originalUpperJointKernel fixed hs grid weights data hQ i v).real
        (fun h => if arc.contains (originalTerminalOffset fixed hs grid weights (data.datum i) hQ copy label v h)
          then 1 else 0) ≤ arc.length + 3 * ((localRadix fixed (localEpsilon fixed) N : ℝ) ^ 4)⁻¹ := by
  filter_upwards [eventually_originalUpperModel_nonzero_offset_bound fixed hs] with N hbound
  intro grid weights count data hroot hQ copy hcopy label hlabel arc i hi v
  let model := originalUpperModel fixed hs grid weights (data.datum i) (originalSampleInput fixed N v) hQ
  unfold originalUpperJointKernel
  rw [causalJointLaw_real]
  apply FiniteLaw.real_le_const
  intro u
  let X := actualTreeTranslation fixed hs grid (data.datum i)
    (originalSampleInput fixed N (originalReplaceLeaves fixed N v (originalUpperTerminalSample fixed N u)))
  have hb := hbound grid weights (data.datum i) (hroot i hi) (originalSampleInput fixed N v) hQ
    label hlabel (X : ℝ) (((data.datum i).polynomial fixed.reference).eval (X : ℝ)) arc.asArcSet
    (leafCount fixed) le_rfl u copy hcopy
  simp only [originalTerminalOffset, originalTerminalInput, X, Int.cast_add,
    CircleArc.asArcSet, CircleArc.coe_mem_toSet_iff,
    Real.rpow_neg (Nat.cast_nonneg (localRadix fixed (localEpsilon fixed) N)), Real.rpow_ofNat] at hb ⊢
  convert hb using 1 <;>
    (apply congrArg (fun f => (frozenDrawingLaw.{0,0,0,0} model.kernel (leafCount fixed) u).real f)
     funext d
     exact ite_cond_congr rfl)

/-- Paper: b:sp-base. Every nonzero actual terminal offset has the required unchanged original
unnormalized mass bound, even after an arbitrary good-event restriction. -/
theorem eventually_originalTerminal_nonzero_mass_bound {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (weights : LocalWeights shape) (count : ℕ) (data : LocalData shape count), LocalHypotheses grid data →
      ∀ (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N) (hpos : ∀ k, 0 < originalInputLength fixed N k)
        (_ : MeasurableSpace (OriginalUpperHistory fixed N)) (_ : MeasurableSingletonClass (OriginalUpperHistory fixed N))
        (good : Set (OriginalExtendedState fixed N count (OriginalUpperHistory fixed N)))
        (copy : OriginalTerminalCopy fixed), copy ≠ zeroUpperCopyIndex (originalUpperDirections fixed) (leafCount fixed) →
      ∀ (label : LocalLabel shape), label ∈ fixed.retained → ∀ arc : CircleArc,
      (originalExtendedMeasure data hpos (originalUpperJointKernel fixed hs grid weights data hQ)).real
        (good ∩ {p | arc.contains (originalTerminalOffset fixed hs grid weights (data.datum p.1) hQ copy label p.2.1 p.2.2)}) ≤
        fixed.massBound * (arc.length + 5 * ((localRadix fixed (localEpsilon fixed) N : ℝ) ^ 4)⁻¹) := by
  filter_upwards [eventually_originalTerminal_nonzero_kernel_bound fixed hs] with N hbound
  intro grid weights count data hh hQ hpos _ _ good copy hcopy label hlabel arc
  have hb := originalExtendedMeasure_conditional_restrict data hpos
    (originalUpperJointKernel fixed hs grid weights data hQ) good
    {p | arc.contains (originalTerminalOffset fixed hs grid weights (data.datum p.1) hQ copy label p.2.1 p.2.2)}
    (arc.length + 3 * ((localRadix fixed (localEpsilon fixed) N : ℝ) ^ 4)⁻¹)
    (hbound grid weights count data (fun i hi => (hh.2.1 i hi).2) hQ copy hcopy label hlabel arc)
  apply hb.trans
  apply mul_le_mul hh.1
  · have hn : (0 : ℝ) ≤ ((localRadix fixed (localEpsilon fixed) N : ℝ) ^ 4)⁻¹ := by positivity
    linarith
  · exact add_nonneg arc.length_nonneg (by positivity)
  · exact fixed.massBound_pos.le

end GelfondSarnak.Local
