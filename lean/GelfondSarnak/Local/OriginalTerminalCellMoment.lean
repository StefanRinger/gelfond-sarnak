import GelfondSarnak.Local.ModelLowerCellData
import GelfondSarnak.Local.LowerCellPadding
import GelfondSarnak.Local.OriginalTerminalMarginals
import GelfondSarnak.Local.OriginalGoodEvent
import GelfondSarnak.Transfer.WindowRetainedCellBridge

/-! # The actual original terminal cell moment from the retained-window test

The only additional analytic input is the retained Haar-correlation test. Original affine
data, events, offset marginals, laws and finite populations are discharged by the original
geometric chain.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets Drawing Probability Filter

/-- Paper: lower elimination in b:local-window, b:thm-window-transfer. Under the genuine original
extended measure, the exact terminal cell moment is bounded by the supplied retained Haar test and
the original numerical lower error. The good event, its bad mass, all copied labels, the one
original neutral direction, and the individual original offset marginals are preserved. -/
theorem eventually_original_terminal_cell_moment {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (weights : LocalWeights shape) (table : OriginalWindowIndex shape → ℕ → ℂ),
      (∀ j ∈ originalFullWindows fixed (localEpsilon fixed) N,
        ∀ v, v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 → ‖table j v‖ ≤ 1) →
      (∀ j ∈ originalDiscardedWindows grid,
        ∀ v, v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 → ‖table j v‖ = 1) →
      ∀ (zeta retainedConstant : ℝ),
      WindowRetainedTest grid (fun label height => table ⟨label, height⟩)
        zeta retainedConstant →
      ∀ (count : ℕ) (data : LocalData shape count), LocalHypotheses grid data →
      ∀ (hpos : ∀ k, 0 < originalInputLength fixed N k)
        (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
        (_ : MeasurableSpace (OriginalUpperHistory fixed N))
        (_ : MeasurableSingletonClass (OriginalUpperHistory fixed N)),
      ∃ event : Finset (Fin count × Fin (localOuterLength N)),
        localEventMass data N event ≤ fixed.badBound / (localRadix fixed (localEpsilon fixed) N : ℝ) ∧
        ∀ sigma : ℝ, (localRadix fixed (localEpsilon fixed) N : ℝ) ^ (-1 / 10 : ℝ) ≤ sigma →
          sigma ≤ 1 →
          (∫ point in originalExtendedGood data event,
            originalUpperCellTerminalValue fixed hs grid weights table data hQ
              point.1 point.2.1 point.2.2 ^ (2 ^ windowLowerCubeSize grid)
            ∂originalExtendedMeasure data hpos (originalUpperJointKernel fixed hs grid weights data hQ)) ≤
            (24 / sigma) ^ windowLowerCubeSize grid *
              (retainedConstant * (localRadix fixed (localEpsilon fixed) N : ℝ) ^ (-zeta)) +
            lowerErrorConstant (windowLowerCubeSize grid)
              (Fintype.card (WindowRetainedIndex grid)) shape.degree (localBaseCap shape) *
                sigma * fixed.massBound := by
  let A := Fintype.card (OriginalTerminalCopy fixed) * localWindowCap fixed
  filter_upwards [eventually_originalTerminal_lowerCellData fixed hs,
    eventually_originalTerminal_marginals fixed hs,
    eventually_local_height_cap fixed, eventually_original_lower_le_upper fixed,
    eventual_local_radix_bounds fixed, eventually_original_lower_lengths fixed A]
    with N hdata hmarg hheight hfullHeight hradix hlength
  intro grid weights table hbound hunit zeta retainedConstant hretained
    count data hh hpos hQ _ _
  obtain ⟨slopes, hform, htests⟩ := hh.2.2.1
  obtain ⟨event, hadmissible, hmassEvent, hvalid⟩ :=
    hdata grid weights count data slopes hform htests hh.2.1 hQ
  refine ⟨event, hmassEvent, ?_⟩
  intro sigma hsigma hsigmaone
  let Omega := OriginalExtendedState fixed N count (OriginalUpperHistory fixed N)
  let measure := originalExtendedMeasure data hpos
    (originalUpperJointKernel fixed hs grid weights data hQ)
  let good : Set Omega := originalExtendedGood data event
  let Q := localRadix fixed (localEpsilon fixed) N
  let L := localInnerLength fixed (localEpsilon fixed) N
  let a := Fintype.card (OriginalDiscardedPopulation (OriginalTerminalCopy fixed) grid)
  let r := Fintype.card (OriginalRetainedPopulation (OriginalTerminalCopy fixed) grid)
  let copies := upperPatternCopies (originalUpperDirections fixed) (leafCount fixed)
  let retainedTable := retainedPopulationCellTables grid copies table
  let discardedTable := discardedPopulationCellTables grid copies table
  let baseIndex : Fin a → Fin shape.baseCount := fun j =>
    (discardedPopulationEnum (OriginalTerminalCopy fixed) grid j).2.val.1.2.1
  let radices : Fin a → ℕ := fun j =>
    localBaseRadix fixed (localEpsilon fixed) N (baseIndex j)
  let f : Omega → ℝ := fun point => originalUpperCellTerminalValue fixed hs grid weights table
    data hQ point.1 point.2.1 point.2.2
  have hex : ∀ point : Omega,
      ∃ (rg : Fin r → Polynomial ℝ) (dg : Fin a → Polynomial ℝ), point ∈ good →
        (originalTerminalLowerDatum hs grid data slopes hadmissible point rg dg).Valid Q L shape.degree ∧
        f point = lowerCellAffineQuantity Q L retainedTable radices discardedTable
          (originalTerminalLowerDatum hs grid data slopes hadmissible point rg dg) := by
    intro point
    by_cases hpoint : point ∈ good
    · obtain ⟨rg, dg, hregular, heq⟩ := hvalid point hpoint.1 hpoint.2
      exact ⟨rg, dg, fun _ => ⟨hregular, heq table⟩⟩
    · exact ⟨0, 0, fun hfalse => False.elim (hpoint hfalse)⟩
  choose rg dg hrg using hex
  let actual : Omega → LowerAffineDatum a r := fun point =>
    originalTerminalLowerDatum hs grid data slopes hadmissible point (rg point) (dg point)
  have hmeasure : measure.real univ ≤ fixed.massBound := by
    rw [originalExtendedMeasure_mass]
    exact hh.1
  have hgood : MeasurableSet good := (Set.toFinite good).measurableSet
  have hcounts := original_lower_population_cards_le (κ := OriginalTerminalCopy fixed) grid
    (fun b => (hheight grid b).1)
  have ha : a ≤ A := hcounts.2
  have hQpos : 0 < Q := by dsimp only [Q]; omega
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQpos
  have hsigmaPos : 0 < sigma := (Real.rpow_pos_of_pos hQr _).trans_le hsigma
  have hC : (1 : ℝ) ≤ localBaseCap shape := by
    exact_mod_cast localBaseCap_ge_one shape
  have hfull (j : OriginalWindowIndex shape) (hj : j ∈ originalLowerWindows grid) :
      j ∈ originalFullWindows fixed (localEpsilon fixed) N := by
    simp only [originalLowerWindows, Finset.mem_sigma, Finset.mem_univ,
      true_and, Finset.mem_Icc] at hj
    simp only [originalFullWindows, Finset.mem_sigma, Finset.mem_univ,
      true_and, Finset.mem_Icc]
    exact ⟨hj.1, hj.2.trans (hfullHeight grid j.1.2.1)⟩
  have hretainedTable : ∀ j v, v < Q → ‖retainedTable j v‖ ≤ 1 := by
    intro j v hv
    let pair := retainedPopulationEnum (OriginalTerminalCopy fixed) grid j
    have hmem := Finset.mem_filter.mp pair.2.property
    have hbase := (fixed.retained_group_base pair.2.val.1 hmem.2.1).2
    have hradixEq : localBaseRadix fixed (localEpsilon fixed) N pair.2.val.1.2.1 = Q := by
      rw [hbase, localBaseRadix_reference]
    change ‖conjugatePow _ (table pair.2.val v)‖ ≤ 1
    rw [norm_conjugatePow]
    exact hbound pair.2.val (hfull pair.2.val hmem.1) v
      (by simpa only [hradixEq] using hv)
  have hdiscardedTable : ∀ j v, v < radices j → ‖discardedTable j v‖ = 1 := by
    intro j v hv
    change ‖conjugatePow _ (table (discardedPopulationEnum (OriginalTerminalCopy fixed) grid j).2.val v)‖ = 1
    rw [norm_conjugatePow]
    exact hunit _ (discardedPopulationEnum (OriginalTerminalCopy fixed) grid j).2.property v hv
  have hradices : ∀ j, 4 ≤ radices j ∧ radices j ≤ Q := fun j =>
    ⟨(hradix.2 (baseIndex j)).2.2,
      localBaseRadix_le_selected fixed (localEpsilon fixed) N (baseIndex j)⟩
  have hcompare : ∀ j, (Q : ℝ) ≤ (localBaseCap shape : ℝ) * radices j := fun j =>
    localBaseRadix_comparison fixed (localEpsilon fixed) N (baseIndex j)
  have hpadRadices : ∀ j : Fin (a + 1),
      4 ≤ (Fin.cons (α := fun _ => ℕ) Q radices) j ∧
        (Fin.cons (α := fun _ => ℕ) Q radices) j ≤ Q := by
    intro j
    exact Fin.cases ⟨hQ, le_rfl⟩ hradices j
  have hpadCompare : ∀ j : Fin (a + 1),
      (Q : ℝ) ≤ (localBaseCap shape : ℝ) * (Fin.cons (α := fun _ => ℕ) Q radices) j := by
    intro j
    refine Fin.cases ?_ hcompare j
    exact le_mul_of_one_le_left (Nat.cast_nonneg Q) hC
  have hpadUnit : ∀ j : Fin (a + 1), ∀ v,
      v < (Fin.cons (α := fun _ => ℕ) Q radices) j →
        ‖(Fin.cons (α := fun _ => ℕ → ℂ) (fun _ => 1) discardedTable) j v‖ = 1 := by
    intro j
    refine Fin.cases ?_ hdiscardedTable j
    intro v _
    simp
  have hlower := integrated_lowerCellAffineQuantity_power_le measure good hgood
    (by omega : 0 < a + 1) hQ hlength.1 hlength.2.1 (hlength.2.2 a ha)
    shape.degree_pos retainedTable hretainedTable (Fin.cons (α := fun _ => ℕ) Q radices) hpadRadices
    (Fin.cons (α := fun _ => ℕ → ℂ) (fun _ => 1) discardedTable) hpadUnit (fun point => (actual point).pad)
    (fun point hpoint => (actual point).pad_valid (by omega : 1 ≤ Q) (hrg point hpoint).1)
    hC hpadCompare hsigma hsigmaone
  have hpad_int :
      (∫ point in good,
        lowerCellAffineQuantity Q L retainedTable (Fin.cons (α := fun _ => ℕ) Q radices)
          (Fin.cons (α := fun _ => ℕ → ℂ) (fun _ => 1) discardedTable) (actual point).pad ^
          (2 ^ (a + 1)) ∂measure) =
      ∫ point in good,
        lowerCellAffineQuantity Q L retainedTable radices discardedTable (actual point) ^
          (2 ^ (a + 1)) ∂measure :=
    integral_congr_ae (Filter.Eventually.of_forall (fun point =>
      congrArg (· ^ (2 ^ (a + 1)))
        (lowerCellAffineQuantity_pad Q L retainedTable radices discardedTable (actual point))))
  rw [hpad_int] at hlower
  change (∫ point in good,
      lowerCellAffineQuantity Q L retainedTable radices discardedTable (actual point) ^
        (2 ^ (a + 1)) ∂measure) ≤
    (24 / sigma) ^ (a + 1) *
      (∫ point in good, Automata.functionWindowCorrelation (volume : Measure UnitAddCircle)
        (Automata.haarCellProduct (AddMonoidHom.id UnitAddCircle) Q retainedTable
          (actual point).retainedOffsets) (a + 1) ∂measure) +
      lowerErrorConstant (a + 1) r shape.degree (localBaseCap shape) *
        sigma * measure.real good at hlower
  have hzero : ∀ point : Omega,
      (actual point).retainedOffsets
        (referencePopulationIndex grid (zeroUpperCopyIndex (originalUpperDirections fixed) (leafCount fixed))) = 0 :=
    fun point => originalTerminalLowerDatum_reference hs grid data slopes hadmissible
      point (rg point) (dg point)
  have hm := hmarg grid weights count data hh slopes hQ hpos inferInstance inferInstance
    good hadmissible rg dg
  have hretainedIntegral :
      (∫ point in good, Automata.functionWindowCorrelation (volume : Measure UnitAddCircle)
        (Automata.haarCellProduct (AddMonoidHom.id UnitAddCircle) Q retainedTable
          (actual point).retainedOffsets) (a + 1) ∂measure) ≤
        retainedConstant * (Q : ℝ) ^ (-zeta) := by
    have hs_eq : originalUpperStageCount fixed = leafCount fixed :=
      if_neg (by omega : shape.degree ≠ 1)
    have hm_stage :
        ∀ (offset : Omega → Fin (Fintype.card (OriginalRetainedPopulation
            (UpperCopyIndex (originalUpperDirections fixed) (originalUpperStageCount fixed)) grid)) → ℝ),
          (∀ point, offset point
            (referencePopulationIndex grid (zeroUpperCopyIndex (originalUpperDirections fixed)
              (originalUpperStageCount fixed))) = 0) →
          (∀ j : Fin (Fintype.card (OriginalRetainedPopulation
              (UpperCopyIndex (originalUpperDirections fixed) (originalUpperStageCount fixed)) grid)),
            j ≠ referencePopulationIndex grid (zeroUpperCopyIndex (originalUpperDirections fixed)
              (originalUpperStageCount fixed)) →
            OriginalMarginalBound measure good
              (fun p => windowResiduesModulo (localRadix_positive fixed (localEpsilon fixed) N)
                (localRadix fixed (localEpsilon fixed) N) (offset p) j)
              (2 * originalOffsetArcConstant fixed.offsetBound fixed.massBound)) →
          (∫ point in good, Automata.functionWindowCorrelation (volume : Measure UnitAddCircle)
            (Automata.haarCellProduct (AddMonoidHom.id UnitAddCircle) Q
              (fun index v =>
                let pair := retainedPopulationEnum
                  (UpperCopyIndex (originalUpperDirections fixed) (originalUpperStageCount fixed)) grid index
                conjugatePow (upperPatternCopies (originalUpperDirections fixed)
                  (originalUpperStageCount fixed) pair.1).parity
                  (table pair.2.val v))
              (offset point))
            (Fintype.card (OriginalDiscardedPopulation
              (UpperCopyIndex (originalUpperDirections fixed) (originalUpperStageCount fixed)) grid) + 1) ∂measure) ≤
            retainedConstant * (Q : ℝ) ^ (-zeta) := by
      intro offset hzero' hm'
      have h := hretained Omega measure hmeasure good offset hzero' hm'
      simp_rw [Transfer.windowRetainedCorrelation_eq_functionWindowCorrelation] at h
      have htab : Transfer.windowRetainedCellTable grid (fun label height => table ⟨label, height⟩) =
          fun index v =>
            let pair := retainedPopulationEnum
              (UpperCopyIndex (originalUpperDirections fixed) (originalUpperStageCount fixed)) grid index
            conjugatePow (upperPatternCopies (originalUpperDirections fixed)
              (originalUpperStageCount fixed) pair.1).parity
              (table pair.2.val v) := by
        funext index v
        rfl
      rw [htab] at h
      exact h
    have hm_leaf :
        ∀ (offset : Omega → Fin (Fintype.card (OriginalRetainedPopulation
            (UpperCopyIndex (originalUpperDirections fixed) (leafCount fixed)) grid)) → ℝ),
          (∀ point, offset point
            (referencePopulationIndex grid (zeroUpperCopyIndex (originalUpperDirections fixed)
              (leafCount fixed))) = 0) →
          (∀ j : Fin (Fintype.card (OriginalRetainedPopulation
              (UpperCopyIndex (originalUpperDirections fixed) (leafCount fixed)) grid)),
            j ≠ referencePopulationIndex grid (zeroUpperCopyIndex (originalUpperDirections fixed)
              (leafCount fixed)) →
            OriginalMarginalBound measure good
              (fun p => windowResiduesModulo (localRadix_positive fixed (localEpsilon fixed) N)
                (localRadix fixed (localEpsilon fixed) N) (offset p) j)
              (2 * originalOffsetArcConstant fixed.offsetBound fixed.massBound)) →
          (∫ point in good, Automata.functionWindowCorrelation (volume : Measure UnitAddCircle)
            (Automata.haarCellProduct (AddMonoidHom.id UnitAddCircle) Q
              (fun index v =>
                let pair := retainedPopulationEnum
                  (UpperCopyIndex (originalUpperDirections fixed) (leafCount fixed)) grid index
                conjugatePow (upperPatternCopies (originalUpperDirections fixed)
                  (leafCount fixed) pair.1).parity
                  (table pair.2.val v))
              (offset point))
            (Fintype.card (OriginalDiscardedPopulation
              (UpperCopyIndex (originalUpperDirections fixed) (leafCount fixed)) grid) + 1) ∂measure) ≤
            retainedConstant * (Q : ℝ) ^ (-zeta) :=
      hs_eq ▸ hm_stage
    exact hm_leaf (fun point => (actual point).retainedOffsets) hzero hm
  have hright := mul_le_mul_of_nonneg_left hretainedIntegral
    (pow_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 24) hsigmaPos.le) (a + 1))
  have herror := mul_le_mul_of_nonneg_left
    ((measureReal_mono (subset_univ good) (μ := measure)).trans hmeasure)
    (mul_nonneg (lowerErrorConstant_nonneg (a + 1) r shape.degree (zero_le_one.trans hC))
      hsigmaPos.le)
  have heq : (∫ point in good, f point ^ (2 ^ (a + 1)) ∂measure) =
      ∫ point in good,
        lowerCellAffineQuantity Q L retainedTable radices discardedTable (actual point) ^
          (2 ^ (a + 1)) ∂measure :=
    setIntegral_congr_fun hgood (fun point hpoint => congrArg (fun z : ℝ => z ^ (2 ^ (a + 1)))
      (hrg point hpoint).2)
  have hfinal : (∫ point in good, f point ^ (2 ^ (a + 1)) ∂measure) ≤
      (24 / sigma) ^ (a + 1) * (retainedConstant * (Q : ℝ) ^ (-zeta)) +
        lowerErrorConstant (a + 1) r shape.degree (localBaseCap shape) * sigma * fixed.massBound := by
    rw [heq]
    exact hlower.trans (add_le_add hright herror)
  have ha_eq : windowLowerCubeSize grid = a + 1 := by
    have hs_eq : originalUpperStageCount fixed = leafCount fixed := by
      dsimp only [originalUpperStageCount]; split_ifs; omega; rfl
    change (fun s => Fintype.card (OriginalDiscardedPopulation
      (UpperCopyIndex (originalUpperDirections fixed) s) grid) + 1 = a + 1)
      (originalUpperStageCount fixed)
    rw [hs_eq]
  have hr_eq : Fintype.card (WindowRetainedIndex grid) = r := by
    have hs_eq : originalUpperStageCount fixed = leafCount fixed := by
      dsimp only [originalUpperStageCount]; split_ifs; omega; rfl
    change (fun s => Fintype.card (Fin (Fintype.card (OriginalRetainedPopulation
      (UpperCopyIndex (originalUpperDirections fixed) s) grid))) = r)
      (originalUpperStageCount fixed)
    rw [hs_eq]
    dsimp only
    rw [Fintype.card_fin]
  simpa only [f, good, measure, Q, ha_eq, hr_eq] using hfinal

end GelfondSarnak.Local
