import GelfondSarnak.Local.AffineCellPopulationLowerData
import GelfondSarnak.Local.AffineCellOriginalMoment
import GelfondSarnak.Local.LowerCellPadding
import GelfondSarnak.Transfer.WindowRetainedCellBridge

/-! # Actual affine terminal cell moments under the original pair measure

The original affine good event, degree-one root tests, copied offsets and
individual residue marginals are used literally. The retained function test
is the same `WindowRetainedTest` as in the nonlinear branch.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets Drawing Probability Filter

/-- Paper: b:sp-aff, b:sp-lowform, b:lem-randomoffsets and b:thm-window-transfer. The complete
affine terminal cell moment uses the genuine original independent pair kernel and the original bad
mass, with exactly the supplied retained Haar test and lower error. -/
theorem eventually_affine_terminal_cell_moment {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : shape.degree = 1) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (table : OriginalWindowIndex shape → ℕ → ℂ),
      (∀ j ∈ originalFullWindows fixed (localEpsilon fixed) N,
        ∀ v, v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 → ‖table j v‖ ≤ 1) →
      (∀ j ∈ originalDiscardedWindows grid,
        ∀ v, v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 → ‖table j v‖ = 1) →
      ∀ (zeta retainedConstant : ℝ),
      WindowRetainedTest grid (fun label height => table ⟨label, height⟩)
        zeta retainedConstant →
      ∀ (count : ℕ) (data : LocalData shape count), LocalHypotheses grid data →
      ∀ (hroot : ∀ i, 0 < data.mass i → LocalRootTests grid (data.datum i))
        (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
        (hfallback : originalUpperFallback grid ∈ originalUpperWindows grid),
      ∃ event : Finset (Fin count × Fin (localOuterLength N)),
        localEventMass data N event ≤ fixed.badBound / (localRadix fixed (localEpsilon fixed) N : ℝ) ∧
        ∀ sigma : ℝ, (localRadix fixed (localEpsilon fixed) N : ℝ) ^ (-1 / 10 : ℝ) ≤ sigma →
          sigma ≤ 1 →
          (∫ point in affineExtendedGood data event,
            affineOriginalCellPairTerminal fixed grid table (data.datum point.1)
              point.2.2 (point.2.1.val : ℤ) ^ (2 ^ windowLowerCubeSize grid)
            ∂affineExtendedMeasure data (affineOriginalPairKernel grid data hs hroot hQ
              (originalUpperDirections fixed 0) (originalUpperFallback grid) hfallback)) ≤
            (24 / sigma) ^ windowLowerCubeSize grid *
              (retainedConstant * (localRadix fixed (localEpsilon fixed) N : ℝ) ^ (-zeta)) +
            lowerErrorConstant (windowLowerCubeSize grid)
              (Fintype.card (WindowRetainedIndex grid)) shape.degree (localBaseCap shape) *
                sigma * fixed.massBound := by
  let directions := originalUpperDirections fixed 0
  let κ : Type := AffinePairCopy directions
  let A := Fintype.card κ * localWindowCap fixed
  filter_upwards [eventually_local_height_cap fixed, eventually_original_lower_le_upper fixed,
    eventual_local_radix_bounds fixed, eventually_original_lower_lengths fixed A,
    eventually_ge_atTop (1 : ℝ),
    eventually_affine_original_cube_budget fixed hs directions]
    with N hheight hfullHeight hradix hlength hN hbudget
  intro grid table hbound hunit zeta retainedConstant hretained count data hh hroot hQ hfallback
  have hZ : 0 < localOuterLength N := affineOriginalPoolLength_pos fixed hN 1
  have hb : directions * localRadix fixed (localEpsilon fixed) N ^ 200 ≤ localOuterLength N :=
    (Nat.mul_le_mul_right _ (Nat.le_succ directions)).trans (hbudget _ le_rfl).1
  obtain ⟨slopes, hform, htests⟩ := hh.2.2.1
  obtain ⟨event, hmassEvent, hvalid⟩ :=
    originalAffine_population_lowerCellData grid hs data slopes hform htests hroot
  refine ⟨event, hmassEvent, ?_⟩
  intro sigma hsigma hsigmaone
  let Omega := AffineExtendedState N count (AffineOriginalPairs fixed N)
  let kernel := affineOriginalPairKernel grid data hs hroot hQ directions
    (originalUpperFallback grid) hfallback
  let measure := affineExtendedMeasure data kernel
  let good : Set Omega := affineExtendedGood data event
  let Q := localRadix fixed (localEpsilon fixed) N
  let L := localInnerLength fixed (localEpsilon fixed) N
  let a := Fintype.card (OriginalDiscardedPopulation κ grid)
  let r := Fintype.card (OriginalRetainedPopulation κ grid)
  let copies : κ → UpperCopy := affineStaticCopies directions
  let retainedTable := retainedPopulationCellTables grid copies table
  let discardedTable := discardedPopulationCellTables grid copies table
  let baseIndex : Fin a → Fin shape.baseCount := fun j =>
    (discardedPopulationEnum κ grid j).2.val.1.2.1
  let radices : Fin a → ℕ := fun j =>
    localBaseRadix fixed (localEpsilon fixed) N (baseIndex j)
  let bounds (point : Omega) : ∀ copy : κ,
      |((affinePairCopies point.2.2 copy).offset : ℝ)| ≤ localOuterLength N :=
    affinePairCopies_bound point.2.2 hb
  let f : Omega → ℝ := fun point => affineOriginalCellPairTerminal fixed grid table
    (data.datum point.1) point.2.2 (point.2.1.val : ℤ)
  have hex : ∀ point : Omega,
      ∃ (rg : Fin r → Polynomial ℝ) (dg : Fin a → Polynomial ℝ), point ∈ good →
        (originalAffinePopulationDatum grid (data.datum point.1) point.2.1
          (slopes point.1 point.2.1) (affinePairCopies point.2.2) (bounds point) rg dg).Valid Q L shape.degree ∧
        f point = lowerCellAffineQuantity Q L retainedTable radices discardedTable
          (originalAffinePopulationDatum grid (data.datum point.1) point.2.1
            (slopes point.1 point.2.1) (affinePairCopies point.2.2) (bounds point) rg dg) := by
    intro point
    by_cases hpoint : point ∈ good
    · obtain ⟨rg, dg, hregular, heq⟩ :=
        hvalid point.1 hpoint.1 point.2.1 hpoint.2 κ (affinePairCopies point.2.2) (bounds point)
      refine ⟨rg, dg, fun _ => ⟨hregular, ?_⟩⟩
      have he := heq table
      rw [affine_retained_cells_static grid table point.2.2,
        affine_discarded_cells_static grid table point.2.2] at he
      exact he
    · exact ⟨0, 0, fun hfalse => False.elim (hpoint hfalse)⟩
  choose rg dg hrg using hex
  let actual : Omega → LowerAffineDatum a r := fun point =>
    originalAffinePopulationDatum grid (data.datum point.1) point.2.1
      (slopes point.1 point.2.1) (affinePairCopies point.2.2) (bounds point) (rg point) (dg point)
  have hmeasure : measure.real univ ≤ fixed.massBound := by
    rw [affineExtendedMeasure_mass data kernel hZ]
    exact hh.1
  have hgood : MeasurableSet good := (Set.toFinite good).measurableSet
  have hcounts := original_lower_population_cards_le (κ := κ) grid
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
    let pair := retainedPopulationEnum (κ) grid j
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
    change ‖conjugatePow _ (table (discardedPopulationEnum (κ) grid j).2.val v)‖ = 1
    rw [norm_conjugatePow]
    exact hunit _ (discardedPopulationEnum (κ) grid j).2.property v hv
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
      (actual point).retainedOffsets (referencePopulationIndex grid (affinePairZeroCopy directions)) = 0 := by
    intro point
    exact originalAffinePopulationDatum_reference grid (data.datum point.1) point.2.1
      (slopes point.1 point.2.1) (affinePairCopies point.2.2) (bounds point)
      (rg point) (dg point) (affinePairZeroCopy directions)
      (congrArg UpperCopy.offset (affinePairCopies_zero point.2.2))
  have hm : ∀ j, j ≠ referencePopulationIndex grid (affinePairZeroCopy directions) →
      OriginalMarginalBound measure good
        (fun point => windowResiduesModulo hQpos Q (actual point).retainedOffsets j)
        (2 * originalOffsetArcConstant fixed.offsetBound fixed.massBound) := by
    intro j hj
    exact affineOriginalPopulation_marginal grid data hs hroot hQ hZ hh.1 hh.2.2.2 directions
      (originalUpperFallback grid) hfallback good (fun point => (actual point).retainedOffsets)
      (fun point j => originalAffinePopulationDatum_offset grid data point
        (slopes point.1 point.2.1) (bounds point) (rg point) (dg point) j) j hj
  have hs_eq : originalUpperStageCount fixed = 1 := if_pos hs
  have hretainedIntegral :
      (∫ point in good, Automata.functionWindowCorrelation (volume : Measure UnitAddCircle)
        (Automata.haarCellProduct (AddMonoidHom.id UnitAddCircle) Q retainedTable
          (actual point).retainedOffsets) (a + 1) ∂measure) ≤
        retainedConstant * (Q : ℝ) ^ (-zeta) := by
    let P_stage (s : ℕ) : Prop :=
      ∀ (offset : Omega → Fin (Fintype.card (OriginalRetainedPopulation
          (UpperCopyIndex (originalUpperDirections fixed) s) grid)) → ℝ),
        (∀ point, offset point
          (referencePopulationIndex grid (zeroUpperCopyIndex (originalUpperDirections fixed) s)) = 0) →
        (∀ j : Fin (Fintype.card (OriginalRetainedPopulation
            (UpperCopyIndex (originalUpperDirections fixed) s) grid)),
          j ≠ referencePopulationIndex grid (zeroUpperCopyIndex (originalUpperDirections fixed) s) →
          OriginalMarginalBound measure good
            (fun p => windowResiduesModulo hQpos Q (offset p) j)
            (2 * originalOffsetArcConstant fixed.offsetBound fixed.massBound)) →
        (∫ point in good, Automata.functionWindowCorrelation (volume : Measure UnitAddCircle)
          (Automata.haarCellProduct (AddMonoidHom.id UnitAddCircle) Q
            (fun index v =>
              let pair := retainedPopulationEnum
                (UpperCopyIndex (originalUpperDirections fixed) s) grid index
              conjugatePow (upperPatternCopies (originalUpperDirections fixed) s pair.1).parity
                (table pair.2.val v))
            (offset point))
          (Fintype.card (OriginalDiscardedPopulation
            (UpperCopyIndex (originalUpperDirections fixed) s) grid) + 1) ∂measure) ≤
          retainedConstant * (Q : ℝ) ^ (-zeta)
    have hm_stage : P_stage (originalUpperStageCount fixed) := by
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
    have hm_one_raw : P_stage 1 := @Eq.subst ℕ P_stage _ 1 hs_eq hm_stage
    have hm_one :
        (fun (instF : Fintype κ) =>
          ∀ (offset : Omega → Fin (@Fintype.card (OriginalRetainedPopulation κ grid)
              (@instFintypeProd κ _ instF (Finset.Subtype.fintype (originalRetainedWindows grid)))) → ℝ),
            (∀ point, offset point
              (@referencePopulationIndex κ instF _ _ _ _ grid (affinePairZeroCopy directions)) = 0) →
            (∀ j : Fin (@Fintype.card (OriginalRetainedPopulation κ grid)
                (@instFintypeProd κ _ instF (Finset.Subtype.fintype (originalRetainedWindows grid)))),
              j ≠ @referencePopulationIndex κ instF _ _ _ _ grid (affinePairZeroCopy directions) →
              OriginalMarginalBound measure good (fun p => windowResiduesModulo hQpos Q (offset p) j)
                (2 * originalOffsetArcConstant fixed.offsetBound fixed.massBound)) →
            (∫ point in good, Automata.functionWindowCorrelation (volume : Measure UnitAddCircle)
              (Automata.haarCellProduct (AddMonoidHom.id UnitAddCircle) Q
                (fun index v =>
                  let pair := @retainedPopulationEnum κ instF _ _ _ _ grid index
                  conjugatePow (upperPatternCopies (originalUpperDirections fixed) 1 pair.1).parity
                    (table pair.2.val v))
                (offset point))
              (@Fintype.card (OriginalDiscardedPopulation κ grid)
                (@instFintypeProd κ _ instF (Finset.Subtype.fintype (originalDiscardedWindows grid))) + 1)
              ∂measure) ≤
              retainedConstant * (Q : ℝ) ^ (-zeta))
        (upperCopyIndexFintype (originalUpperDirections fixed) 1) :=
      hm_one_raw
    have hinst : upperCopyIndexFintype (originalUpperDirections fixed) 1 = (inferInstance : Fintype κ) :=
      Subsingleton.elim _ _
    have hm_κ := hinst ▸ hm_one
    have htab : retainedTable =
        fun index v =>
          let pair := retainedPopulationEnum κ grid index
          conjugatePow (upperPatternCopies (originalUpperDirections fixed) 1 pair.1).parity
            (table pair.2.val v) := by
      funext index v
      dsimp only [retainedTable, retainedPopulationCellTables]
      rw [window_oneStage_copies_eq_affineStaticCopies]
    rw [htab]
    exact hm_κ (fun point => (actual point).retainedOffsets) hzero hm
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
    have hcard :
        (fun s => Fintype.card (OriginalDiscardedPopulation
          (UpperCopyIndex (originalUpperDirections fixed) s) grid) + 1)
          (originalUpperStageCount fixed) =
        Fintype.card (OriginalDiscardedPopulation
          (UpperCopyIndex (originalUpperDirections fixed) 1) grid) + 1 :=
      congrArg (fun s => Fintype.card (OriginalDiscardedPopulation
        (UpperCopyIndex (originalUpperDirections fixed) s) grid) + 1) hs_eq
    have hcard_eq : Fintype.card (OriginalDiscardedPopulation
        (UpperCopyIndex (originalUpperDirections fixed) 1) grid) = a :=
      Fintype.card_congr (Equiv.refl _)
    exact hcard.trans (congrArg (· + 1) hcard_eq)
  have hr_eq : Fintype.card (WindowRetainedIndex grid) = r := by
    have hcard :
        (fun s => Fintype.card (Fin (Fintype.card (OriginalRetainedPopulation
          (UpperCopyIndex (originalUpperDirections fixed) s) grid))))
          (originalUpperStageCount fixed) =
        Fintype.card (Fin (Fintype.card (OriginalRetainedPopulation
          (UpperCopyIndex (originalUpperDirections fixed) 1) grid))) :=
      congrArg (fun s => Fintype.card (Fin (Fintype.card (OriginalRetainedPopulation
        (UpperCopyIndex (originalUpperDirections fixed) s) grid)))) hs_eq
    have hcard_eq : Fintype.card (OriginalRetainedPopulation
        (UpperCopyIndex (originalUpperDirections fixed) 1) grid) = r :=
      Fintype.card_congr (Equiv.refl _)
    exact hcard.trans (by rw [Fintype.card_fin, hcard_eq])
  simpa only [f, good, measure, Q, ha_eq, hr_eq] using hfinal

end GelfondSarnak.Local
