import GelfondSarnak.AutomaticOrbits.TwoReadoutAffineUpper
import GelfondSarnak.AutomaticOrbits.TwoReadoutTerminal
import GelfondSarnak.Local.AffineEpsilonTerminalContraction

/-!
# The affine terminal moment for two readouts at a smaller epsilon

Paper, `integer-fixed.tex` for `s = 1`: the lower elimination after the single affine
stage. The terminal copies are the original affine pair cube; the lower datum is the original
affine population datum with zero residuals (Test (ii) with zero residual,
`DilTwoExactAffineForm`); the retained readouts are compared on the common radix `c·Q·d`, the
discarded windows are removed with one direction for both readouts, and the retained Haar
correlation is the `twoSlopeProduct` correlation of `DilTwoRetainedTest`. The `c`-offsets have the
original marginals times `c` (`Local.affineOriginalPopulation_marginal_atEpsilon`).

Adapted copy of `Local.eventually_affine_terminal_cell_moment` (two readouts, arbitrary smaller
epsilon) and of `eventually_original_terminal_two_moment` (affine copies).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Classical MeasureTheory
open scoped BigOperators

namespace GelfondSarnak.AutomaticOrbits
open Parameters Targets Probability Filter Local Drawing

/-! ## Population tables at an arbitrary epsilon -/

/-- The retained copied tables (copy of `Local.retainedPopulationCellTables` at an arbitrary
epsilon). -/
def twoRetainedCells {κ : Type*} [Fintype κ] {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) (copies : κ → UpperCopy)
    (table : OriginalWindowIndex shape → ℕ → ℂ) :
    Fin (Fintype.card (OriginalRetainedPopulation κ grid)) → ℕ → ℂ := fun index v =>
  let pair := retainedPopulationEnum κ grid index
  conjugatePow (copies pair.1).parity (table pair.2.val v)

/-- The discarded copied tables (copy of `Local.discardedPopulationCellTables` at an arbitrary
epsilon). -/
def twoDiscardedCells {κ : Type*} [Fintype κ] {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) (copies : κ → UpperCopy)
    (table : OriginalWindowIndex shape → ℕ → ℂ) :
    Fin (Fintype.card (OriginalDiscardedPopulation κ grid)) → ℕ → ℂ := fun index v =>
  let pair := discardedPopulationEnum κ grid index
  conjugatePow (copies pair.1).parity (table pair.2.val v)

/-! ## The terminal value as a lower quantity -/

/-- Paper, `integer-fixed.tex`: at a point of positive mass the affine terminal
two-readout value is the two-readout lower quantity of the original affine population datum with
zero residuals; tables and signs depend only on the cube pattern. -/
theorem affineTwoPairTerminal_eq_twoLower {shape : LocalShape} (fixed : LocalFixed shape)
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) (c d : ℕ)
    (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ)
    {count : ℕ} (data : LocalData shape count) (slopes : LocalSlopes shape count N)
    (hexact : DilTwoExactAffineForm grid data slopes)
    (shiftC shiftD : Fin count → LocalLabel shape → ℝ) {a : ℕ}
    (i : Fin count) (hi : 0 < data.mass i) (hR : (data.datum i).returnModulus = 1)
    (x : Fin (localOuterLength N))
    (pairs : Fin a → AffineOriginalDrawSample fixed epsilon N ×
      AffineOriginalDrawSample fixed epsilon N)
    (bounds : ∀ copy, |((affinePairCopies pairs copy).offset : ℝ)| ≤ localOuterLength N) :
    affineTwoPairTerminal fixed grid c d tableC tableD (data.datum i) (shiftC i) (shiftD i) pairs
        (x.val : ℤ) =
      twoLowerQuantity (localRadix fixed epsilon N) (localInnerLength fixed epsilon N) c d
        (twoRetainedCells grid (affineStaticCopies a) tableC)
        (twoRetainedCells grid (affineStaticCopies a) tableD)
        (retainedTwoShifts grid (shiftC i)) (retainedTwoShifts grid (shiftD i))
        (discardedRadices grid)
        (twoDiscardedCells grid (affineStaticCopies a) tableC)
        (twoDiscardedCells grid (affineStaticCopies a) tableD)
        (discardedTwoShifts grid (shiftC i)) (discardedTwoShifts grid (shiftD i))
        (originalAffinePopulationDatumAtEpsilon grid (data.datum i) x (slopes i x)
          (affinePairCopies pairs) bounds 0 0) := by
  let datum := data.datum i
  let copies := affinePairCopies pairs
  unfold affineTwoPairTerminal twoLowerQuantity
  apply congrArg (fun z : ℂ => ‖z‖)
  unfold intervalMean intervalSum
  apply congrArg (fun z : ℂ => ((localInnerLength fixed epsilon N : ℕ) : ℂ)⁻¹ * z)
  apply Finset.sum_congr rfl
  intro n hn
  have hnlt := Finset.mem_range.mp hn
  have ht : |((0 + (n : ℤ) : ℤ) : ℝ)| ≤ 3 * (localInnerLength fixed epsilon N : ℝ) := by
    simp only [zero_add, Int.cast_natCast, Nat.abs_cast]
    exact_mod_cast (show n ≤ 3 * localInnerLength fixed epsilon N by omega)
  have hstartEq (copy : AffinePairCopy a) :
      (x.val : ℤ) + (datum.step : ℤ) * (0 + (n : ℤ)) + (copies copy).offset =
        ((x.val : ℤ) + (copies copy).offset) + (datum.step : ℤ) * (0 + (n : ℤ)) := by ring
  have hpar (copy : AffinePairCopy a) :
      (copies copy).parity = (affineStaticCopies a copy).parity :=
    affinePairCopies_parity pairs copy
  have hmod (copy : AffinePairCopy a) :
      Int.ModEq (datum.returnModulus : ℤ) ((x.val : ℤ) + (copies copy).offset) (x.val : ℤ) := by
    change Int.ModEq ((data.datum i).returnModulus : ℤ) _ _
    rw [hR]
    exact Int.modEq_one
  have hstart (copy : AffinePairCopy a) :
      |(((x.val : ℤ) + (copies copy).offset : ℤ) : ℝ)| ≤ 2 * N ^ 2 :=
    affine_original_point_bound N x _ (bounds copy)
  change upperCopyProduct copies (fun z => ∏ j ∈ originalLowerWindows grid,
      twoReadoutWindowFunction fixed epsilon N c d tableC tableD datum (shiftC i) (shiftD i) j z)
      ((x.val : ℤ) + (datum.step : ℤ) * (0 + (n : ℤ))) = _
  rw [original_lower_population_factorization grid copies]
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro p _
    let pair := retainedPopulationEnum (AffinePairCopy a) grid p
    have hmem := Finset.mem_filter.1 pair.2.property
    have hlow := hmem.1
    simp only [originalLowerWindows, Finset.mem_sigma, Finset.mem_univ, true_and,
      Finset.mem_Icc] at hlow
    have hrad : localBaseRadix fixed epsilon N pair.2.val.1.2.1 = localRadix fixed epsilon N := by
      rw [(fixed.retained_group_base pair.2.val.1 hmem.2.1).2, localBaseRadix_reference]
    have hslope := (hexact i hi x).1 pair.2.val.1 hmem.2.1
    have htarget : ((grid.targetModulus : ℕ) : ℝ) =
        (localBaseRadix fixed epsilon N pair.2.val.1.2.1 : ℝ) ^ pair.2.val.2 := by
      rw [hrad, hmem.2.2, LocalGrid.targetModulus, Nat.cast_pow]
    dsimp only
    rw [hstartEq pair.1, hpar pair.1]
    rw [conj_twoReadoutWindowFunction_exact grid data slopes hexact i hi x c d tableC
      tableD (shiftC i) (shiftD i) pair.2.val hlow.2 _ (hstart pair.1) (hmod pair.1) _ _ ht]
    simp only [twoRetainedCells, retainedTwoShifts, originalTwoShift,
      originalAffinePopulationDatumAtEpsilon, affineLowerDatumAtEpsilon,
      retainedAffinePopulationWindowsAtEpsilon, originalAffinePopulationWindowAtEpsilon,
      AffineLowerWindowAtEpsilon.start]
    rw [htarget, hslope, hrad]
    apply congrArg₂ (· * ·) <;> congr 3 <;> push_cast <;> ring
  · apply Finset.prod_congr rfl
    intro p _
    let pair := discardedPopulationEnum (AffinePairCopy a) grid p
    have hmem := Finset.mem_filter.1 pair.2.property
    have hlow := hmem
    simp only [originalLowerWindows, Finset.mem_sigma, Finset.mem_univ, true_and,
      Finset.mem_Icc] at hlow
    dsimp only
    rw [hstartEq pair.1, hpar pair.1]
    rw [conj_twoReadoutWindowFunction_exact grid data slopes hexact i hi x c d tableC
      tableD (shiftC i) (shiftD i) pair.2.val hlow.1.2 _ (hstart pair.1) (hmod pair.1) _ _ ht]
    simp only [twoDiscardedCells, discardedTwoShifts, discardedRadices, originalTwoShift,
      originalAffinePopulationDatumAtEpsilon, affineLowerDatumAtEpsilon,
      discardedAffinePopulationWindowsAtEpsilon, originalAffinePopulationWindowAtEpsilon,
      AffineLowerWindowAtEpsilon.start, AffineLowerWindowAtEpsilon.modulus, Nat.cast_pow]
    rfl

/-! ## The terminal moment -/

/-- The cap on the cube dimension of the retained test in the affine branch. -/
def affineTwoCubeCap {shape : LocalShape} (fixed : LocalFixed shape) (epsilon : ℝ) : ℕ :=
  Fintype.card (AffinePairCopy.{0} (affineDirectionsAtEpsilon fixed epsilon)) *
    localWindowCapAtEpsilon fixed epsilon + 1

/-- The cap on the number of retained copies in the affine branch. -/
def affineTwoCopyCap {shape : LocalShape} (fixed : LocalFixed shape) (epsilon : ℝ) : ℕ :=
  Fintype.card (AffinePairCopy.{0} (affineDirectionsAtEpsilon fixed epsilon)) *
    localWindowCapAtEpsilon fixed epsilon

/-- Paper, `integer-fixed.tex` for `s = 1`: the terminal two-readout moment of the
affine stage at a fixed smaller epsilon, under the original pair kernel and the original bad
event; the retained Haar term is bounded by `DilTwoRetainedTest`. -/
theorem eventually_affine_terminal_two_moment_atEpsilon {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : shape.degree = 1)
    (hretained : fixed.retained = {fixed.reference}) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hsmaller : epsilon ≤ localEpsilon fixed) (c d : ℕ) (hd : 1 ≤ d) (hdc : d ≤ c) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed epsilon N)
      (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ),
      (∀ j ∈ originalFullWindows fixed epsilon N, ∀ v,
        v < localBaseRadix fixed epsilon N j.1.2.1 → ‖tableC j v‖ ≤ 1 ∧ ‖tableD j v‖ ≤ 1) →
      (∀ j ∈ originalDiscardedWindows grid, ∀ v,
        v < localBaseRadix fixed epsilon N j.1.2.1 → ‖tableC j v‖ = 1 ∧ ‖tableD j v‖ = 1) →
      ∀ (zeta retainedConstant : ℝ), 0 ≤ retainedConstant →
      DilTwoRetainedTest (shape.base fixed.reference.2.1) (dilTwoRadixExponent fixed epsilon N)
        c d (shape.base_ge_two fixed.reference.2.1)
        (tableC ⟨fixed.reference, grid.retainedHeight⟩)
        (tableD ⟨fixed.reference, grid.retainedHeight⟩) (affineTwoCubeCap fixed epsilon)
        (affineTwoCopyCap fixed epsilon) zeta retainedConstant →
      ∀ (count : ℕ) (data : LocalData shape count), DilTwoHypotheses grid data →
      ∀ (shiftC shiftD : Fin count → LocalLabel shape → ℝ)
        (hroot : ∀ i, 0 < data.mass i → LocalRootTests grid (data.datum i))
        (hQ : 4 ≤ localRadix fixed epsilon N)
        (hfallback : originalUpperFallback grid ∈ originalUpperWindows grid),
      ∃ event : Finset (Fin count × Fin (localOuterLength N)),
        localEventMass data N event ≤ fixed.badBound / (localRadix fixed epsilon N : ℝ) ∧
        ∀ sigma : ℝ, (localRadix fixed epsilon N : ℝ) ^ (-1 / 10 : ℝ) ≤ sigma → sigma ≤ 1 →
          (∫ point in affineExtendedGood data event,
            affineTwoPairTerminal fixed grid c d tableC tableD (data.datum point.1)
              (shiftC point.1) (shiftD point.1) point.2.2 (point.2.1.val : ℤ) ^
              (2 ^ (Fintype.card (OriginalDiscardedPopulation
                (AffinePairCopy.{0} (affineDirectionsAtEpsilon fixed epsilon)) grid) + 1))
            ∂affineExtendedMeasure data (affineOriginalPairKernel grid data hs hroot hQ
              (affineDirectionsAtEpsilon fixed epsilon) (originalUpperFallback grid)
              hfallback)) ≤
            (24 / sigma) ^ (Fintype.card (OriginalDiscardedPopulation
                (AffinePairCopy.{0} (affineDirectionsAtEpsilon fixed epsilon)) grid) + 1) *
              (twoRetainedConstant fixed c retainedConstant *
                (localRadix fixed epsilon N : ℝ) ^ (-zeta)) +
            lowerErrorConstant (Fintype.card (OriginalDiscardedPopulation
                (AffinePairCopy.{0} (affineDirectionsAtEpsilon fixed epsilon)) grid) + 1)
                (2 * c * d * Fintype.card (OriginalRetainedPopulation
                  (AffinePairCopy.{0} (affineDirectionsAtEpsilon fixed epsilon)) grid)) 1
                (2 * c * localBaseCap shape) * sigma * fixed.massBound := by
  let directions := affineDirectionsAtEpsilon fixed epsilon
  let κ : Type := AffinePairCopy directions
  let A := Fintype.card κ * localWindowCapAtEpsilon fixed epsilon
  filter_upwards [eventually_local_height_cap_atEpsilon fixed hepsilon,
    eventually_original_lower_lt_upper_atEpsilon fixed hepsilon hsmaller,
    eventual_local_radix_bounds_atEpsilon fixed hepsilon,
    eventually_original_lower_lengths_atEpsilon fixed hepsilon A,
    eventually_ge_atTop (1 : ℝ),
    eventually_affine_cube_budget_atEpsilon fixed hs hepsilon hsmaller directions]
    with N hheight hstrict hradix hlength hN hbudget
  intro grid tableC tableD hboundT hunit zeta retainedConstant hK hretTest count data hh
    shiftC shiftD hroot hQ hfallback
  obtain ⟨_, hmassData, _, ⟨slopes, hexact, htests⟩, hoffset⟩ := hh
  have hZ : 0 < localOuterLength N := affinePoolLengthAtEpsilon_pos fixed epsilon hN 1
  have hb : directions * localRadix fixed epsilon N ^ 200 ≤ localOuterLength N :=
    (Nat.mul_le_mul_right _ (Nat.le_succ directions)).trans (hbudget _ le_rfl).1
  have hQ1 : 1 ≤ localRadix fixed epsilon N := by omega
  obtain ⟨event, hmassEvent, hslope⟩ :=
    localSlopeTests_to_lowerDraw grid data slopes (dilTwoExactAffineForm_toLocal hexact) htests hQ1
  refine ⟨event, hmassEvent, ?_⟩
  intro sigma hsigma hsigmaone
  let Omega := AffineExtendedState N count
    (Fin directions → AffineOriginalDrawSample fixed epsilon N ×
      AffineOriginalDrawSample fixed epsilon N)
  let kernel := affineOriginalPairKernel grid data hs hroot hQ directions
    (originalUpperFallback grid) hfallback
  let measure := affineExtendedMeasure data kernel
  let good : Set Omega := affineExtendedGood data event
  let Q := localRadix fixed epsilon N
  let L := localInnerLength fixed epsilon N
  let a := Fintype.card (OriginalDiscardedPopulation κ grid)
  let r := Fintype.card (OriginalRetainedPopulation κ grid)
  let copies : κ → UpperCopy := affineStaticCopies directions
  let TC := twoRetainedCells grid copies tableC
  let TD := twoRetainedCells grid copies tableD
  let UC := twoDiscardedCells grid copies tableC
  let UD := twoDiscardedCells grid copies tableD
  let radices : Fin a → ℕ := discardedRadices grid
  let bounds (point : Omega) : ∀ copy : κ,
      |((affinePairCopies point.2.2 copy).offset : ℝ)| ≤ localOuterLength N :=
    affinePairCopies_bound point.2.2 hb
  let actual : Omega → LowerAffineDatum a r := fun point =>
    originalAffinePopulationDatumAtEpsilon grid (data.datum point.1) point.2.1
      (slopes point.1 point.2.1) (affinePairCopies point.2.2) (bounds point) 0 0
  let sC : Omega → Fin r → ℝ := fun point => retainedTwoShifts grid (shiftC point.1)
  let sD : Omega → Fin r → ℝ := fun point => retainedTwoShifts grid (shiftD point.1)
  let uC : Omega → Fin a → ℝ := fun point => discardedTwoShifts grid (shiftC point.1)
  let uD : Omega → Fin a → ℝ := fun point => discardedTwoShifts grid (shiftD point.1)
  let f : Omega → ℝ := fun point => affineTwoPairTerminal fixed grid c d tableC tableD
    (data.datum point.1) (shiftC point.1) (shiftD point.1) point.2.2 (point.2.1.val : ℤ)
  have hmeasure : measure.real Set.univ ≤ fixed.massBound := by
    rw [affineExtendedMeasure_mass data kernel hZ]
    exact hmassData
  have hgood : MeasurableSet good := (Set.toFinite good).measurableSet
  have hcounts := original_lower_population_cards_le_atEpsilon (κ := κ) grid
    (fun b => (hheight grid b).1)
  have ha : a ≤ A := hcounts.2
  have hr : r ≤ A := hcounts.1
  have hQpos : 0 < Q := by dsimp only [Q]; omega
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQpos
  have hsigmaPos : 0 < sigma := (Real.rpow_pos_of_pos hQr _).trans_le hsigma
  have hC1 : (1 : ℝ) ≤ localBaseCap shape := by exact_mod_cast localBaseCap_ge_one shape
  have hfull (j : OriginalWindowIndex shape) (hj : j ∈ originalLowerWindows grid) :
      j ∈ originalFullWindows fixed epsilon N := by
    rw [original_windows_partition grid (fun b => (hstrict grid b).le)]
    exact Finset.mem_union_left _ hj
  have hretTable (T : OriginalWindowIndex shape → ℕ → ℂ)
      (hT : ∀ j ∈ originalFullWindows fixed epsilon N, ∀ v,
        v < localBaseRadix fixed epsilon N j.1.2.1 → ‖T j v‖ ≤ 1) :
      ∀ j v, v < Q → ‖twoRetainedCells grid copies T j v‖ ≤ 1 := by
    intro j v hv
    let pair := retainedPopulationEnum κ grid j
    have hmem := Finset.mem_filter.mp pair.2.property
    have hbase := (fixed.retained_group_base pair.2.val.1 hmem.2.1).2
    have hradixEq : localBaseRadix fixed epsilon N pair.2.val.1.2.1 = Q := by
      rw [hbase, localBaseRadix_reference]
    change ‖conjugatePow _ (T pair.2.val v)‖ ≤ 1
    rw [norm_conjugatePow]
    exact hT pair.2.val (hfull pair.2.val hmem.1) v (by simpa only [hradixEq] using hv)
  have hTC := hretTable tableC (fun j hj v hv => (hboundT j hj v hv).1)
  have hTD := hretTable tableD (fun j hj v hv => (hboundT j hj v hv).2)
  have hdisTable (T : OriginalWindowIndex shape → ℕ → ℂ)
      (hT : ∀ j ∈ originalDiscardedWindows grid, ∀ v,
        v < localBaseRadix fixed epsilon N j.1.2.1 → ‖T j v‖ = 1) :
      ∀ j v, v < radices j → ‖twoDiscardedCells grid copies T j v‖ = 1 := by
    intro j v hv
    change ‖conjugatePow _ (T (discardedPopulationEnum κ grid j).2.val v)‖ = 1
    rw [norm_conjugatePow]
    exact hT _ (discardedPopulationEnum κ grid j).2.property v hv
  have hUC := hdisTable tableC (fun j hj v hv => (hunit j hj v hv).1)
  have hUD := hdisTable tableD (fun j hj v hv => (hunit j hj v hv).2)
  have hradices : ∀ j, 4 ≤ radices j ∧ radices j ≤ Q := fun j =>
    ⟨(hradix.2 _).2.2, localBaseRadix_le_selected fixed epsilon N _⟩
  have hcompare : ∀ j, (Q : ℝ) ≤ (localBaseCap shape : ℝ) * radices j := fun j =>
    localBaseRadix_comparison fixed epsilon N _
  have hpadRadices : ∀ j : Fin (a + 1),
      4 ≤ (Fin.cons (α := fun _ => ℕ) Q radices) j ∧
        (Fin.cons (α := fun _ => ℕ) Q radices) j ≤ Q := by
    intro j
    exact Fin.cases ⟨hQ, le_rfl⟩ hradices j
  have hpadCompare : ∀ j : Fin (a + 1),
      (Q : ℝ) ≤ (localBaseCap shape : ℝ) * (Fin.cons (α := fun _ => ℕ) Q radices) j := by
    intro j
    refine Fin.cases ?_ hcompare j
    exact le_mul_of_one_le_left (Nat.cast_nonneg Q) hC1
  have hpadUnit (U : Fin a → ℕ → ℂ) (hU : ∀ j v, v < radices j → ‖U j v‖ = 1) :
      ∀ j : Fin (a + 1), ∀ v,
        v < (Fin.cons (α := fun _ => ℕ) Q radices) j →
          ‖(Fin.cons (α := fun _ => ℕ → ℂ) (fun _ => 1) U) j v‖ = 1 := by
    intro j
    refine Fin.cases ?_ hU j
    intro v _
    simp
  have htestsPad : ∀ point ∈ good,
      SlopeNonresonance Q 50 (actual point).pad.retainedSlope 30 ∧
        ∀ j, LowerSlopeAlternative Q 50 ((actual point).pad.discardedSlopes j)
          (actual point).pad.retainedSlope := by
    intro point hpoint
    have ht := hslope point.1 hpoint.1 point.2.1 hpoint.2
    refine ⟨ht.1, fun j => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) j
    · exact zero_lower_slope_alternative hQ1 ht.1
    · let window := discardedAffinePopulationWindowsAtEpsilon grid (affinePairCopies point.2.2)
        (bounds point) i
      have hh := ht.2 window.label window.height window.height_pos window.height_le
        (discardedAffinePopulationWindowsAtEpsilon_isDiscarded grid _ _ i)
      simpa only [LowerAffineDatum.pad, Fin.cons_succ, actual,
        originalAffinePopulationDatumAtEpsilon, affineLowerDatumAtEpsilon,
        AffineLowerWindowAtEpsilon.modulus, Nat.cast_pow] using hh
  have hlower := integrated_twoLowerQuantity_power_le measure good hgood
    (by omega : 0 < a + 1) hQ hlength.1 hlength.2.1 (hlength.2.2 a ha) hd hdc
    TC TD hTC hTD sC sD (Fin.cons (α := fun _ => ℕ) Q radices) hpadRadices
    (Fin.cons (α := fun _ => ℕ → ℂ) (fun _ => 1) UC)
    (Fin.cons (α := fun _ => ℕ → ℂ) (fun _ => 1) UD) (hpadUnit UC hUC) (hpadUnit UD hUD)
    (fun point => Fin.cons 0 (uC point)) (fun point => Fin.cons 0 (uD point))
    hC1 hpadCompare hsigma hsigmaone (fun point => (actual point).pad) htestsPad
  have heq : (∫ point in good, f point ^ (2 ^ (a + 1)) ∂measure) =
      ∫ point in good, twoLowerQuantity Q L c d TC TD (sC point) (sD point)
        (Fin.cons (α := fun _ => ℕ) Q radices)
        (Fin.cons (α := fun _ => ℕ → ℂ) (fun _ => 1) UC)
        (Fin.cons (α := fun _ => ℕ → ℂ) (fun _ => 1) UD)
        (Fin.cons 0 (uC point)) (Fin.cons 0 (uD point)) (actual point).pad ^ (2 ^ (a + 1))
        ∂measure := by
    apply setIntegral_congr_fun hgood
    intro point hpoint
    apply congrArg (fun z : ℝ => z ^ (2 ^ (a + 1)))
    rw [twoLowerQuantity_pad]
    have hr0 := hroot point.1 hpoint.1
    rw [LocalRootTests, ite_eq_left hs] at hr0
    exact affineTwoPairTerminal_eq_twoLower fixed grid c d tableC tableD data slopes hexact
      shiftC shiftD point.1 hpoint.1 hr0.1 point.2.1 point.2.2 (bounds point)
  rw [heq]
  have hwin (j : Fin r) : (retainedPopulationEnum κ grid j).2.val =
      ⟨fixed.reference, grid.retainedHeight⟩ := by
    have hmem := (Finset.mem_filter.mp (retainedPopulationEnum κ grid j).2.property).2
    obtain ⟨hl, hht⟩ := hmem
    rw [hretained, Finset.mem_singleton] at hl
    exact Sigma.ext hl (heq_of_eq hht)
  let cellC := tableC ⟨fixed.reference, grid.retainedHeight⟩
  let cellD := tableD ⟨fixed.reference, grid.retainedHeight⟩
  let par : Fin r → ℕ := fun j => (copies (retainedPopulationEnum κ grid j).1).parity
  have hTCeq : TC = fun j v => conjugatePow (par j) (cellC v) := by
    funext j v
    simp only [TC, twoRetainedCells, par, cellC]
    rw [hwin j]
  have hTDeq : TD = fun j v => conjugatePow (par j) (cellD v) := by
    funext j v
    simp only [TD, twoRetainedCells, par, cellD]
    rw [hwin j]
  let sref : Omega → ℝ := fun point => originalTwoShift fixed epsilon N
    (shiftC point.1) ⟨fixed.reference, grid.retainedHeight⟩
  have hsC (point : Omega) (j : Fin r) : sC point j = sref point := by
    simp only [sC, retainedTwoShifts, sref]
    rw [hwin j]
  let ρ : Omega → Fin r → ℝ := fun point => (actual point).retainedOffsets
  let β : Omega → Fin r → ℝ := fun point j => (c : ℝ) * ρ point j
  let β' : Omega → Fin r → ℝ := fun point j =>
    (d : ℝ) * ρ point j + sD point j + (d : ℝ) * Int.fract (-sref point / c)
  have hc : 0 < c := by omega
  have hpt (point : Omega) :
      Automata.functionWindowCorrelation (volume : Measure UnitAddCircle)
        (ArithmeticTools.twoSlopeProduct (AddMonoidHom.id UnitAddCircle) Q c d TC TD
          (fun j => (c : ℝ) * (actual point).pad.retainedOffsets j + sC point j)
          (fun j => (d : ℝ) * (actual point).pad.retainedOffsets j + sD point j)) (a + 1) =
      Automata.functionWindowCorrelation (volume : Measure UnitAddCircle)
        (ArithmeticTools.twoSlopeProduct (AddMonoidHom.id UnitAddCircle) Q c d
          (fun j v => conjugatePow (par j) (cellC v)) (fun j v => conjugatePow (par j) (cellD v))
          (β point) (β' point)) (a + 1) := by
    rw [hTCeq, hTDeq]
    have hfun : (fun j => (c : ℝ) * (actual point).pad.retainedOffsets j + sC point j) =
        fun j => β point j + sref point := by
      funext j
      rw [hsC point j]
      rfl
    rw [hfun, twoSlope_correlation_shift Q c d hc _ _ (β point) _ (sref point) (a + 1)]
    rfl
  let zeroCopy : κ := affinePairZeroCopy directions
  have hsel (point : Omega) : β point (referencePopulationIndex grid zeroCopy) = 0 := by
    simp only [β, ρ, actual]
    rw [originalAffinePopulationDatumAtEpsilon_reference grid (data.datum point.1) point.2.1
      (slopes point.1 point.2.1) (affinePairCopies point.2.2) (bounds point) 0 0 zeroCopy
      (congrArg UpperCopy.offset (affinePairCopies_zero point.2.2)), mul_zero]
  have hmargβ : ∀ j, j ≠ referencePopulationIndex grid zeroCopy →
      OriginalMarginalBound measure good
        (fun ω => windowOffsetResidues (pow_pos (by
          have := shape.base_ge_two fixed.reference.2.1; omega : 0 < shape.base fixed.reference.2.1)
          (dilTwoRadixExponent fixed epsilon N)) (β ω) j)
        ((c : ℝ) * (2 * originalOffsetArcConstant fixed.offsetBound fixed.massBound)) := by
    intro j hj
    exact originalMarginalBound_mul measure good (localRadix_positive fixed epsilon N)
      c hc ρ j (affineOriginalPopulation_marginal_atEpsilon grid data hs hroot hQ hZ hmassData
        hoffset directions (originalUpperFallback grid) hfallback good ρ
        (fun point j => originalAffinePopulationDatumAtEpsilon_offset grid data point
          (slopes point.1 point.2.1) (bounds point) 0 0 j) j hj)
  have hra : a + 1 ≤ affineTwoCubeCap fixed epsilon := Nat.add_le_add_right ha 1
  have hrr : r ≤ affineTwoCopyCap fixed epsilon := hr
  have htest := hretTest (a + 1) hra r r hrr hrr (referencePopulationIndex grid zeroCopy) par par
  have hbridge := setIntegral_le_of_twoSlopesTableBound measure good (a + 1)
    (shape.base fixed.reference.2.1) (dilTwoRadixExponent fixed epsilon N) c d
    (shape.base_ge_two fixed.reference.2.1) _ _ _ hK htest β β' hsel hmargβ hmeasure
  have hQcast : ((shape.base fixed.reference.2.1 : ℝ) ^
      dilTwoRadixExponent fixed epsilon N) = (Q : ℝ) := by
    simp only [Q, localRadix, dilTwoRadixExponent, Nat.cast_pow]
  rw [hQcast] at hbridge
  have hretainedIntegral :
      (∫ point in good, Automata.functionWindowCorrelation (volume : Measure UnitAddCircle)
        (ArithmeticTools.twoSlopeProduct (AddMonoidHom.id UnitAddCircle) Q c d TC TD
          (fun j => (c : ℝ) * (actual point).pad.retainedOffsets j + sC point j)
          (fun j => (d : ℝ) * (actual point).pad.retainedOffsets j + sD point j)) (a + 1)
          ∂measure) ≤
        twoRetainedConstant fixed c retainedConstant * (Q : ℝ) ^ (-zeta) := by
    rw [setIntegral_congr_fun hgood (fun point _ => hpt point)]
    refine hbridge.trans_eq ?_
    simp only [twoRetainedConstant]
  have hright := mul_le_mul_of_nonneg_left hretainedIntegral
    (pow_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 24) hsigmaPos.le) (a + 1))
  have herror := mul_le_mul_of_nonneg_left
    ((measureReal_mono (Set.subset_univ good) (μ := measure)).trans hmeasure)
    (mul_nonneg (lowerErrorConstant_nonneg (a + 1) (2 * c * d * r) 1
      (by positivity : (0 : ℝ) ≤ 2 * c * localBaseCap shape)) hsigmaPos.le)
  exact hlower.trans (add_le_add hright herror)

end GelfondSarnak.AutomaticOrbits
