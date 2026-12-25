import GelfondSarnak.Local.OriginalCellContraction
import GelfondSarnak.Transfer.WindowCellDecomposition

/-! # Finite convexification of the actual original cell mean

Only the ordinary original tables are expanded. Every retained table,
including the original reference, is literally unchanged in every branch.
The expansion is performed before any norm, difference, or conditioning.
The original data masses and data-only amplitudes are unchanged, and the
absolute mass of the external finite mixture is exactly one.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets Filter

/-- The original windows outside the unchanged retained population. -/
def originalOrdinaryCellWindows {shape : LocalShape} {fixed : LocalFixed shape}
    {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N) :
    Finset (OriginalWindowIndex shape) :=
  originalFullWindows fixed (localEpsilon fixed) N \ originalRetainedWindows grid

/-- One external Boolean choice for each ordinary original table. -/
abbrev OriginalCellMixtureIndex {shape : LocalShape} {fixed : LocalFixed shape}
    {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N) :=
  {j // j ∈ originalOrdinaryCellWindows grid} → Bool

/-- The constant coefficient of every branch of the ordinary-table mixture. -/
def originalCellMixtureCoefficient {shape : LocalShape} {fixed : LocalFixed shape}
    {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N) : ℂ :=
  ((2 : ℂ) ^ Fintype.card {j // j ∈ originalOrdinaryCellWindows grid})⁻¹

/-- Paper: b:thm-window-transfer.
The exact ordinary-table mixture has total absolute coefficient mass one. -/
theorem originalCellMixture_mass {shape : LocalShape} {fixed : LocalFixed shape}
    {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N) :
    (∑ _choice : OriginalCellMixtureIndex grid,
      ‖originalCellMixtureCoefficient grid‖) = 1 :=
  Automata.unitModulus_expansion_mass

private theorem intervalMean_sum_mul {κ : Type*} [Fintype κ]
    (L : ℕ) (coefficient : κ → ℂ) (f : κ → ℤ → ℂ) :
    intervalMean 0 L (fun z => ∑ k, coefficient k * f k z) =
      ∑ k, coefficient k * intervalMean 0 L (f k) := by
  simp only [intervalMean_zero_eq_fin_sum]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.mul_sum, mul_div_assoc]

/-- Paper: b:thm-window-transfer.
The retained test depends only on the unchanged original retained tables;
it does not inspect any ordinary replacement table. -/
theorem windowRetainedTest_congr_on_retained {shape : LocalShape}
    {fixed : LocalFixed shape} {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N)
    (table replacement : OriginalWindowIndex shape → ℕ → ℂ)
    (hkeep : ∀ j ∈ originalRetainedWindows grid, replacement j = table j)
    (zeta constant : ℝ) :
    WindowRetainedTest grid (fun label height => replacement ⟨label, height⟩)
        zeta constant ↔
      WindowRetainedTest grid (fun label height => table ⟨label, height⟩)
        zeta constant := by
  have hproduct (offset : WindowRetainedIndex grid → ℝ) (x : UnitAddCircle) :
      windowRetainedProduct grid (fun label height => replacement ⟨label, height⟩)
          offset x =
        windowRetainedProduct grid (fun label height => table ⟨label, height⟩)
          offset x := by
    unfold windowRetainedProduct
    apply Finset.prod_congr rfl
    intro index _
    dsimp only
    rw [hkeep _ (retainedPopulationEnum (WindowTerminalCopy fixed) grid index).2.property]
  have hcorrelation (offset : WindowRetainedIndex grid → ℝ) :
      windowRetainedCorrelation grid
          (fun label height => replacement ⟨label, height⟩) offset =
        windowRetainedCorrelation grid
          (fun label height => table ⟨label, height⟩) offset := by
    unfold windowRetainedCorrelation
    simp_rw [hproduct]
  unfold WindowRetainedTest
  simp_rw [hcorrelation]

/-- Paper: b:thm-window-transfer.
The entire original double mean is an exact finite unit-table mixture.
Only actual cells require bounds; every retained table is unchanged at
all entries, and every ordinary branch is unit modulus at all entries. -/
theorem exists_original_cell_unit_mixture {shape : LocalShape}
    {fixed : LocalFixed shape} {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N)
    (hheight : ∀ a, grid.lowerHeight a ≤ localUpperHeight fixed (localEpsilon fixed) N a)
    (table : OriginalWindowIndex shape → ℕ → ℂ)
    (hbound : ∀ j ∈ originalFullWindows fixed (localEpsilon fixed) N,
      ∀ v, v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 → ‖table j v‖ ≤ 1) :
    ∃ branch : OriginalCellMixtureIndex grid → OriginalWindowIndex shape → ℕ → ℂ,
      (∀ choice j, j ∈ originalRetainedWindows grid → branch choice j = table j) ∧
      (∀ choice j, j ∈ originalOrdinaryCellWindows grid → ∀ v, ‖branch choice j v‖ = 1) ∧
      (∀ choice j, j ∈ originalFullWindows fixed (localEpsilon fixed) N →
        ∀ v, v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 →
          ‖branch choice j v‖ ≤ 1) ∧
      (∀ datum : LocalDatum shape,
        originalCellInnerMean fixed (localEpsilon fixed) N table datum =
          ∑ choice : OriginalCellMixtureIndex grid,
            originalCellMixtureCoefficient grid *
              originalCellInnerMean fixed (localEpsilon fixed) N (branch choice) datum) := by
  let ordinary := originalOrdinaryCellWindows grid
  let ι := {j // j ∈ ordinary}
  have hretained : originalRetainedWindows grid ⊆
      originalFullWindows fixed (localEpsilon fixed) N := by
    intro j hj
    rw [original_windows_partition grid hheight]
    exact Finset.mem_union_left _ (Finset.mem_filter.mp hj).1
  obtain ⟨first, second, hfirst, hsecond, hmean⟩ :=
    Transfer.exists_unitModulus_actualCell_tables
      (fun i : ι => localBaseRadix fixed (localEpsilon fixed) N i.val.1.2.1)
      (fun i : ι => table i.val)
      (fun i v hv => hbound i.val (Finset.mem_sdiff.mp i.property).1 v hv)
  let branch : OriginalCellMixtureIndex grid → OriginalWindowIndex shape → ℕ → ℂ :=
    fun choice j v => if hj : j ∈ ordinary then
      if choice ⟨j, hj⟩ then first ⟨j, hj⟩ v else second ⟨j, hj⟩ v
      else table j v
  have hkeep (choice : OriginalCellMixtureIndex grid) (j : OriginalWindowIndex shape)
      (hj : j ∈ originalRetainedWindows grid) : branch choice j = table j := by
    have hnot : j ∉ ordinary := fun h => (Finset.mem_sdiff.mp h).2 hj
    funext v
    simp only [branch, dif_neg hnot]
  have hunit (choice : OriginalCellMixtureIndex grid) (j : OriginalWindowIndex shape)
      (hj : j ∈ ordinary) (v : ℕ) : ‖branch choice j v‖ = 1 := by
    dsimp only [branch]
    rw [dif_pos hj]
    split_ifs
    · exact hfirst ⟨j, hj⟩ v
    · exact hsecond ⟨j, hj⟩ v
  have hbranchBound (choice : OriginalCellMixtureIndex grid)
      (j : OriginalWindowIndex shape)
      (hj : j ∈ originalFullWindows fixed (localEpsilon fixed) N)
      (v : ℕ) (hv : v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1) :
      ‖branch choice j v‖ ≤ 1 := by
    by_cases ho : j ∈ ordinary
    · exact (hunit choice j ho v).le
    · simpa only [branch, dif_neg ho] using hbound j hj v hv
  have hpoint (datum : LocalDatum shape) (z : ℤ) :
      originalCellIntegerFunction fixed (localEpsilon fixed) N table datum z =
        ∑ choice : OriginalCellMixtureIndex grid, originalCellMixtureCoefficient grid *
          originalCellIntegerFunction fixed (localEpsilon fixed) N (branch choice) datum z := by
    let readout (j : OriginalWindowIndex shape) : ℕ :=
      windowReadout (localBaseRadix fixed (localEpsilon fixed) N j.1.2.1)
        ((datum.polynomial j.1).eval (z : ℝ) /
          (localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 : ℝ) ^ j.2)
    let retained := ∏ j ∈ originalRetainedWindows grid, table j (readout j)
    let value (choice : OriginalCellMixtureIndex grid) : ℂ :=
      ∏ i : ι, if choice i then first i (readout i.val) else second i (readout i.val)
    have hsplit (cell : OriginalWindowIndex shape → ℕ → ℂ) :
        originalCellIntegerFunction fixed (localEpsilon fixed) N cell datum z =
          e (datum.twist.eval (z : ℝ)) *
            ((∏ i : ι, cell i.val (readout i.val)) *
              ∏ j ∈ originalRetainedWindows grid, cell j (readout j)) := by
      change e (datum.twist.eval (z : ℝ)) *
          (∏ j ∈ originalFullWindows fixed (localEpsilon fixed) N, cell j (readout j)) = _
      rw [← Finset.prod_sdiff hretained]
      congr 2
      exact (Finset.prod_coe_sort (originalOrdinaryCellWindows grid)
        (fun x => cell x (readout x))).symm
    have hordinary : (∏ i : ι, table i.val (readout i.val)) =
        originalCellMixtureCoefficient grid *
          ∑ choice : OriginalCellMixtureIndex grid, value choice := by
      calc
        _ = ∏ i : ι, (first i (readout i.val) + second i (readout i.val)) / 2 := by
          apply Finset.prod_congr rfl
          intro i _
          exact hmean i (readout i.val)
            (windowReadout_lt
              (localBaseRadix_pos_for_cells fixed (localEpsilon fixed) N i.val.1.2.1) _)
        _ = _ := Automata.prod_unitModulus_average _ _
    have hbranch (choice : OriginalCellMixtureIndex grid) :
        originalCellIntegerFunction fixed (localEpsilon fixed) N (branch choice) datum z =
          e (datum.twist.eval (z : ℝ)) * (value choice * retained) := by
      rw [hsplit]
      have ho : (∏ i : ι, branch choice i.val (readout i.val)) = value choice := by
        apply Finset.prod_congr rfl
        intro i _
        dsimp only [branch, value]
        rw [dif_pos i.property]
      have hr : (∏ j ∈ originalRetainedWindows grid, branch choice j (readout j)) =
          retained := by
        apply Finset.prod_congr rfl
        intro j hj
        rw [hkeep choice j hj]
      rw [ho, hr]
    calc
      _ = e (datum.twist.eval (z : ℝ)) *
          ((originalCellMixtureCoefficient grid *
            ∑ choice : OriginalCellMixtureIndex grid, value choice) * retained) := by
        rw [hsplit, hordinary]
      _ = ∑ choice : OriginalCellMixtureIndex grid,
          originalCellMixtureCoefficient grid *
            (e (datum.twist.eval (z : ℝ)) * (value choice * retained)) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro choice _
        ring
      _ = _ := by
        apply Finset.sum_congr rfl
        intro choice _
        rw [hbranch]
  refine ⟨branch, hkeep, hunit, hbranchBound, ?_⟩
  intro datum
  have hinner (cell : OriginalWindowIndex shape → ℕ → ℂ) :
      originalCellInnerAt fixed (localEpsilon fixed) N cell datum =
        fun z : ℤ => intervalMean 0 (localInnerLength fixed (localEpsilon fixed) N)
          (fun t => originalCellIntegerFunction fixed (localEpsilon fixed) N cell datum
            (z + (datum.step : ℤ) * t)) := rfl
  simp_rw [originalCellInnerMean_eq_original, hinner, hpoint datum, intervalMean_sum_mul]

/-- Paper: b:thm-window-transfer.
An exact finite mixture passes through the unchanged data masses and
allowed data-only amplitude by the triangle inequality. No new event or
normalization of the original finite data measure is introduced. -/
theorem originalCellContractionQuantity_le_mixture {κ : Type*} [Fintype κ]
    {shape : LocalShape} (fixed : LocalFixed shape) (epsilon N : ℝ)
    (table : OriginalWindowIndex shape → ℕ → ℂ)
    (branch : κ → OriginalWindowIndex shape → ℕ → ℂ) (coefficient : κ → ℂ)
    (hmean : ∀ datum : LocalDatum shape,
      originalCellInnerMean fixed epsilon N table datum =
        ∑ k, coefficient k * originalCellInnerMean fixed epsilon N (branch k) datum)
    {count : ℕ} (data : LocalData shape count) (amplitude : Fin count → ℂ) :
    originalCellContractionQuantity fixed epsilon N table data amplitude ≤
      ∑ k, ‖coefficient k‖ *
        originalCellContractionQuantity fixed epsilon N (branch k) data amplitude := by
  unfold originalCellContractionQuantity
  calc
    _ ≤ ∑ i, ∑ k, ‖coefficient k‖ *
        (data.mass i * ‖amplitude i * originalCellInnerMean fixed epsilon N (branch k)
          (data.datum i)‖) := by
      apply Finset.sum_le_sum
      intro i _
      rw [hmean, Finset.mul_sum]
      calc
        _ ≤ data.mass i * ∑ k,
            ‖amplitude i * (coefficient k *
              originalCellInnerMean fixed epsilon N (branch k) (data.datum i))‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (data.mass_nonneg i)
        _ = _ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          rw [show amplitude i * (coefficient k *
              originalCellInnerMean fixed epsilon N (branch k) (data.datum i)) =
            coefficient k * (amplitude i *
              originalCellInnerMean fixed epsilon N (branch k) (data.datum i)) by ring,
            norm_mul]
          ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]

/-- Paper: b:thm-window-transfer.
All original cell tables may be bounded, including zeros. The retained
random-offset test is exactly the supplied test on the unchanged original
retained functions. The constants precede the scale, grids, tables, data,
and amplitudes, and are the same as in the unit-ordinary local theorem. -/
theorem exists_original_cell_contraction_bounded {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree)
    (zeta retainedConstant : ℝ) (hzeta : 0 < zeta)
    (hretainedConstant : 0 ≤ retainedConstant) :
    ∃ gain constant : ℝ, 0 < gain ∧ 0 < constant ∧
      ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
        (table : OriginalWindowIndex shape → ℕ → ℂ),
        (∀ j ∈ originalFullWindows fixed (localEpsilon fixed) N,
          ∀ v, v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 →
            ‖table j v‖ ≤ 1) →
        WindowRetainedTest grid (fun label height => table ⟨label, height⟩)
          zeta retainedConstant →
        ∀ (count : ℕ) (data : LocalData shape count), LocalHypotheses grid data →
        ∀ (amplitude : Fin count → ℂ), (∀ i, ‖amplitude i‖ ≤ 1) →
        originalCellContractionQuantity fixed (localEpsilon fixed) N table data amplitude ≤
          constant * (localRadix fixed (localEpsilon fixed) N : ℝ) ^ (-gain) := by
  obtain ⟨gain, constant, hgain, hconstant, hlocal⟩ :=
    exists_original_cell_contraction_unit_ordinary fixed hs zeta retainedConstant
      hzeta hretainedConstant
  refine ⟨gain, constant, hgain, hconstant, ?_⟩
  filter_upwards [hlocal, eventually_original_lower_le_upper fixed] with N hlocal hheight
  intro grid table hbound htest count data hh amplitude hamp
  obtain ⟨branch, hkeep, hunit, hbranchBound, hmean⟩ :=
    exists_original_cell_unit_mixture grid (hheight grid) table hbound
  have hbranches (choice : OriginalCellMixtureIndex grid) :
      originalCellContractionQuantity fixed (localEpsilon fixed) N (branch choice)
          data amplitude ≤
        constant * (localRadix fixed (localEpsilon fixed) N : ℝ) ^ (-gain) := by
    apply hlocal grid (branch choice) (hbranchBound choice)
    · intro j hj v _
      apply hunit choice j _ v
      apply Finset.mem_sdiff.mpr
      constructor
      · rw [original_windows_partition grid (hheight grid)]
        exact Finset.mem_union_right _ hj
      · intro hr
        exact Finset.disjoint_left.mp (original_windows_disjoint grid)
          (Finset.mem_filter.mp hr).1 hj
    · intro j hj v _
      apply hunit choice j _ v
      apply Finset.mem_sdiff.mpr
      constructor
      · rw [original_windows_partition grid (hheight grid)]
        exact Finset.mem_union_left _ (Finset.mem_filter.mp hj).1
      · intro hr
        exact Finset.disjoint_left.mp (original_lower_partition_disjoint grid) hr hj
    · exact (windowRetainedTest_congr_on_retained grid table (branch choice)
        (hkeep choice) zeta retainedConstant).mpr htest
    · exact hh
    · exact hamp
  calc
    _ ≤ ∑ choice : OriginalCellMixtureIndex grid,
        ‖originalCellMixtureCoefficient grid‖ *
          originalCellContractionQuantity fixed (localEpsilon fixed) N (branch choice)
            data amplitude :=
      originalCellContractionQuantity_le_mixture fixed (localEpsilon fixed) N table branch
        (fun _ => originalCellMixtureCoefficient grid) hmean data amplitude
    _ ≤ ∑ _choice : OriginalCellMixtureIndex grid,
        ‖originalCellMixtureCoefficient grid‖ *
          (constant * (localRadix fixed (localEpsilon fixed) N : ℝ) ^ (-gain)) :=
      Finset.sum_le_sum (fun choice _ =>
        mul_le_mul_of_nonneg_left (hbranches choice) (norm_nonneg _))
    _ = _ := by rw [← Finset.sum_mul, originalCellMixture_mass, one_mul]

end GelfondSarnak.Local
