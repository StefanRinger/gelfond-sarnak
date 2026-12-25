import GelfondSarnak.AutomaticOrbits.TwoReadoutOriginalUpper
import GelfondSarnak.Local.BoundedWindowCellContraction

/-!
# Unit mixtures for two readouts

Paper, "Changes to local elimination for two readouts" (`integer-fixed.tex`):
"expanding each nonunit entry into two unit entries before differencing as in Lemma
`b:z1-cells`". The bounded ordinary `c`- and `d`-tables are an exact finite average of unit
tables, with one Boolean choice for every ordinary window and readout; the retained tables are
unchanged. Everything here holds at an arbitrary epsilon.

* `exists_two_unit_mixture`, `dilTwoContractionQuantity_le_mixture`;
* `dilTwoContractionQuantity_le_of_unit`: a bound valid for all bounded tables that are unit on
  the upper and discarded windows and agree with the given tables at the reference holds for the
  given bounded tables.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Classical MeasureTheory
open scoped BigOperators

namespace GelfondSarnak.AutomaticOrbits
open Parameters Targets Probability Filter Local

/-! ## The mixture of unit tables -/

/-- The original windows outside the unchanged retained population (copy of
`Local.originalOrdinaryCellWindows` at an arbitrary epsilon). -/
def twoOrdinaryWindows {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) :
    Finset (OriginalWindowIndex shape) :=
  originalFullWindows fixed epsilon N \ originalRetainedWindows grid


/-- One Boolean choice for every ordinary window and readout. -/
abbrev TwoMixtureIndex {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed (epsilon) N) :=
  ({j // j ∈ twoOrdinaryWindows grid} × Fin 2) → Bool

/-- The constant coefficient of every branch. -/
def twoMixtureCoefficient {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed (epsilon) N) : ℂ :=
  ((2 : ℂ) ^ Fintype.card ({j // j ∈ twoOrdinaryWindows grid} × Fin 2))⁻¹

theorem twoMixture_mass {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed (epsilon) N) :
    (∑ _choice : TwoMixtureIndex grid, ‖twoMixtureCoefficient grid‖) = 1 :=
  Automata.unitModulus_expansion_mass

/-- Copy of the private `Local.intervalMean_sum_mul` (`BoundedWindowCellContraction.lean`). -/
theorem twoIntervalMean_sum_mul {κ : Type*} [Fintype κ]
    (L : ℕ) (coefficient : κ → ℂ) (f : κ → ℤ → ℂ) :
    intervalMean 0 L (fun z => ∑ k, coefficient k * f k z) =
      ∑ k, coefficient k * intervalMean 0 L (f k) := by
  simp only [intervalMean_zero_eq_fin_sum]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.mul_sum, mul_div_assoc]

/-- Paper, "Changes to local elimination for two readouts": the bounded ordinary `c`- and
`d`-tables are an exact average of unit tables; the retained tables are unchanged (adapted copy of
`Local.exists_original_cell_unit_mixture`). -/
theorem exists_two_unit_mixture {shape : LocalShape} {fixed : LocalFixed shape} {epsilon N : ℝ}
    (grid : LocalGrid fixed (epsilon) N)
    (hheight : ∀ a, grid.lowerHeight a ≤ localUpperHeight fixed (epsilon) N a)
    (c d : ℕ) (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ)
    (hbound : ∀ j ∈ originalFullWindows fixed (epsilon) N, ∀ v,
      v < localBaseRadix fixed (epsilon) N j.1.2.1 →
        ‖tableC j v‖ ≤ 1 ∧ ‖tableD j v‖ ≤ 1) :
    ∃ branchC branchD : TwoMixtureIndex grid → OriginalWindowIndex shape → ℕ → ℂ,
      (∀ choice j, j ∈ originalRetainedWindows grid →
        branchC choice j = tableC j ∧ branchD choice j = tableD j) ∧
      (∀ choice j, j ∈ twoOrdinaryWindows grid → ∀ v,
        ‖branchC choice j v‖ = 1 ∧ ‖branchD choice j v‖ = 1) ∧
      (∀ choice j, j ∈ originalFullWindows fixed (epsilon) N →
        ∀ v, v < localBaseRadix fixed (epsilon) N j.1.2.1 →
          ‖branchC choice j v‖ ≤ 1 ∧ ‖branchD choice j v‖ ≤ 1) ∧
      (∀ (datum : LocalDatum shape) (shiftC shiftD : LocalLabel shape → ℝ),
        dilTwoInnerMean fixed (epsilon) N c d tableC tableD datum shiftC shiftD =
          ∑ choice : TwoMixtureIndex grid, twoMixtureCoefficient grid *
            dilTwoInnerMean fixed (epsilon) N c d (branchC choice) (branchD choice)
              datum shiftC shiftD) := by
  let ordinary := twoOrdinaryWindows grid
  let ι := {j // j ∈ ordinary}
  have hretainedSub : originalRetainedWindows grid ⊆
      originalFullWindows fixed (epsilon) N := by
    intro j hj
    rw [original_windows_partition grid hheight]
    exact Finset.mem_union_left _ (Finset.mem_filter.mp hj).1
  obtain ⟨first, second, hfirst, hsecond, hmean⟩ :=
    Transfer.exists_unitModulus_actualCell_tables
      (fun i : ι × Fin 2 => localBaseRadix fixed (epsilon) N i.1.val.1.2.1)
      (fun i : ι × Fin 2 => twoReadoutTable tableC tableD (i.1.val, i.2))
      (fun i v hv => twoReadoutTable_bound
        (fun j : OriginalWindowIndex shape => localBaseRadix fixed (epsilon) N j.1.2.1)
        tableC tableD i.1.val (hbound i.1.val (Finset.mem_sdiff.mp i.1.property).1) i.2 v hv)
  let pick (choice : TwoMixtureIndex grid) (i : ι × Fin 2) (v : ℕ) : ℂ :=
    if choice i then first i v else second i v
  let branchC : TwoMixtureIndex grid → OriginalWindowIndex shape → ℕ → ℂ :=
    fun choice j v => if hj : j ∈ ordinary then pick choice (⟨j, hj⟩, 0) v else tableC j v
  let branchD : TwoMixtureIndex grid → OriginalWindowIndex shape → ℕ → ℂ :=
    fun choice j v => if hj : j ∈ ordinary then pick choice (⟨j, hj⟩, 1) v else tableD j v
  have hkeep (choice : TwoMixtureIndex grid) (j : OriginalWindowIndex shape)
      (hj : j ∈ originalRetainedWindows grid) :
      branchC choice j = tableC j ∧ branchD choice j = tableD j := by
    have hnot : j ∉ ordinary := fun h => (Finset.mem_sdiff.mp h).2 hj
    constructor <;> funext v <;> simp only [branchC, branchD, dite_eq_right hnot]
  have hpick (choice : TwoMixtureIndex grid) (i : ι × Fin 2) (v : ℕ) : ‖pick choice i v‖ = 1 := by
    dsimp only [pick]
    split_ifs
    · exact hfirst i v
    · exact hsecond i v
  have hunit (choice : TwoMixtureIndex grid) (j : OriginalWindowIndex shape)
      (hj : j ∈ ordinary) (v : ℕ) : ‖branchC choice j v‖ = 1 ∧ ‖branchD choice j v‖ = 1 := by
    constructor
    · simp only [branchC, dite_eq_left hj]
      exact hpick choice _ v
    · simp only [branchD, dite_eq_left hj]
      exact hpick choice _ v
  have hbranchBound (choice : TwoMixtureIndex grid)
      (j : OriginalWindowIndex shape)
      (hj : j ∈ originalFullWindows fixed (epsilon) N)
      (v : ℕ) (hv : v < localBaseRadix fixed (epsilon) N j.1.2.1) :
      ‖branchC choice j v‖ ≤ 1 ∧ ‖branchD choice j v‖ ≤ 1 := by
    by_cases ho : j ∈ ordinary
    · exact ⟨(hunit choice j ho v).1.le, (hunit choice j ho v).2.le⟩
    · constructor
      · simpa only [branchC, dite_eq_right ho] using (hbound j hj v hv).1
      · simpa only [branchD, dite_eq_right ho] using (hbound j hj v hv).2
  have hpoint (datum : LocalDatum shape) (shiftC shiftD : LocalLabel shape → ℝ) (z : ℤ) :
      originalTwoIntegerFunction fixed (epsilon) N c d tableC tableD datum
          shiftC shiftD z =
        ∑ choice : TwoMixtureIndex grid, twoMixtureCoefficient grid *
          originalTwoIntegerFunction fixed (epsilon) N c d (branchC choice)
            (branchD choice) datum shiftC shiftD z := by
    let readout (i : ι × Fin 2) : ℕ :=
      windowReadout (localBaseRadix fixed (epsilon) N i.1.val.1.2.1)
        ((twoReadoutMultiplier c d i.2 : ℝ) *
            ((datum.polynomial i.1.val.1).eval (z : ℝ) /
              (localBaseRadix fixed (epsilon) N i.1.val.1.2.1 : ℝ) ^ i.1.val.2) +
          twoReadoutShift (fun j : OriginalWindowIndex shape =>
              shiftC j.1 / (localBaseRadix fixed (epsilon) N j.1.2.1 : ℝ) ^ j.2)
            (fun j : OriginalWindowIndex shape =>
              shiftD j.1 / (localBaseRadix fixed (epsilon) N j.1.2.1 : ℝ) ^ j.2)
            (i.1.val, i.2))
    let retained (TC TD : OriginalWindowIndex shape → ℕ → ℂ) : ℂ :=
      ∏ j ∈ originalRetainedWindows grid,
        twoReadoutWindowFunction fixed (epsilon) N c d TC TD datum shiftC shiftD j z
    have hsplit (TC TD : OriginalWindowIndex shape → ℕ → ℂ) :
        originalTwoIntegerFunction fixed (epsilon) N c d TC TD datum shiftC shiftD z =
          e (datum.twist.eval (z : ℝ)) *
            ((∏ i : ι × Fin 2, twoReadoutTable TC TD (i.1.val, i.2) (readout i)) *
              retained TC TD) := by
      unfold originalTwoIntegerFunction
      rw [← Finset.prod_sdiff hretainedSub]
      congr 2
      rw [Fintype.prod_prod_type]
      change ∏ x ∈ twoOrdinaryWindows grid, _ = _
      rw [← Finset.prod_coe_sort (twoOrdinaryWindows grid)]
      apply Finset.prod_congr rfl
      intro i _
      rw [Fin.prod_univ_two]
      simp only [twoReadoutWindowFunction, twoReadoutWindow, readout, twoReadoutTable,
        twoReadoutMultiplier, twoReadoutShift]
      simp
    have hretainedEq (choice : TwoMixtureIndex grid) :
        retained (branchC choice) (branchD choice) = retained tableC tableD := by
      apply Finset.prod_congr rfl
      intro j hj
      simp only [twoReadoutWindowFunction, twoReadoutWindow, (hkeep choice j hj).1,
        (hkeep choice j hj).2]
    have hordinary : (∏ i : ι × Fin 2, twoReadoutTable tableC tableD (i.1.val, i.2) (readout i)) =
        twoMixtureCoefficient grid *
          ∑ choice : TwoMixtureIndex grid, ∏ i : ι × Fin 2, pick choice i (readout i) := by
      calc
        _ = ∏ i : ι × Fin 2, (first i (readout i) + second i (readout i)) / 2 := by
          apply Finset.prod_congr rfl
          intro i _
          exact hmean i (readout i)
            (windowReadout_lt
              (localBaseRadix_pos_for_cells fixed (epsilon) N i.1.val.1.2.1) _)
        _ = _ := Automata.prod_unitModulus_average _ _
    have hbranch (choice : TwoMixtureIndex grid) :
        (∏ i : ι × Fin 2, twoReadoutTable (branchC choice) (branchD choice) (i.1.val, i.2)
          (readout i)) = ∏ i : ι × Fin 2, pick choice i (readout i) := by
      apply Finset.prod_congr rfl
      intro i _
      rcases i with ⟨⟨j, hj⟩, e⟩
      fin_cases e
      · simp only [twoReadoutTable, branchC, dite_eq_left hj]
        rfl
      · simp only [twoReadoutTable, branchD, dite_eq_left hj]
        rfl
    rw [hsplit, hordinary]
    simp_rw [hsplit, hbranch, hretainedEq]
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro choice _
    ring
  refine ⟨branchC, branchD, hkeep, hunit, hbranchBound, ?_⟩
  intro datum shiftC shiftD
  have hinner (TC TD : OriginalWindowIndex shape → ℕ → ℂ) :
      originalTwoInnerAt fixed (epsilon) N c d TC TD datum shiftC shiftD =
        fun z : ℤ => intervalMean 0 (localInnerLength fixed (epsilon) N)
          (fun t => originalTwoIntegerFunction fixed (epsilon) N c d TC TD datum
            shiftC shiftD (z + (datum.step : ℤ) * t)) := rfl
  simp_rw [dilTwoInnerMean_eq_original, hinner, hpoint datum shiftC shiftD,
    twoIntervalMean_sum_mul]

/-- The quantity of a mixture is at most the mixture of the quantities (adapted copy of
`Local.originalCellContractionQuantity_le_mixture`). -/
theorem dilTwoContractionQuantity_le_mixture {κ : Type*} [Fintype κ]
    {shape : LocalShape} (fixed : LocalFixed shape) (epsilon N : ℝ) (c d : ℕ)
    (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ)
    (branchC branchD : κ → OriginalWindowIndex shape → ℕ → ℂ) (coefficient : κ → ℂ)
    {count : ℕ} (data : LocalData shape count) (shiftC shiftD : Fin count → LocalLabel shape → ℝ)
    (hmean : ∀ i : Fin count,
      dilTwoInnerMean fixed epsilon N c d tableC tableD (data.datum i) (shiftC i) (shiftD i) =
        ∑ k, coefficient k * dilTwoInnerMean fixed epsilon N c d (branchC k) (branchD k)
          (data.datum i) (shiftC i) (shiftD i))
    (amplitude : Fin count → ℂ) :
    dilTwoContractionQuantity fixed epsilon N c d tableC tableD data shiftC shiftD amplitude ≤
      ∑ k, ‖coefficient k‖ *
        dilTwoContractionQuantity fixed epsilon N c d (branchC k) (branchD k) data shiftC shiftD
          amplitude := by
  unfold dilTwoContractionQuantity
  calc
    _ ≤ ∑ i, ∑ k, ‖coefficient k‖ *
        (data.mass i * ‖amplitude i * dilTwoInnerMean fixed epsilon N c d (branchC k) (branchD k)
          (data.datum i) (shiftC i) (shiftD i)‖) := by
      apply Finset.sum_le_sum
      intro i _
      rw [hmean, Finset.mul_sum]
      calc
        _ ≤ data.mass i * ∑ k,
            ‖amplitude i * (coefficient k * dilTwoInnerMean fixed epsilon N c d (branchC k)
              (branchD k) (data.datum i) (shiftC i) (shiftD i))‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (data.mass_nonneg i)
        _ = _ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          rw [show amplitude i * (coefficient k * dilTwoInnerMean fixed epsilon N c d (branchC k)
              (branchD k) (data.datum i) (shiftC i) (shiftD i)) =
            coefficient k * (amplitude i * dilTwoInnerMean fixed epsilon N c d (branchC k)
              (branchD k) (data.datum i) (shiftC i) (shiftD i)) by ring, norm_mul]
          ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]

/-- Paper, "Changes to local elimination for two readouts": a bound for unit upper and
discarded tables with the given reference tables holds for arbitrary bounded tables (adapted copy
of the convexification step in `Local.exists_original_cell_contraction_bounded`). -/
theorem dilTwoContractionQuantity_le_of_unit {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    (hheight : ∀ a, grid.lowerHeight a ≤ localUpperHeight fixed epsilon N a)
    (c d : ℕ) (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ)
    (hbound : ∀ j ∈ originalFullWindows fixed epsilon N, ∀ v,
      v < localBaseRadix fixed epsilon N j.1.2.1 → ‖tableC j v‖ ≤ 1 ∧ ‖tableD j v‖ ≤ 1)
    {count : ℕ} (data : LocalData shape count)
    (shiftC shiftD : Fin count → LocalLabel shape → ℝ) (amplitude : Fin count → ℂ) (B : ℝ)
    (hunit : ∀ TC TD : OriginalWindowIndex shape → ℕ → ℂ,
      (∀ j ∈ originalFullWindows fixed epsilon N, ∀ v,
        v < localBaseRadix fixed epsilon N j.1.2.1 → ‖TC j v‖ ≤ 1 ∧ ‖TD j v‖ ≤ 1) →
      (∀ j ∈ originalUpperWindows grid, ∀ v,
        v < localBaseRadix fixed epsilon N j.1.2.1 → ‖TC j v‖ = 1 ∧ ‖TD j v‖ = 1) →
      (∀ j ∈ originalDiscardedWindows grid, ∀ v,
        v < localBaseRadix fixed epsilon N j.1.2.1 → ‖TC j v‖ = 1 ∧ ‖TD j v‖ = 1) →
      TC ⟨fixed.reference, grid.retainedHeight⟩ = tableC ⟨fixed.reference, grid.retainedHeight⟩ →
      TD ⟨fixed.reference, grid.retainedHeight⟩ = tableD ⟨fixed.reference, grid.retainedHeight⟩ →
      dilTwoContractionQuantity fixed epsilon N c d TC TD data shiftC shiftD amplitude ≤ B) :
    dilTwoContractionQuantity fixed epsilon N c d tableC tableD data shiftC shiftD amplitude ≤ B := by
  obtain ⟨branchC, branchD, hkeep, hunitB, hbranchBound, hmean⟩ :=
    exists_two_unit_mixture grid hheight c d tableC tableD hbound
  have href := original_reference_mem grid
  have hbranches (choice : TwoMixtureIndex grid) :
      dilTwoContractionQuantity fixed epsilon N c d (branchC choice) (branchD choice)
          data shiftC shiftD amplitude ≤ B := by
    apply hunit (branchC choice) (branchD choice) (hbranchBound choice)
    · intro j hj v _
      apply hunitB choice j _ v
      apply Finset.mem_sdiff.mpr
      constructor
      · rw [original_windows_partition grid hheight]
        exact Finset.mem_union_right _ hj
      · intro hr
        exact Finset.disjoint_left.mp (original_windows_disjoint grid)
          (Finset.mem_filter.mp hr).1 hj
    · intro j hj v _
      apply hunitB choice j _ v
      apply Finset.mem_sdiff.mpr
      constructor
      · rw [original_windows_partition grid hheight]
        exact Finset.mem_union_left _ (Finset.mem_filter.mp hj).1
      · intro hr
        exact Finset.disjoint_left.mp (original_lower_partition_disjoint grid) hr hj
    · exact (hkeep choice _ href).1
    · exact (hkeep choice _ href).2
  calc
    _ ≤ ∑ choice : TwoMixtureIndex grid,
        ‖twoMixtureCoefficient grid‖ *
          dilTwoContractionQuantity fixed epsilon N c d (branchC choice)
            (branchD choice) data shiftC shiftD amplitude :=
      dilTwoContractionQuantity_le_mixture fixed epsilon N c d tableC tableD branchC
        branchD (fun _ => twoMixtureCoefficient grid) data shiftC shiftD
        (fun i => hmean (data.datum i) (shiftC i) (shiftD i)) amplitude
    _ ≤ ∑ _choice : TwoMixtureIndex grid, ‖twoMixtureCoefficient grid‖ * B :=
      Finset.sum_le_sum (fun choice _ =>
        mul_le_mul_of_nonneg_left (hbranches choice) (norm_nonneg _))
    _ = _ := by rw [← Finset.sum_mul, twoMixture_mass, one_mul]

end GelfondSarnak.AutomaticOrbits
