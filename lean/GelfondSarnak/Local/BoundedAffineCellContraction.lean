import GelfondSarnak.Local.AffineCellContraction
import GelfondSarnak.Local.BoundedWindowCellContraction

/-! # Bounded original cell contraction in every positive local degree

The original affine and nonlinear branches share the same literal retained
function test. Only the degree case split is new; both branches retain the
original data, amplitudes, tables, grid and prescribed local epsilon.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets Filter

/-- Paper: b:thm-window-transfer.
All original cell tables may be bounded, including zeros. The retained
random-offset test is exactly the supplied test on the unchanged original
retained functions. The constants precede the scale, grids, tables, data,
and amplitudes, and are the same as in the unit-ordinary local theorem. -/
theorem exists_affine_cell_contraction_bounded {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : shape.degree = 1)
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
    exists_affine_cell_contraction_unit_ordinary fixed hs zeta retainedConstant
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

/-- Paper: b:thm-window-transfer and b:sp-aff. Every positive local degree has the same
bounded-table original local contraction from the exact retained Haar test. For degree at least two
this is the nonlinear theorem; degree one uses the actual original affine pair measure. No new local
or target estimate is assumed, and no retained function is altered in the convexification. -/
theorem exists_original_cell_contraction_bounded_all_degrees {shape : LocalShape}
    (fixed : LocalFixed shape)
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
  by_cases hs : shape.degree = 1
  · exact exists_affine_cell_contraction_bounded fixed hs zeta retainedConstant
      hzeta hretainedConstant
  · have hdegree : 2 ≤ shape.degree := by have := shape.degree_pos; omega
    exact exists_original_cell_contraction_bounded fixed hdegree zeta retainedConstant
      hzeta hretainedConstant

end GelfondSarnak.Local
