import GelfondSarnak.Targets.WindowTransfer
import GelfondSarnak.Local.CellValueBounds
import GelfondSarnak.Local.OriginalMeanSubstitution

/-! # Substitution of the actual original finite cell means

The tables are indexed by the original label and height. Their
actual finite entries are bounded; no new window or inner amplitude is
introduced. The unchanged bounded-test substitution theorem is reused.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets Filter

/-- Paper: b:thm-window-transfer.
Each actual cell radix is positive at every scale, being a natural power
of an original base at least two. -/
theorem localBaseRadix_pos_for_cells {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) (a : Fin shape.baseCount) : 0 < localBaseRadix fixed epsilon N a := by
  unfold localBaseRadix
  exact pow_pos (by have := shape.base_ge_two a; omega) _

/-- The actual table value on the original polynomial phase and height. -/
def originalCellWindowFunction {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) (table : OriginalWindowIndex shape → ℕ → ℂ)
    (datum : LocalDatum shape) (j : OriginalWindowIndex shape) (z : ℤ) : ℂ :=
  table j (windowReadout (localBaseRadix fixed epsilon N j.1.2.1)
    ((datum.polynomial j.1).eval (z : ℝ) /
      (localBaseRadix fixed epsilon N j.1.2.1 : ℝ) ^ j.2))

/-- The unchanged twist times the complete actual original cell product. -/
def originalCellIntegerFunction {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) (table : OriginalWindowIndex shape → ℕ → ℂ)
    (datum : LocalDatum shape) (z : ℤ) : ℂ :=
  e (datum.twist.eval (z : ℝ)) *
    ∏ j ∈ originalFullWindows fixed epsilon N,
      originalCellWindowFunction fixed epsilon N table datum j z

/-- The original inner interval at an unchanged integer origin. -/
def originalCellInnerAt {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) (table : OriginalWindowIndex shape → ℕ → ℂ)
    (datum : LocalDatum shape) (z : ℤ) : ℂ :=
  intervalMean 0 (localInnerLength fixed epsilon N) (fun t =>
    originalCellIntegerFunction fixed epsilon N table datum (z + (datum.step : ℤ) * t))

/-- The exact window-transfer target mean, with the original labels and heights. -/
def originalCellInnerMean {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) (table : OriginalWindowIndex shape → ℕ → ℂ)
    (datum : LocalDatum shape) : ℂ :=
  windowSubstitutedInnerMean fixed epsilon N (fun label height => table ⟨label, height⟩) datum

/-- The original data integral of the cell means with a data-only amplitude. -/
def originalCellContractionQuantity {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) (table : OriginalWindowIndex shape → ℕ → ℂ) {count : ℕ}
    (data : LocalData shape count) (amplitude : Fin count → ℂ) : ℝ :=
  ∑ i, data.mass i *
    ‖amplitude i * originalCellInnerMean fixed epsilon N table (data.datum i)‖

/-- Paper: b:sp-formal and b:thm-window-transfer. The target product is exactly the original
window population, including every label and height once. -/
theorem windowSubstitutedProduct_eq_original_cells {shape : LocalShape}
    (fixed : LocalFixed shape) (epsilon N : ℝ)
    (table : OriginalWindowIndex shape → ℕ → ℂ) (datum : LocalDatum shape) (x t : ℕ) :
    windowSubstitutedProduct fixed epsilon N (fun label height => table ⟨label, height⟩)
        datum x t =
      ∏ j ∈ originalFullWindows fixed epsilon N,
        originalCellWindowFunction fixed epsilon N table datum j
          ((x : ℤ) + (datum.step : ℤ) * (t : ℤ)) := by
  rw [originalFullWindows, Finset.prod_sigma]
  simp only [windowSubstitutedProduct, windowCellValue, originalCellWindowFunction,
    Int.cast_add, Int.cast_mul, Int.cast_natCast]

/-- Paper: b:sp-subs and b:thm-window-transfer. Actual finite cell bounds control the full
original integer integrand, including a retained factor that may vanish. -/
theorem norm_originalCellIntegerFunction_le_one {shape : LocalShape}
    (fixed : LocalFixed shape) (epsilon N : ℝ)
    (table : OriginalWindowIndex shape → ℕ → ℂ)
    (hbound : ∀ j ∈ originalFullWindows fixed epsilon N,
      ∀ v, v < localBaseRadix fixed epsilon N j.1.2.1 → ‖table j v‖ ≤ 1)
    (datum : LocalDatum shape) (z : ℤ) :
    ‖originalCellIntegerFunction fixed epsilon N table datum z‖ ≤ 1 := by
  rw [originalCellIntegerFunction, norm_mul, norm_e, one_mul, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun j hj => norm_cellValue_le_one
      (localBaseRadix_pos_for_cells fixed epsilon N j.1.2.1) (table j) (hbound j hj) _)

/-- Paper: b:sp-subs and b:thm-window-transfer. The actual inner cell mean is a bounded
test for the original complete tree substitution. -/
theorem norm_originalCellInnerAt_le_one {shape : LocalShape}
    (fixed : LocalFixed shape) (epsilon N : ℝ)
    (table : OriginalWindowIndex shape → ℕ → ℂ)
    (hbound : ∀ j ∈ originalFullWindows fixed epsilon N,
      ∀ v, v < localBaseRadix fixed epsilon N j.1.2.1 → ‖table j v‖ ≤ 1)
    (datum : LocalDatum shape) (z : ℤ) :
    ‖originalCellInnerAt fixed epsilon N table datum z‖ ≤ 1 :=
  norm_intervalMean_le _ _ _
    (fun _ => norm_originalCellIntegerFunction_le_one fixed epsilon N table hbound datum _)

/-- Paper: b:sp-formal and b:thm-window-transfer. The literal target double mean is the
original outer average of the unchanged integer inner cell mean. -/
theorem originalCellInnerMean_eq_original {shape : LocalShape}
    (fixed : LocalFixed shape) (epsilon N : ℝ)
    (table : OriginalWindowIndex shape → ℕ → ℂ) (datum : LocalDatum shape) :
    originalCellInnerMean fixed epsilon N table datum =
      intervalMean 0 (localOuterLength N) (originalCellInnerAt fixed epsilon N table datum) := by
  unfold originalCellInnerMean windowSubstitutedInnerMean
  rw [intervalMean_zero_eq_fin_sum]
  simp_rw [originalCellInnerAt, intervalMean_zero_eq_fin_sum,
    originalCellIntegerFunction, windowSubstitutedProduct_eq_original_cells]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
  rw [← Finset.sum_div, div_div]
  congr 1
  ring

/-- The complete original tree-substituted cell mean, before any norm. -/
def originalCellSubstitutedMean {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (table : OriginalWindowIndex shape → ℕ → ℂ) (datum : LocalDatum shape)
    (hpos : ∀ k, 0 < originalInputLength fixed N k) : ℂ :=
  (originalTreeLaw fixed N hpos).complex (fun v =>
    originalCellInnerAt fixed (localEpsilon fixed) N table datum
      (actualTreeTranslation fixed hs grid datum (originalSampleInput fixed N v)))

/-- Paper: b:sp-subs and b:thm-window-transfer. Every bounded actual cell table obeys the
original tree substitution error, after the same uniform threshold. -/
theorem eventually_originalCellInnerMean_substitution {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (table : OriginalWindowIndex shape → ℕ → ℂ),
      (∀ j ∈ originalFullWindows fixed (localEpsilon fixed) N,
        ∀ v, v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 → ‖table j v‖ ≤ 1) →
      ∀ datum : LocalDatum shape, LocalRootTests grid datum →
      (datum.returnModulus : ℝ) ≤ N ^ (19 / 25 : ℝ) →
      ∀ hpos : ∀ k, 0 < originalInputLength fixed N k,
        ‖originalCellSubstitutedMean fixed hs grid table datum hpos -
          originalCellInnerMean fixed (localEpsilon fixed) N table datum‖ ≤
          ((localRadix fixed (localEpsilon fixed) N : ℝ) ^ 4)⁻¹ := by
  filter_upwards [eventually_original_tree_substitution fixed hs] with N hsubs
  intro grid table hbound datum hroot hR hpos
  rw [originalCellInnerMean_eq_original]
  exact hsubs grid datum hroot hR hpos _
    (norm_originalCellInnerAt_le_one fixed _ N table hbound datum)

/-- Paper: b:sp-subs and b:thm-window-transfer. The genuine data-weighted cell target with
an allowed data-only amplitude is bounded by the original substituted
means and the unchanged total-mass substitution error. -/
theorem eventually_originalCellContractionQuantity_substitution {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (table : OriginalWindowIndex shape → ℕ → ℂ),
      (∀ j ∈ originalFullWindows fixed (localEpsilon fixed) N,
        ∀ v, v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 → ‖table j v‖ ≤ 1) →
      ∀ (count : ℕ) (data : LocalData shape count), LocalHypotheses grid data →
      ∀ (amplitude : Fin count → ℂ), (∀ i, ‖amplitude i‖ ≤ 1) →
      ∀ hpos : ∀ k, 0 < originalInputLength fixed N k,
      originalCellContractionQuantity fixed (localEpsilon fixed) N table data amplitude ≤
        (∑ i, data.mass i * ‖originalCellSubstitutedMean fixed hs grid table (data.datum i) hpos‖) +
          fixed.massBound * ((localRadix fixed (localEpsilon fixed) N : ℝ) ^ 4)⁻¹ := by
  filter_upwards [eventually_originalCellInnerMean_substitution fixed hs] with N hsubs
  intro grid table hbound count data hh amplitude hamp hpos
  have heach (i : Fin count) :
      data.mass i * ‖amplitude i * originalCellInnerMean fixed (localEpsilon fixed) N table (data.datum i)‖ ≤
        data.mass i * (‖originalCellSubstitutedMean fixed hs grid table (data.datum i) hpos‖ +
          ((localRadix fixed (localEpsilon fixed) N : ℝ) ^ 4)⁻¹) := by
    by_cases hz : data.mass i = 0
    · simp [hz]
    have hp : 0 < data.mass i := lt_of_le_of_ne (data.mass_nonneg i) (Ne.symm hz)
    have h := hsubs grid table hbound (data.datum i) (hh.2.1 i hp).2 (hh.2.1 i hp).1 hpos
    apply mul_le_mul_of_nonneg_left _ (data.mass_nonneg i)
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_right (hamp i) (norm_nonneg _)).trans
    rw [one_mul]
    have ht := norm_le_norm_add_norm_sub
      (originalCellSubstitutedMean fixed hs grid table (data.datum i) hpos)
      (originalCellInnerMean fixed (localEpsilon fixed) N table (data.datum i))
    exact ht.trans (add_le_add le_rfl h)
  unfold originalCellContractionQuantity
  apply (Finset.sum_le_sum (fun i _ => heach i)).trans
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hh.1 (by positivity))

end GelfondSarnak.Local
