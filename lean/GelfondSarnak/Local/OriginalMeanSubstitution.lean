module

public import GelfondSarnak.Local.OriginalWindowFactors
public import GelfondSarnak.Local.SubstitutionTheorem

@[expose] public section

/-! # The initial substitution for the exact target mean and amplitude -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets Filter

/-- The literal original twist and every original signed window at an integer point. -/
def originalIntegerFunction {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) (weights : LocalWeights shape) (datum : LocalDatum shape) (z : ℤ) : ℂ :=
  e (datum.twist.eval (z : ℝ)) *
    ∏ j ∈ originalFullWindows fixed epsilon N,
      originalWindowFunction fixed epsilon N weights datum j z

/-- The unchanged inner interval mean at any substituted integer origin. -/
def originalInnerAt {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) (weights : LocalWeights shape) (datum : LocalDatum shape) (z : ℤ) : ℂ :=
  intervalMean 0 (localInnerLength fixed epsilon N) (fun t =>
    originalIntegerFunction fixed epsilon N weights datum (z + (datum.step : ℤ) * t))

/-- Paper: b:sp-subs. The complete original integrand, including
the unchanged polynomial twist, has norm exactly one at every integer. -/
theorem norm_originalIntegerFunction {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) (weights : LocalWeights shape) (datum : LocalDatum shape) (z : ℤ) :
    ‖originalIntegerFunction fixed epsilon N weights datum z‖ = 1 := by
  simp [originalIntegerFunction, originalWindowFunction, norm_mul, norm_prod]

/-- Paper: b:sp-subs. The original inner interval mean is a
bounded test for the full substitution theorem, uniformly in all data. -/
theorem norm_originalInnerAt_le {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) (weights : LocalWeights shape) (datum : LocalDatum shape) (z : ℤ) :
    ‖originalInnerAt fixed epsilon N weights datum z‖ ≤ 1 :=
  norm_intervalMean_le _ _ _ (fun t => (norm_originalIntegerFunction fixed epsilon N weights datum _).le)

/-- Paper: b:sp-formal. Zero-based interval notation agrees with
the target's finite sums even when the interval is empty. -/
theorem intervalMean_zero_eq_fin_sum (L : ℕ) (f : ℤ → ℂ) :
    intervalMean 0 L f = (∑ x : Fin L, f (x.val : ℤ)) / L := by
  simp only [intervalMean, intervalSum, zero_add, Finset.sum_range, div_eq_mul_inv, mul_comm]

/-- Paper: b:sp-formal. The exact target double mean is the
outer interval average of the literal integer inner mean. -/
theorem localInnerMean_eq_original {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) (weights : LocalWeights shape) (datum : LocalDatum shape) :
    localInnerMean fixed epsilon N weights datum =
      intervalMean 0 (localOuterLength N) (originalInnerAt fixed epsilon N weights datum) := by
  unfold localInnerMean
  rw [intervalMean_zero_eq_fin_sum]
  simp_rw [originalInnerAt, intervalMean_zero_eq_fin_sum,
    originalIntegerFunction, localWindowProduct_eq_original]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
  rw [← Finset.sum_div, div_div]
  congr 1
  ring

/-- The complete original tree-substituted mean. All leaf and inner
averages remain inside the same complex modulus. -/
def originalSubstitutedMean {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (weights : LocalWeights shape) (datum : LocalDatum shape)
    (hpos : ∀ k, 0 < originalInputLength fixed N k) : ℂ :=
  (originalTreeLaw fixed N hpos).complex (fun v =>
    originalInnerAt fixed (localEpsilon fixed) N weights datum
      (actualTreeTranslation fixed hs grid datum (originalSampleInput fixed N v)))

/-- Paper: b:sp-subs. The original complex target mean changes
by at most `Q^-4` under the actual causally selected tree substitutions. -/
theorem eventually_localInnerMean_substitution {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (weights : LocalWeights shape) (datum : LocalDatum shape),
      LocalRootTests grid datum → (datum.returnModulus : ℝ) ≤ N ^ (19 / 25 : ℝ) →
      ∀ hpos : ∀ k, 0 < originalInputLength fixed N k,
        ‖originalSubstitutedMean fixed hs grid weights datum hpos -
          localInnerMean fixed (localEpsilon fixed) N weights datum‖ ≤
          ((localRadix fixed (localEpsilon fixed) N : ℝ) ^ 4)⁻¹ := by
  filter_upwards [eventually_original_tree_substitution fixed hs] with N hsubs
  intro grid weights datum hroot hR hpos
  rw [localInnerMean_eq_original]
  exact hsubs grid datum hroot hR hpos _ (norm_originalInnerAt_le fixed _ N weights datum)

/-- Paper: b:local-window, b:sp-subs. The actual data-weighted target,
including every allowed data-measurable unit amplitude, is bounded by the
original substituted complex means and the original total-mass error. -/
theorem eventually_localContractionQuantity_substitution {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (weights : LocalWeights shape) (count : ℕ) (data : LocalData shape count),
      LocalHypotheses grid data → ∀ (amplitude : Fin count → ℂ),
      (∀ i, ‖amplitude i‖ ≤ 1) → ∀ hpos : ∀ k, 0 < originalInputLength fixed N k,
      localContractionQuantity fixed (localEpsilon fixed) N weights data amplitude ≤
        (∑ i, data.mass i * ‖originalSubstitutedMean fixed hs grid weights (data.datum i) hpos‖) +
          fixed.massBound * ((localRadix fixed (localEpsilon fixed) N : ℝ) ^ 4)⁻¹ := by
  filter_upwards [eventually_localInnerMean_substitution fixed hs] with N hsubs
  intro grid weights count data hh amplitude hamp hpos
  have heach (i : Fin count) :
      data.mass i * ‖amplitude i * localInnerMean fixed (localEpsilon fixed) N weights (data.datum i)‖ ≤
        data.mass i * (‖originalSubstitutedMean fixed hs grid weights (data.datum i) hpos‖ +
          ((localRadix fixed (localEpsilon fixed) N : ℝ) ^ 4)⁻¹) := by
    by_cases hz : data.mass i = 0
    · simp [hz]
    have hp : 0 < data.mass i := lt_of_le_of_ne (data.mass_nonneg i) (Ne.symm hz)
    have h := hsubs grid weights (data.datum i) (hh.2.1 i hp).2 (hh.2.1 i hp).1 hpos
    apply mul_le_mul_of_nonneg_left _ (data.mass_nonneg i)
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_right (hamp i) (norm_nonneg _)).trans
    rw [one_mul]
    have ht := norm_le_norm_add_norm_sub
      (originalSubstitutedMean fixed hs grid weights (data.datum i) hpos)
      (localInnerMean fixed (localEpsilon fixed) N weights (data.datum i))
    exact ht.trans (add_le_add le_rfl h)
  unfold localContractionQuantity
  apply (Finset.sum_le_sum (fun i _ => heach i)).trans
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hh.1 (by positivity))

end GelfondSarnak.Local
