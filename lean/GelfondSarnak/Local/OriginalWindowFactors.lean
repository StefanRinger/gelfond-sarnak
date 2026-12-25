module

public import GelfondSarnak.Local.UpperPopulation
public import GelfondSarnak.Local.WindowCounts

@[expose] public section

/-! # Exact original lower and upper window populations -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets Filter

/-- An original position label and its positive window height. -/
abbrev OriginalWindowIndex (shape : LocalShape) := Σ _ : LocalLabel shape, ℕ

/-- Every original signed window occurring in the local window theorem. -/
def originalFullWindows {shape : LocalShape} (fixed : LocalFixed shape) (epsilon N : ℝ) :
    Finset (OriginalWindowIndex shape) :=
  Finset.univ.sigma (fun label => Finset.Icc 1 (localUpperHeight fixed epsilon N label.2.1))

/-- The unchanged original lower windows. -/
def originalLowerWindows {shape : LocalShape} {fixed : LocalFixed shape} {epsilon N : ℝ}
    (grid : LocalGrid fixed epsilon N) : Finset (OriginalWindowIndex shape) :=
  Finset.univ.sigma (fun label => Finset.Icc 1 (grid.lowerHeight label.2.1))

/-- The original upper windows that must be assigned to actual leaves. -/
def originalUpperWindows {shape : LocalShape} {fixed : LocalFixed shape} {epsilon N : ℝ}
    (grid : LocalGrid fixed epsilon N) : Finset (OriginalWindowIndex shape) :=
  Finset.univ.sigma (fun label => Finset.Ioc (grid.lowerHeight label.2.1)
    (localUpperHeight fixed epsilon N label.2.1))

/-- The literal original sign, digit weight and polynomial at one window. -/
def originalWindowFunction {shape : LocalShape} (fixed : LocalFixed shape) (epsilon N : ℝ)
    (weights : LocalWeights shape) (datum : LocalDatum shape)
    (j : OriginalWindowIndex shape) (z : ℤ) : ℂ :=
  digitWindow (shape.base j.1.2.1) (localBaseRadix fixed epsilon N j.1.2.1)
    (fun digit => (-1 : ℝ) ^ j.1.1.val * weights j.1.2.1 j.1.2.2 digit)
    ((datum.polynomial j.1).eval (z : ℝ) / (localBaseRadix fixed epsilon N j.1.2.1 : ℝ) ^ j.2)

/-- Paper: b:sp-iteration. Lower and upper original windows form
an exact finite partition, including the original lower endpoint. -/
theorem original_windows_partition {shape : LocalShape} {fixed : LocalFixed shape} {epsilon N : ℝ}
    (grid : LocalGrid fixed epsilon N)
    (hheight : ∀ a, grid.lowerHeight a ≤ localUpperHeight fixed epsilon N a) :
    originalFullWindows fixed epsilon N = originalLowerWindows grid ∪ originalUpperWindows grid := by
  ext j
  simp only [originalFullWindows, originalLowerWindows, originalUpperWindows,
    Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
  have hh := hheight j.1.2.1
  omega

/-- Paper: b:sp-iteration. No original window is counted on both sides of the partition. -/
theorem original_windows_disjoint {shape : LocalShape} {fixed : LocalFixed shape} {epsilon N : ℝ}
    (grid : LocalGrid fixed epsilon N) :
    Disjoint (originalLowerWindows grid) (originalUpperWindows grid) := by
  apply Finset.disjoint_left.2
  intro j hj hk
  simp only [originalLowerWindows, originalUpperWindows, Finset.mem_sigma,
    Finset.mem_univ, true_and, Finset.mem_Icc, Finset.mem_Ioc] at hj hk
  omega

/-- Paper: b:local-window. The original nested target product is
exactly the finite population of its signed original window functions. -/
theorem localWindowProduct_eq_original {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) (weights : LocalWeights shape) (datum : LocalDatum shape) (x t : ℕ) :
    localWindowProduct fixed epsilon N weights datum x t =
      ∏ j ∈ originalFullWindows fixed epsilon N,
        originalWindowFunction fixed epsilon N weights datum j ((x : ℤ) + (datum.step : ℤ) * (t : ℤ)) := by
  rw [originalFullWindows, Finset.prod_sigma]
  simp only [localWindowProduct, originalWindowFunction, Int.cast_add, Int.cast_mul, Int.cast_natCast]

/-- Paper: b:sp-iteration. The original target factors into its
unchanged lower product and precisely the upper population to eliminate. -/
theorem localWindowProduct_lower_upper {shape : LocalShape} {fixed : LocalFixed shape} {epsilon N : ℝ}
    (grid : LocalGrid fixed epsilon N)
    (hheight : ∀ a, grid.lowerHeight a ≤ localUpperHeight fixed epsilon N a)
    (weights : LocalWeights shape) (datum : LocalDatum shape) (x t : ℕ) :
    localWindowProduct fixed epsilon N weights datum x t =
      (∏ j ∈ originalLowerWindows grid,
        originalWindowFunction fixed epsilon N weights datum j ((x : ℤ) + (datum.step : ℤ) * (t : ℤ))) *
      (∏ j ∈ originalUpperWindows grid,
        originalWindowFunction fixed epsilon N weights datum j ((x : ℤ) + (datum.step : ℤ) * (t : ℤ))) := by
  rw [localWindowProduct_eq_original, original_windows_partition grid hheight,
    Finset.prod_union (original_windows_disjoint grid)]

/-- Paper: b:window-tree. The minimum used in epsilon is bounded by its explicit terminal cap. -/
theorem positiveMinimum_le_one (values : List ℝ) : positiveMinimum values ≤ 1 := by
  induction values with
  | nil => exact le_rfl
  | cons x xs ih => exact (min_le_right x (positiveMinimum xs)).trans ih

/-- Paper: b:local-window. The actual epsilon leaves more than enough
room for the original lower-height tolerance inside the upper range. -/
theorem localEpsilon_height_tolerance {shape : LocalShape} (fixed : LocalFixed shape) :
    (shape.degree : ℝ) + 5 < 1 / localEpsilon fixed := by
  have hmin : minimumHeight fixed ≤ 1 := positiveMinimum_le_one _
  have hsmall : localEpsilon fixed ≤ minimumHeight fixed / (100 * ((shape.degree : ℝ) + 10)) := by
    unfold localEpsilon
    split_ifs <;> exact min_le_right _ _
  have heps := localEpsilon_pos fixed
  have hs : (0 : ℝ) ≤ shape.degree := Nat.cast_nonneg _
  have hmult := (le_div_iff₀ (by positivity : 0 < 100 * ((shape.degree : ℝ) + 10))).1 hsmall
  apply (lt_div_iff₀ heps).2
  nlinarith

/-- Paper: b:local-window. At one uniform threshold every allowed
original lower height lies below its unchanged original upper height. -/
theorem eventually_original_lower_le_upper {shape : LocalShape} (fixed : LocalFixed shape) :
    ∀ᶠ N : ℝ in atTop, ∀ grid : LocalGrid fixed (localEpsilon fixed) N, ∀ a,
      grid.lowerHeight a ≤ localUpperHeight fixed (localEpsilon fixed) N a := by
  filter_upwards [eventual_local_radix_bounds fixed, eventually_gt_atTop (1 : ℝ)] with N hradix hN
  intro grid a
  have hQ : 2 ≤ localBaseRadix fixed (localEpsilon fixed) N a := by have := (hradix.2 a).2.2; omega
  have hlog := logb_lower_of_radix_upper hQ hN (localEpsilon_pos fixed) (hradix.2 a).2.1
  have hloglarge := (localEpsilon_height_tolerance fixed).trans_le hlog
  have hlogpos : 0 < Real.logb (localBaseRadix fixed (localEpsilon fixed) N a : ℝ) N := by
    have hs : (0 : ℝ) ≤ shape.degree := Nat.cast_nonneg _
    linarith
  have hwindow := mul_lt_mul_of_pos_right (fixed.windowLength_large a) hlogpos
  have hlower := (abs_le.1 (grid.lowerHeight_near a)).2
  change (grid.lowerHeight a : ℝ) - fixed.heightScale a * Real.logb (localBaseRadix fixed (localEpsilon fixed) N a : ℝ) N ≤ _ at hlower
  have hupper : fixed.windowLength * Real.logb (localBaseRadix fixed (localEpsilon fixed) N a : ℝ) N ≤
      (localUpperHeight fixed (localEpsilon fixed) N a : ℝ) := by
    rw [localUpperHeight_eq_rounded]
    exact Nat.le_ceil _
  exact_mod_cast (show (grid.lowerHeight a : ℝ) ≤ localUpperHeight fixed (localEpsilon fixed) N a by nlinarith)

/-- Paper: b:local-window. The entire original upper population fits the fixed window cap. -/
theorem originalUpperWindows_card_le {shape : LocalShape} {fixed : LocalFixed shape} {epsilon N : ℝ}
    (grid : LocalGrid fixed epsilon N)
    (hheight : ∀ a, localUpperHeight fixed epsilon N a ≤ localHeightCap fixed) :
    (originalUpperWindows grid).card ≤ localWindowCap fixed := by
  apply (Finset.card_le_card (s := originalUpperWindows grid) (t := originalFullWindows fixed epsilon N) ?_).trans
    (window_family_card_le fixed _ (fun label => hheight label.2.1))
  intro j hj
  simp only [originalUpperWindows, originalFullWindows, Finset.mem_sigma,
    Finset.mem_univ, true_and, Finset.mem_Ioc, Finset.mem_Icc] at *
  omega

end GelfondSarnak.Local
