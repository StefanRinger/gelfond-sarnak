module

public import GelfondSarnak.Local.OriginalWindowOwners

@[expose] public section

/-! # The original upper window population has a genuine fixed reference choice -/

set_option autoImplicit false
noncomputable section
open Classical

namespace GelfondSarnak.Local
open Parameters Targets Filter

/-- Paper: b:local-window. At one uniform threshold each original
base has at least one upper window beyond its allowed lower height. -/
theorem eventually_original_lower_lt_upper {shape : LocalShape} (fixed : LocalFixed shape) :
    ∀ᶠ N : ℝ in atTop, ∀ grid : LocalGrid fixed (localEpsilon fixed) N, ∀ a,
      grid.lowerHeight a < localUpperHeight fixed (localEpsilon fixed) N a := by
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
  exact_mod_cast (show (grid.lowerHeight a : ℝ) < localUpperHeight fixed (localEpsilon fixed) N a by nlinarith)

/-- The first original upper window in the retained reference base. -/
def originalUpperFallback {shape : LocalShape} {fixed : LocalFixed shape} {epsilon N : ℝ}
    (grid : LocalGrid fixed epsilon N) : OriginalWindowIndex shape :=
  ⟨fixed.reference, grid.lowerHeight fixed.reference.2.1 + 1⟩

/-- Paper: b:sp-iteration. The chosen fallback for extra twist
directions is an actual original upper window. -/
theorem originalUpperFallback_mem {shape : LocalShape} {fixed : LocalFixed shape} {epsilon N : ℝ}
    (grid : LocalGrid fixed epsilon N)
    (hheight : grid.lowerHeight fixed.reference.2.1 < localUpperHeight fixed epsilon N fixed.reference.2.1) :
    originalUpperFallback grid ∈ originalUpperWindows grid := by
  simp only [originalUpperFallback, originalUpperWindows, Finset.mem_sigma,
    Finset.mem_univ, true_and, Finset.mem_Ioc]
  omega

/-- Paper: b:window-tree. A nonempty original upper population forces
the actual original parameter tree to have a leaf. -/
theorem leafCount_pos_of_upper_window {shape : LocalShape} {fixed : LocalFixed shape} {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N)
    (j : OriginalWindowIndex shape) (hj : j ∈ originalUpperWindows grid) :
    0 < leafCount fixed := by
  obtain ⟨e, _⟩ := original_upper_leaf_exists grid j hj
  exact lt_of_le_of_lt (Nat.zero_le e.val) e.isLt

end GelfondSarnak.Local
