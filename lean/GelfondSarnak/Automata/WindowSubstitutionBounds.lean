import GelfondSarnak.Automata.OriginalComparisonProducts
import GelfondSarnak.Local.OriginalWindowFactors

/-!
# Fixed finite budgets for the actual automatic substitutions

The original height bound fixes the number of boundary terms before
the growing local scale. The selected height determines the literal
lower and higher window counts, with no inserted or omitted height.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical Filter
open Targets Local Parameters
open scoped BigOperators

local instance boundaryLabelDecidableEq (shape : LocalShape) : DecidableEq (LocalLabel shape) :=
  Classical.typeDecidableEq _

variable {q : ℕ} {Index : Type*} [Fintype Index]
  {S : Index → Type*} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
  {M : ∀ j, Automaton q (S j)}

/-- A fixed integer boundary budget, chosen before all original scales. -/
def comparisonBoundaryTermCap {shape : LocalShape} (fixed : LocalFixed shape)
    (machine : LocalLabel shape → Index) : ℕ :=
  ∏ label : LocalLabel shape,
    (Fintype.card (Automaton.ImageState (S := S (machine label))) + 1) ^ localHeightCap fixed

/-- Paper: b:aut-comparison. The actual finite term cap is a
positive integer even if some original auxiliary index sets are empty. -/
theorem comparisonBoundaryTermCap_pos {shape : LocalShape} (fixed : LocalFixed shape)
    (machine : LocalLabel shape → Index) : 0 < comparisonBoundaryTermCap (S := S) fixed machine := by
  exact Finset.prod_pos fun _ _ => pow_pos (Nat.succ_pos _) _

/-- Paper: b:aut-comparison, window:substitution. The original
fixed height cap bounds the actual boundary expansion independently of
the local scale and of every original inner variable. -/
theorem card_comparisonFamilyTerm_le_fixed_cap {shape : LocalShape} (fixed : LocalFixed shape)
    (machine : LocalLabel shape → Index) (lowerCount higherCount : ℕ)
    (hheight : lowerCount + (higherCount + 1) ≤ localHeightCap fixed) :
    Fintype.card (ComparisonFamilyTerm (M := M) machine fixed.reference lowerCount higherCount) ≤
      comparisonBoundaryTermCap (S := S) fixed machine := by
  unfold comparisonBoundaryTermCap
  calc
    _ ≤ ∏ label : LocalLabel shape,
        Fintype.card (Automaton.ImageState (S := S (machine label))) ^
          (lowerCount + (higherCount + 1)) :=
      card_comparisonFamilyTerm_le (M := M) machine fixed.reference lowerCount higherCount
    _ ≤ _ := by
      apply Finset.prod_le_prod
      intro label _
      exact (pow_le_pow_left' (Nat.le_succ _) _).trans
        (pow_le_pow_right' (Nat.succ_le_succ (Nat.zero_le _)) hheight)

/-- The number of unchanged original windows below the selected one. -/
def comparisonLowerCount {shape : LocalShape} {fixed : LocalFixed shape} {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N) : ℕ := grid.retainedHeight - 1

/-- The number of unchanged original windows above the selected one. -/
def comparisonHigherCount {shape : LocalShape} {fixed : LocalFixed shape} {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N) : ℕ :=
  localUpperHeight fixed (localEpsilon fixed) N fixed.reference.2.1 - grid.retainedHeight

/-- Paper: b:aut-comparison. The selected original height is
exactly the next height after all original lower windows. -/
theorem comparisonLowerCount_succ {shape : LocalShape} {fixed : LocalFixed shape} {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N) :
    comparisonLowerCount grid + 1 = grid.retainedHeight := by
  have := grid.retainedHeight_pos
  unfold comparisonLowerCount
  omega

/-- Paper: b:aut-comparison. The actual lower, selected and
higher windows account for exactly the original upper height. -/
theorem comparison_window_counts {shape : LocalShape} {fixed : LocalFixed shape} {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N)
    (hupper : grid.lowerHeight fixed.reference.2.1 ≤
      localUpperHeight fixed (localEpsilon fixed) N fixed.reference.2.1) :
    comparisonLowerCount grid + (comparisonHigherCount grid + 1) =
      localUpperHeight fixed (localEpsilon fixed) N fixed.reference.2.1 := by
  have := grid.retainedHeight_pos
  have := grid.retainedHeight_le
  unfold comparisonLowerCount comparisonHigherCount
  omega

/-- Paper: b:aut-comparison, window:substitution. At one
original scale threshold, every actual grid has exactly the required
common height decomposition and the fixed finite boundary-term bound. -/
theorem eventually_comparison_window_counts (hq : 2 ≤ q) {shape : LocalShape}
    (fixed : LocalFixed shape) (hbase : ∀ a, shape.base a = q) :
    ∀ᶠ N : ℝ in atTop, ∀ grid : LocalGrid fixed (localEpsilon fixed) N,
      (∀ a, localUpperHeight fixed (localEpsilon fixed) N a =
        comparisonLowerCount grid + (comparisonHigherCount grid + 1)) ∧
      comparisonLowerCount grid + (comparisonHigherCount grid + 1) ≤ localHeightCap fixed := by
  filter_upwards [eventually_original_lower_le_upper fixed, eventually_local_height_cap fixed]
    with N hupper hcap
  intro grid
  have hcount := comparison_window_counts grid (hupper grid fixed.reference.2.1)
  constructor
  · intro a
    rw [localUpperHeight_eq_reference fixed hq hbase, hcount]
  · rw [hcount]
    exact (hcap grid fixed.reference.2.1).2

end
end GelfondSarnak.Automata
