import GelfondSarnak.Automata.RetainedFamilyAssignment
import GelfondSarnak.Automata.ComparisonFamilyHistories

/-!
# The full finite family on the original local products

The actual natural-output expansion is inserted into the unchanged
local product. All tables keep the original label, natural height and
rounded radix. The retained estimate is proved for every actual finite
boundary term and is uniform before the local scale.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical Filter
open Targets Local Parameters
open scoped BigOperators

variable {q : ℕ} {Index : Type*} [Fintype Index]
  {S : Index → Type*} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
  {M : ∀ j, Automaton q (S j)} (frames : ∀ j, ResetFrame (M j))

/-- Paper: b:aut-comparison, window:substitution. The original
single-base preparation has one literal upper height on all labels. -/
theorem localUpperHeight_eq_reference {shape : LocalShape} (fixed : LocalFixed shape)
    (hq : 2 ≤ q) (hbase : ∀ a, shape.base a = q) (N : ℝ)
    (a : Fin shape.baseCount) :
    localUpperHeight fixed (localEpsilon fixed) N a =
      localUpperHeight fixed (localEpsilon fixed) N fixed.reference.2.1 := by
  simp only [localUpperHeight, localBaseRadix_eq_automatic_radix fixed hq hbase]

/-- Paper: b:aut-comparison, window:substitution. The finite
boundary product is precisely the original substituted local product,
at each actual local datum and each original inner sample. -/
theorem comparisonFamilyCellProduct_eq_originalProduct (hq : 2 ≤ q)
    {shape : LocalShape} (fixed : LocalFixed shape) (hbase : ∀ a, shape.base a = q)
    (N : ℝ) (machine : LocalLabel shape → Index) (lowerCount higherCount : ℕ)
    (hheight : ∀ a, localUpperHeight fixed (localEpsilon fixed) N a =
      lowerCount + (higherCount + 1))
    (term : ComparisonFamilyTerm (M := M) machine fixed.reference lowerCount higherCount)
    (datum : LocalDatum shape) (x t : ℕ) :
    comparisonFamilyCellProduct frames hq machine fixed.reference term
      (automaticWindowLength fixed q N)
      (fun label => (datum.polynomial label).eval ((x : ℝ) + (datum.step : ℝ) * (t : ℝ))) =
      windowSubstitutedProduct fixed (localEpsilon fixed) N
        (comparisonAssignedCells frames hq fixed N
          (comparisonFamilyAssignment machine fixed.reference term)) datum x t := by
  unfold comparisonFamilyCellProduct windowSubstitutedProduct comparisonAssignedCells
  simp only [hheight, localBaseRadix_eq_automatic_radix fixed hq hbase,
    localRadix_automaticWindowLength fixed hbase]

/-- Paper: b:aut-comparison, b:thm-window-transfer. Every actual
finite boundary term satisfies the original retained test. Incoming
image histories and centering are proved from its boundary indices. -/
theorem exists_eventual_comparisonFamily_retained_test
    (hq : 2 ≤ q) {shape : LocalShape} (fixed : LocalFixed shape)
    (hbase : ∀ a, shape.base a = q) :
    ∃ saving constant : ℝ, 0 < saving ∧ 0 < constant ∧
      ∀ᶠ N : ℝ in atTop, ∀ grid : LocalGrid fixed (localEpsilon fixed) N,
        ∀ (machine : LocalLabel shape → Index) (lowerCount higherCount : ℕ),
          lowerCount + 1 = grid.retainedHeight →
        ∀ term : ComparisonFamilyTerm (M := M) machine fixed.reference lowerCount higherCount,
          WindowRetainedTest grid
            (comparisonAssignedCells frames hq fixed N
              (comparisonFamilyAssignment machine fixed.reference term)) saving constant := by
  obtain ⟨saving, constant, hsaving, hconstant, huniform⟩ :=
    exists_eventual_retained_test_of_cell_assignment frames hq fixed hbase
  refine ⟨saving, constant, hsaving, hconstant, ?_⟩
  filter_upwards [huniform] with N hN
  intro grid machine lowerCount higherCount hheight term
  apply hN grid (comparisonFamilyAssignment machine fixed.reference term)
  intro label _
  obtain ⟨incoming, outgoing, centered, hh, hi, hc⟩ :=
    comparisonFamilyAssignment_retained_history machine fixed.reference term label
  exact ⟨machine label, incoming, outgoing, centered, hh, by simpa only [hheight] using hi, hc⟩

end
end GelfondSarnak.Automata
