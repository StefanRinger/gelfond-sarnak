module

public import GelfondSarnak.Local.OriginalWindowOwners

@[expose] public section

/-! # A single original population retains all lower factors through upper elimination -/

set_option autoImplicit false
noncomputable section
open Classical

namespace GelfondSarnak.Local
open Parameters Targets

/-- Lower factors are assigned the terminal marker, while each upper factor keeps its actual
selected owner. -/
def originalScheduledOwner {shape : LocalShape} {fixed : LocalFixed shape} {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N) (j : OriginalWindowIndex shape) : ℕ :=
  if j ∈ originalLowerWindows grid then originalUpperStageCount fixed else originalWindowOwner grid j

/-- Paper: b:sp-iteration. At every genuine stage exactly the original assigned upper windows are
removed; all lower windows survive unchanged. -/
theorem originalScheduledOwner_assigned {shape : LocalShape} {fixed : LocalFixed shape} {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N)
    (hheight : ∀ a, grid.lowerHeight a ≤ localUpperHeight fixed (localEpsilon fixed) N a)
    (stage : ℕ) (hstage : stage < originalUpperStageCount fixed) :
    assignedUpperWindows (originalFullWindows fixed (localEpsilon fixed) N) (originalScheduledOwner grid) stage =
      assignedUpperWindows (originalUpperWindows grid) (originalWindowOwner grid) stage := by
  ext j
  simp only [assignedUpperWindows, Finset.mem_filter, original_windows_partition grid hheight,
    Finset.mem_union, originalScheduledOwner]
  by_cases hj : j ∈ originalLowerWindows grid
  · have hn : j ∉ originalUpperWindows grid := fun hk =>
      Finset.disjoint_left.1 (original_windows_disjoint grid) hj hk
    simp [hj, hn, Ne.symm (ne_of_lt hstage)]
  · simp [hj]

/-- Paper: b:sp-iteration. The final population consists of precisely all original lower windows,
with no omission and no additional factors. -/
theorem originalScheduledOwner_terminal {shape : LocalShape} {fixed : LocalFixed shape} {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N)
    (hheight : ∀ a, grid.lowerHeight a ≤ localUpperHeight fixed (localEpsilon fixed) N a) :
    remainingUpperWindows (originalFullWindows fixed (localEpsilon fixed) N) (originalScheduledOwner grid)
      (originalUpperStageCount fixed) = originalLowerWindows grid := by
  ext j
  simp only [remainingUpperWindows, Finset.mem_filter, original_windows_partition grid hheight,
    Finset.mem_union, originalScheduledOwner]
  by_cases hj : j ∈ originalLowerWindows grid
  · simp [hj]
  · by_cases hu : j ∈ originalUpperWindows grid
    · have hlt := originalWindowOwner_lt grid j hu
      simp [hj, hu, not_le.mpr hlt]
    · simp [hj,hu]

end GelfondSarnak.Local
