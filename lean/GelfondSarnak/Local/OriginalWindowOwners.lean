module

public import GelfondSarnak.Local.OriginalWindowFactors
public import GelfondSarnak.Parameters.DiscreteCoverage
public import GelfondSarnak.Parameters.FinalTreeValues

@[expose] public section

/-! # Every original upper window is assigned to an actual terminal leaf -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets

/-- The literal terminal leaf at its original processing-order index. -/
def originalLeaf {shape : LocalShape} (fixed : LocalFixed shape) (e : Fin (leafCount fixed)) : BandNode shape :=
  (parameterTree fixed).pending.get e

/-- A leaf covers exactly the original group, base and rounded height of a window. -/
def OriginalLeafCovers {shape : LocalShape} {fixed : LocalFixed shape} {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N) (e : Fin (leafCount fixed))
    (j : OriginalWindowIndex shape) : Prop :=
  (originalLeaf fixed e).group = j.1.1 ∧ (originalLeaf fixed e).base = j.1.2.1 ∧
    j.2 ∈ nodeHeightRange grid (originalLeaf fixed e)

/-- Paper: b:window-tree, b:sp-iteration. The proved literal discrete
coverage assigns every original upper factor to an actual terminal leaf. -/
theorem original_upper_leaf_exists {shape : LocalShape} {fixed : LocalFixed shape} {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N) (j : OriginalWindowIndex shape)
    (hj : j ∈ originalUpperWindows grid) : ∃ e : Fin (leafCount fixed), OriginalLeafCovers grid e j := by
  have hh := hj
  simp only [originalUpperWindows, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Ioc] at hh
  obtain ⟨u, hu, hg, hb, hheight⟩ := parameterTree_discrete_coverage fixed grid j.1.1 j.1.2.1 hh.1 hh.2
  obtain ⟨e, he⟩ := List.mem_iff_get.1 hu
  exact ⟨e, by simpa only [OriginalLeafCovers, originalLeaf, he] using ⟨hg, hb, hheight⟩⟩

/-- A selected leaf depends only on the original grid and window index. -/
def selectedOriginalLeaf {shape : LocalShape} {fixed : LocalFixed shape} {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N) (j : OriginalWindowIndex shape)
    (hj : j ∈ originalUpperWindows grid) : Fin (leafCount fixed) :=
  (original_upper_leaf_exists grid j hj).choose

/-- Paper: b:window-tree, b:sp-iteration. The selected owner retains the
exact original group, base and full half-open rounded band. -/
theorem selectedOriginalLeaf_covers {shape : LocalShape} {fixed : LocalFixed shape} {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N) (j : OriginalWindowIndex shape)
    (hj : j ∈ originalUpperWindows grid) : OriginalLeafCovers grid (selectedOriginalLeaf grid j hj) j :=
  (original_upper_leaf_exists grid j hj).choose_spec

/-- The affine case uses the paper's one shared leaf; otherwise all
actual terminal leaves are processed in their original order. -/
def originalUpperStageCount {shape : LocalShape} (fixed : LocalFixed shape) : ℕ :=
  if shape.degree = 1 then 1 else leafCount fixed

/-- The original assignment is fixed before data, digit weights and draws. -/
def originalWindowOwner {shape : LocalShape} {fixed : LocalFixed shape} {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N) (j : OriginalWindowIndex shape) : ℕ :=
  if shape.degree = 1 then 0 else
    if hj : j ∈ originalUpperWindows grid then (selectedOriginalLeaf grid j hj).val else 0

/-- Paper: b:sp-iteration. Every original factor is removed before
the literal terminal stage, including the separate shared affine leaf. -/
theorem originalWindowOwner_lt {shape : LocalShape} {fixed : LocalFixed shape} {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N) (j : OriginalWindowIndex shape)
    (hj : j ∈ originalUpperWindows grid) : originalWindowOwner grid j < originalUpperStageCount fixed := by
  unfold originalWindowOwner originalUpperStageCount
  split_ifs with hs
  · omega
  · exact (selectedOriginalLeaf grid j hj).isLt

/-- Paper: b:sp-iteration. A nonaffine assigned stage uses precisely
its actual leaf's group, base and rounded height range. -/
theorem originalWindowOwner_covers {shape : LocalShape} {fixed : LocalFixed shape} {N : ℝ}
    (hs : 2 ≤ shape.degree) (grid : LocalGrid fixed (localEpsilon fixed) N)
    (e : Fin (leafCount fixed)) (j : OriginalWindowIndex shape)
    (hj : j ∈ assignedUpperWindows (originalUpperWindows grid) (originalWindowOwner grid) e.val) :
    OriginalLeafCovers grid e j := by
  have hmem := (Finset.mem_filter.1 hj).1
  have howner := (Finset.mem_filter.1 hj).2
  simp only [originalWindowOwner, if_neg (by omega : shape.degree ≠ 1), dif_pos hmem] at howner
  have he : selectedOriginalLeaf grid j hmem = e := Fin.ext howner
  simpa only [he] using selectedOriginalLeaf_covers grid j hmem

/-- Paper: b:sp-iteration. The original upper population is empty
after the actual finite sequence of assigned stages. -/
theorem original_upper_population_terminal {shape : LocalShape} {fixed : LocalFixed shape} {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N) :
    remainingUpperWindows (originalUpperWindows grid) (originalWindowOwner grid)
      (originalUpperStageCount fixed) = ∅ :=
  remainingUpperWindows_terminal _ _ _ (originalWindowOwner_lt grid)

/-- The global creation index of an original terminal leaf. -/
def originalLeafNodeIndex {shape : LocalShape} (fixed : LocalFixed shape)
    (e : Fin (leafCount fixed)) : Fin (parameterTree fixed).created.length :=
  ⟨(parameterTree fixed).processed.length + e.val, by
    have hh := congrArg List.length (parameterTree_queue_partition fixed)
    simp only [List.length_append, List.length_map] at hh
    have he := e.isLt
    unfold leafCount at he
    omega⟩

/-- Paper: b:window-tree. Original leaf lookup equals the actual
global creation-order node, without any fresh tree construction. -/
theorem treeNode_originalLeafNodeIndex {shape : LocalShape} (fixed : LocalFixed shape)
    (e : Fin (leafCount fixed)) : treeNode fixed (originalLeafNodeIndex fixed e) = originalLeaf fixed e := by
  apply created_node_eq_of_creation_eq fixed (List.get_mem _ _)
    (parameterTree_leaf_created fixed _ (List.get_mem _ _))
  change (treeNode fixed (originalLeafNodeIndex fixed e)).creation = (originalLeaf fixed e).creation
  have hleaf : (originalLeaf fixed e).creation = 1 + (parameterTree fixed).processed.length + e.val :=
    parameterTree_leaf_creation_at fixed e
  rw [treeNode_creation, hleaf]
  dsimp [originalLeafNodeIndex]
  omega

/-- Paper: b:sp-aff. Every original nonaffine owner is a terminal
order-one node of the actual selected tree. -/
theorem originalLeaf_order {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) (e : Fin (leafCount fixed)) : (originalLeaf fixed e).order = 1 :=
  parameterTree_leaf_order fixed hs _ (List.get_mem _ _)

/-- Paper: b:sp-iteration. An assigned original factor fits the
fixed stage count used to choose all drawing lengths and cube directions. -/
theorem assigned_original_window_count_le {shape : LocalShape} {fixed : LocalFixed shape} {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N) (stage : ℕ)
    (hheight : ∀ a, localUpperHeight fixed (localEpsilon fixed) N a ≤ localHeightCap fixed) :
    (assignedUpperWindows (originalUpperWindows grid) (originalWindowOwner grid) stage).card ≤ localWindowCap fixed :=
  (Finset.card_filter_le _ _).trans (originalUpperWindows_card_le grid hheight)

end GelfondSarnak.Local
