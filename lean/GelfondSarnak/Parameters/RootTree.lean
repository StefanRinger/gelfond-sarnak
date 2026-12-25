module

public import GelfondSarnak.Parameters.TreeBuilder

@[expose] public section

/-! # The finite parameter tree selected from fixed local data alone -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Parameters

open Classical Targets

/-- Paper: `b:window-tree`, the root has scale exponent one and one formal coefficient. -/
def rootGamma {shape : LocalShape} (fixed : LocalFixed shape) : ℝ :=
  nodeGamma fixed.kappa 1 1 shape.degree

/-- Paper: `b:window-tree`, the root contraction exponent is positive. -/
theorem rootGamma_pos {shape : LocalShape} (fixed : LocalFixed shape) : 0 < rootGamma fixed :=
  nodeGamma_pos (kappa_pos fixed) (by norm_num) _ _

/-- Paper: `b:window-tree`, the root parameter fits every initial height band. -/
theorem rootGamma_le {shape : LocalShape} (fixed : LocalFixed shape) : rootGamma fixed ≤ 1 / 1000 :=
  nodeGamma_le (kappa_le_one fixed) (by norm_num) _ _

/-- The initial band for each base, before the root subdivides it. -/
def rootBand {shape : LocalShape} (fixed : LocalFixed shape) (base : Fin shape.baseCount) : HeightBand where
  lower := fixed.heightScale base
  upper := fixed.windowLength
  lower_lt_upper := by linarith [fixed.windowLength_large base]

/-- Paper: `b:window-tree`, each initial band has width greater than one. -/
theorem rootBand_width_gt_one {shape : LocalShape} (fixed : LocalFixed shape) (base : Fin shape.baseCount) :
    1 < (rootBand fixed base).width := by
  change 1 < fixed.windowLength - fixed.heightScale base
  linarith [fixed.windowLength_large base]

/-- Paper: `b:window-tree`, the lower bound on every root-child width is applicable. -/
theorem rootGamma_le_width {shape : LocalShape} (fixed : LocalFixed shape) (base : Fin shape.baseCount) :
    rootGamma fixed ≤ (rootBand fixed base).width := by
  linarith [rootGamma_le fixed, rootBand_width_gt_one fixed base]

/-- A root child before its final global creation index is assigned. -/
def rootChild {shape : LocalShape} (fixed : LocalFixed shape)
    (pair : Fin shape.groups × Fin shape.baseCount)
    (j : Fin (subdivisionCount (rootBand fixed pair.2).width (rootGamma fixed))) : BandNode shape where
  order := shape.degree - 1
  group := pair.1
  base := pair.2
  band := childBand (rootBand fixed pair.2) (rootGamma_pos fixed) j
  parent := 0
  creation := 0
  parentGamma := rootGamma fixed
  parentGamma_pos := rootGamma_pos fixed
  width_lower := (childBand_width_bounds (rootBand fixed pair.2) (rootGamma_pos fixed)
    (rootGamma_le_width fixed pair.2) j).1
  width_upper := (childBand_width_bounds (rootBand fixed pair.2) (rootGamma_pos fixed)
    (rootGamma_le_width fixed pair.2) j).2

/-- The root processes all group-base pairs in one fixed finite order. -/
def rootChildrenRaw {shape : LocalShape} (fixed : LocalFixed shape) : List (BandNode shape) :=
  (Finset.univ : Finset (Fin shape.groups × Fin shape.baseCount)).toList.flatMap
    (fun pair => List.ofFn (rootChild fixed pair))

/-- Global creation indices start at one after the root, whose index is zero. -/
def rootChildren {shape : LocalShape} (fixed : LocalFixed shape) : List (BandNode shape) :=
  List.ofFn (fun j : Fin (rootChildrenRaw fixed).length =>
    { (rootChildrenRaw fixed).get j with creation := j.val + 1 })

/-- Paper: `b:window-tree`, root children have the asserted order and root parent. -/
theorem rootChildrenRaw_fields {shape : LocalShape} (fixed : LocalFixed shape)
    {u : BandNode shape} (hu : u ∈ rootChildrenRaw fixed) :
    u.order = shape.degree - 1 ∧ u.parent = 0 ∧ u.parentGamma = rootGamma fixed := by
  obtain ⟨pair, _, hu⟩ := List.mem_flatMap.1 hu
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hu
  exact ⟨rfl, rfl, rfl⟩

/-- Paper: `b:window-tree`, numbering preserves all root-child parameters. -/
theorem rootChildren_fields {shape : LocalShape} (fixed : LocalFixed shape)
    {u : BandNode shape} (hu : u ∈ rootChildren fixed) :
    u.order = shape.degree - 1 ∧ u.parent = 0 ∧ u.parentGamma = rootGamma fixed := by
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hu
  exact rootChildrenRaw_fields fixed (u := (rootChildrenRaw fixed).get j) (List.get_mem _ _)

/-- Paper: `b:window-tree`, the initial queue has at least one node. -/
theorem rootChildren_length_pos {shape : LocalShape} (fixed : LocalFixed shape) :
    0 < (rootChildren fixed).length := by
  have hg : 0 < shape.groups := by rcases shape.groups_one_or_two with h | h <;> omega
  let pair : Fin shape.groups × Fin shape.baseCount :=
    (⟨0, hg⟩, ⟨0, shape.baseCount_pos⟩)
  have hn := subdivisionCount_pos (rootBand fixed pair.2).width_pos (rootGamma_pos fixed)
  let j : Fin (subdivisionCount (rootBand fixed pair.2).width (rootGamma fixed)) := ⟨0, hn⟩
  have hmem : rootChild fixed pair j ∈ rootChildrenRaw fixed := by
    apply List.mem_flatMap.2
    refine ⟨pair, ?_, ?_⟩
    · simp
    · exact List.mem_ofFn.2 ⟨j, rfl⟩
  have hraw : (rootChildrenRaw fixed).length ≠ 0 := by
    intro h
    have he := List.length_eq_zero_iff.1 h
    rw [he] at hmem
    exact List.not_mem_nil hmem
  simpa only [rootChildren, List.length_ofFn] using Nat.pos_of_ne_zero hraw

/-- The complete initial queue and immutable root scale. -/
def rootState {shape : LocalShape} (fixed : LocalFixed shape) : TreeState shape where
  created := rootChildren fixed
  processed := []
  lastGamma := rootGamma fixed
  lastGamma_pos := rootGamma_pos fixed
  processedParent := by simp
  pending := rootChildren fixed
  pendingGamma := by
    intro u hu
    exact le_of_eq (rootChildren_fields fixed hu).2.2.symm

/-- The exact bounded-depth construction. Its arguments contain neither a
scale `N`, a digit weight, nor sampled polynomial values. -/
def parameterTree {shape : LocalShape} (fixed : LocalFixed shape) : TreeState shape :=
  processGenerations fixed (shape.degree - 2) (rootState fixed)

/-- Paper: `b:window-tree`, after the prescribed finite number of descents all pending nodes are
leaves. -/
theorem parameterTree_leaf_order {shape : LocalShape} (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree) :
    ∀ u ∈ (parameterTree fixed).pending, u.order = 1 := by
  apply processGenerations_pending_order fixed (shape.degree - 2) 1 (rootState fixed)
  intro u hu
  have hh := (rootChildren_fields fixed hu).1
  omega

/-- Paper: `b:window-tree`, every recorded subdivision retains its proved parent-scale inequality.
-/
theorem parameterTree_processed_parent {shape : LocalShape} (fixed : LocalFixed shape)
    {r : ProcessingRecord shape} (hr : r ∈ (parameterTree fixed).processed) :
    r.previousGamma ≤ r.node.parentGamma :=
  (parameterTree fixed).processedParent r hr

end GelfondSarnak.Parameters
