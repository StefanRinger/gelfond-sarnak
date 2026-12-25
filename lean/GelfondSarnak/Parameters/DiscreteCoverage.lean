module

public import GelfondSarnak.Parameters.ActualGridBands

@[expose] public section

/-! # Exact discrete coverage after the paper's literal endpoint rounding -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Parameters

open Classical Targets

/-- Paper: `b:window-tree`, any finite endpoint sequence crosses each value between its first and
last entries. -/
theorem exists_adjacent_crossing (f : ℕ → ℕ) {n h : ℕ} (hfirst : f 0 < h) (hlast : h ≤ f n) :
    ∃ j : Fin n, f j.val < h ∧ h ≤ f (j.val + 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn : h ≤ f n
    · obtain ⟨j, hj⟩ := ih hn
      exact ⟨⟨j.val, by omega⟩, hj⟩
    · exact ⟨⟨n, by omega⟩, by change f n < h; omega, hlast⟩

/-- Paper: `b:window-tree`, literal endpoint rounding preserves coverage under every finite band
subdivision. -/
theorem childBand_mapped_cover (I : HeightBand) {gamma : ℝ} (hgamma : 0 < gamma)
    (f : ℝ → ℕ) {height : ℕ} (hh : f I.lower < height ∧ height ≤ f I.upper) :
    ∃ j : Fin (subdivisionCount I.width gamma),
      f (childBand I hgamma j).lower < height ∧ height ≤ f (childBand I hgamma j).upper := by
  apply exists_adjacent_crossing (fun j => f (subdivisionEndpoint I gamma j))
  · simpa only [subdivisionEndpoint_zero] using hh.1
  · simpa only [subdivisionEndpoint_last I hgamma] using hh.2

/-- Integer coverage obtained by applying one fixed endpoint map in each base. -/
def MappedNodeCovers {shape : LocalShape} (f : Fin shape.baseCount → ℝ → ℕ)
    (u : BandNode shape) (group : Fin shape.groups) (base : Fin shape.baseCount) (height : ℕ) : Prop :=
  u.group = group ∧ u.base = base ∧ f u.base u.band.lower < height ∧ height ≤ f u.base u.band.upper

/-- Integer coverage by a queue under those same endpoint maps. -/
def MappedQueueCovers {shape : LocalShape} (f : Fin shape.baseCount → ℝ → ℕ)
    (nodes : List (BandNode shape)) (group : Fin shape.groups) (base : Fin shape.baseCount) (height : ℕ) : Prop :=
  ∃ u ∈ nodes, MappedNodeCovers f u group base height

/-- Paper: `b:window-tree`, mapped queue coverage respects concatenation. -/
theorem mappedQueueCovers_append {shape : LocalShape} (f : Fin shape.baseCount → ℝ → ℕ)
    (left right : List (BandNode shape)) (group : Fin shape.groups) (base : Fin shape.baseCount) (height : ℕ) :
    MappedQueueCovers f (left ++ right) group base height ↔
      MappedQueueCovers f left group base height ∨ MappedQueueCovers f right group base height := by
  simp only [MappedQueueCovers, List.mem_append, or_and_right, exists_or]

/-- Paper: `b:window-tree`, mapped coverage of a queue separates its first node. -/
theorem mappedQueueCovers_cons {shape : LocalShape} (f : Fin shape.baseCount → ℝ → ℕ)
    (u : BandNode shape) (rest : List (BandNode shape))
    (group : Fin shape.groups) (base : Fin shape.baseCount) (height : ℕ) :
    MappedQueueCovers f (u :: rest) group base height ↔
      MappedNodeCovers f u group base height ∨ MappedQueueCovers f rest group base height := by
  simp only [MappedQueueCovers, List.mem_cons, or_and_right, exists_or, exists_eq_left]

/-- Paper: `b:window-tree`, every mapped parent height belongs to an actual child band. -/
theorem recordChildren_mapped_cover {shape : LocalShape} (fixed : LocalFixed shape)
    (f : Fin shape.baseCount → ℝ → ℕ) (r : ProcessingRecord shape)
    (hp : r.previousGamma ≤ r.node.parentGamma) (first : ℕ)
    {group : Fin shape.groups} {base : Fin shape.baseCount} {height : ℕ}
    (hh : MappedNodeCovers f r.node group base height) :
    MappedQueueCovers f (recordChildren fixed r hp first) group base height := by
  obtain ⟨j, hj⟩ := childBand_mapped_cover r.node.band (r.gamma_pos fixed) (f r.node.base) hh.2.2
  exact ⟨recordChild fixed r hp first j, List.mem_ofFn.2 ⟨j, rfl⟩, hh.1, hh.2.1, hj⟩

/-- Paper: `b:window-tree`, processing a complete queue preserves every mapped integer height. -/
theorem processNodes_mapped_cover {shape : LocalShape} (fixed : LocalFixed shape)
    (f : Fin shape.baseCount → ℝ → ℕ) (todo waiting : List (BandNode shape)) (state : TreeAccumulator shape)
    (htodo : ∀ u ∈ todo, state.lastGamma ≤ u.parentGamma)
    (hwaiting : ∀ u ∈ waiting, state.lastGamma ≤ u.parentGamma)
    {group : Fin shape.groups} {base : Fin shape.baseCount} {height : ℕ}
    (hh : MappedQueueCovers f (todo ++ waiting) group base height) :
    MappedQueueCovers f (processNodes fixed todo waiting state htodo hwaiting).pending group base height := by
  induction todo generalizing waiting state with
  | nil => simpa only [processNodes, List.nil_append] using hh
  | cons u rest ih =>
    simp only [processNodes]
    apply ih
    simp only [mappedQueueCovers_append]
    rcases (mappedQueueCovers_append f _ _ _ _ _).1 hh with htodo | hwait
    · rcases (mappedQueueCovers_cons f _ _ _ _ _).1 htodo with hu | hrest
      · exact Or.inr (Or.inr (recordChildren_mapped_cover fixed f _ _ _ hu))
      · exact Or.inl hrest
    · exact Or.inr (Or.inl hwait)

/-- Paper: `b:window-tree`, finite generation iteration preserves all mapped integer heights. -/
theorem processGenerations_mapped_cover {shape : LocalShape} (fixed : LocalFixed shape)
    (f : Fin shape.baseCount → ℝ → ℕ) (n : ℕ) (state : TreeState shape)
    {group : Fin shape.groups} {base : Fin shape.baseCount} {height : ℕ}
    (hh : MappedQueueCovers f state.pending group base height) :
    MappedQueueCovers f (processGenerations fixed n state).pending group base height := by
  induction n generalizing state with
  | zero => exact hh
  | succ n ih =>
    apply ih
    exact processNodes_mapped_cover fixed f _ _ _ _ _ (by simpa only [List.append_nil] using hh)

/-- Paper: `b:window-tree`, root subdivision covers all integer heights between the mapped original
endpoints. -/
theorem rootChildren_mapped_cover {shape : LocalShape} (fixed : LocalFixed shape)
    (f : Fin shape.baseCount → ℝ → ℕ) (group : Fin shape.groups) (base : Fin shape.baseCount)
    {height : ℕ} (hh : f base (fixed.heightScale base) < height ∧ height ≤ f base fixed.windowLength) :
    MappedQueueCovers f (rootChildren fixed) group base height := by
  obtain ⟨j, hj⟩ := childBand_mapped_cover (rootBand fixed base) (rootGamma_pos fixed) (f base) hh
  have hm : rootChild fixed (group, base) j ∈ rootChildrenRaw fixed :=
    List.mem_flatMap.2 ⟨(group, base), by simp, List.mem_ofFn.2 ⟨j, rfl⟩⟩
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 hm
  refine ⟨{ (rootChildrenRaw fixed).get i with creation := i.val + 1 }, List.mem_ofFn.2 ⟨i, rfl⟩, ?_⟩
  change MappedNodeCovers f ((rootChildrenRaw fixed).get i) group base height
  rw [hi]
  exact ⟨rfl, rfl, hj⟩

/-- The literal endpoint map changes only the original bottom, exactly as in the paper. -/
def roundedEndpoint {shape : LocalShape} {fixed : LocalFixed shape} {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N) (base : Fin shape.baseCount) (x : ℝ) : ℕ :=
  if x = fixed.heightScale base then grid.lowerHeight base
  else roundedHeight (localBaseRadix fixed (localEpsilon fixed) N base) N x

/-- Paper: `b:sp-width`, the mapped lower endpoint is literally the node's lower height. -/
theorem roundedEndpoint_node_lower {shape : LocalShape} {fixed : LocalFixed shape} {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N) (u : BandNode shape) :
    roundedEndpoint grid u.base u.band.lower = nodeLowerHeight grid u := rfl

/-- Paper: `b:sp-width`, every actual upper endpoint uses the ordinary ceiling. -/
theorem roundedEndpoint_node_upper {shape : LocalShape} {fixed : LocalFixed shape} {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N) {u : BandNode shape}
    (hu : u ∈ (parameterTree fixed).created) :
    roundedEndpoint grid u.base u.band.upper = nodeUpperHeight grid u := by
  have hlo := (parameterTree_in_root_band fixed u hu).1
  have hlt := u.band.lower_lt_upper
  simp only [roundedEndpoint, if_neg (by linarith : u.band.upper ≠ fixed.heightScale u.base), nodeUpperHeight]

/-- Paper: `b:window-tree`, `b:sp-width`, the literal rounded final leaves cover every original
upper height in every group and base. -/
theorem parameterTree_discrete_coverage {shape : LocalShape} (fixed : LocalFixed shape) {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N) (group : Fin shape.groups) (base : Fin shape.baseCount)
    {height : ℕ} (hlower : grid.lowerHeight base < height)
    (hupper : height ≤ localUpperHeight fixed (localEpsilon fixed) N base) :
    ∃ u ∈ (parameterTree fixed).pending, u.group = group ∧ u.base = base ∧ height ∈ nodeHeightRange grid u := by
  have hroot : MappedQueueCovers (roundedEndpoint grid) (rootChildren fixed) group base height := by
    apply rootChildren_mapped_cover fixed
    constructor
    · simpa only [roundedEndpoint, ite_true, eq_self] using hlower
    · have hneq : fixed.windowLength ≠ fixed.heightScale base := by have := fixed.windowLength_large base; linarith
      simpa only [roundedEndpoint, if_neg hneq, localUpperHeight_eq_rounded] using hupper
  obtain ⟨u, hu, hg, hb, hh⟩ := processGenerations_mapped_cover fixed (roundedEndpoint grid)
    (shape.degree - 2) (rootState fixed) hroot
  have hcreated := parameterTree_leaf_created fixed u hu
  refine ⟨u, hu, hg, hb, ?_⟩
  simpa only [nodeHeightRange, Finset.mem_Ioc, roundedEndpoint_node_lower,
    roundedEndpoint_node_upper grid hcreated] using hh

end GelfondSarnak.Parameters
