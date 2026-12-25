module

public import GelfondSarnak.Parameters.RootTree

@[expose] public section

/-! # Exact height coverage throughout the finite parameter construction -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Parameters

open Classical Targets

/-- A node covers a height only in its own group and base. -/
def NodeCovers {shape : LocalShape} (u : BandNode shape)
    (group : Fin shape.groups) (base : Fin shape.baseCount) (x : ℝ) : Prop :=
  u.group = group ∧ u.base = base ∧ x ∈ Set.Ioc u.band.lower u.band.upper

/-- Coverage by a finite queue of nodes. -/
def QueueCovers {shape : LocalShape} (nodes : List (BandNode shape))
    (group : Fin shape.groups) (base : Fin shape.baseCount) (x : ℝ) : Prop :=
  ∃ u ∈ nodes, NodeCovers u group base x

/-- Paper: `b:window-tree`, appending queues takes the union of their height bands. -/
theorem queueCovers_append {shape : LocalShape} (left right : List (BandNode shape))
    (group : Fin shape.groups) (base : Fin shape.baseCount) (x : ℝ) :
    QueueCovers (left ++ right) group base x ↔ QueueCovers left group base x ∨ QueueCovers right group base x := by
  simp only [QueueCovers, List.mem_append, or_and_right, exists_or]

/-- Paper: `b:window-tree`, the first node contributes exactly its own band. -/
theorem queueCovers_cons {shape : LocalShape} (u : BandNode shape) (rest : List (BandNode shape))
    (group : Fin shape.groups) (base : Fin shape.baseCount) (x : ℝ) :
    QueueCovers (u :: rest) group base x ↔ NodeCovers u group base x ∨ QueueCovers rest group base x := by
  simp only [QueueCovers, List.mem_cons, or_and_right, exists_or, exists_eq_left]

/-- Paper: `b:window-tree`, child creation preserves precisely the parent's height band. -/
theorem recordChildren_coverage {shape : LocalShape} (fixed : LocalFixed shape)
    (r : ProcessingRecord shape) (hp : r.previousGamma ≤ r.node.parentGamma) (first : ℕ)
    (group : Fin shape.groups) (base : Fin shape.baseCount) (x : ℝ) :
    QueueCovers (recordChildren fixed r hp first) group base x ↔ NodeCovers r.node group base x := by
  constructor
  · rintro ⟨u, hu, hg, hb, hx⟩
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hu
    exact ⟨hg, hb, childBand_subset r.node.band (r.gamma_pos fixed) j hx⟩
  · rintro ⟨hg, hb, hx⟩
    obtain ⟨j, hj⟩ := childBand_cover r.node.band (r.gamma_pos fixed) hx
    exact ⟨recordChild fixed r hp first j, List.mem_ofFn.2 ⟨j, rfl⟩, hg, hb, hj⟩

/-- Paper: `b:window-tree`, processing a queue never loses or adds a height. -/
theorem processNodes_coverage {shape : LocalShape} (fixed : LocalFixed shape)
    (todo waiting : List (BandNode shape)) (state : TreeAccumulator shape)
    (htodo : ∀ u ∈ todo, state.lastGamma ≤ u.parentGamma)
    (hwaiting : ∀ u ∈ waiting, state.lastGamma ≤ u.parentGamma)
    (group : Fin shape.groups) (base : Fin shape.baseCount) (x : ℝ) :
    QueueCovers (processNodes fixed todo waiting state htodo hwaiting).pending group base x ↔
      QueueCovers (todo ++ waiting) group base x := by
  induction todo generalizing waiting state with
  | nil => simp only [processNodes, List.nil_append]
  | cons u rest ih =>
    simp only [processNodes]
    erw [ih]
    simp only [queueCovers_append, recordChildren_coverage, List.cons_append, queueCovers_cons, currentRecord]
    tauto

/-- Paper: `b:window-tree`, one complete generation preserves height coverage. -/
theorem processGeneration_coverage {shape : LocalShape} (fixed : LocalFixed shape)
    (state : TreeState shape) (group : Fin shape.groups) (base : Fin shape.baseCount) (x : ℝ) :
    QueueCovers (processGeneration fixed state).pending group base x ↔
      QueueCovers state.pending group base x := by
  simpa only [processGeneration, List.append_nil] using
    processNodes_coverage fixed state.pending [] state.toTreeAccumulator state.pendingGamma
      (by simp) group base x

/-- Paper: `b:window-tree`, every finite number of descents preserves the initial coverage. -/
theorem processGenerations_coverage {shape : LocalShape} (fixed : LocalFixed shape)
    (n : ℕ) (state : TreeState shape) (group : Fin shape.groups) (base : Fin shape.baseCount) (x : ℝ) :
    QueueCovers (processGenerations fixed n state).pending group base x ↔
      QueueCovers state.pending group base x := by
  induction n generalizing state with
  | zero => rfl
  | succ n ih =>
    exact (ih (processGeneration fixed state)).trans (processGeneration_coverage fixed state group base x)

/-- Paper: `b:window-tree`, the root subdivisions cover exactly each original upper-height band. -/
theorem rootChildrenRaw_coverage {shape : LocalShape} (fixed : LocalFixed shape)
    (group : Fin shape.groups) (base : Fin shape.baseCount) (x : ℝ) :
    QueueCovers (rootChildrenRaw fixed) group base x ↔
      x ∈ Set.Ioc (fixed.heightScale base) fixed.windowLength := by
  constructor
  · rintro ⟨u, hu, hg, hb, hx⟩
    obtain ⟨pair, _, hu⟩ := List.mem_flatMap.1 hu
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hu
    change pair.1 = group at hg
    change pair.2 = base at hb
    have hh := childBand_subset (rootBand fixed pair.2) (rootGamma_pos fixed) j hx
    simpa only [rootBand, hb] using hh
  · intro hx
    obtain ⟨j, hj⟩ := childBand_cover (rootBand fixed base) (rootGamma_pos fixed) hx
    refine ⟨rootChild fixed (group, base) j, ?_, rfl, rfl, hj⟩
    exact List.mem_flatMap.2 ⟨(group, base), by simp, List.mem_ofFn.2 ⟨j, rfl⟩⟩

/-- Paper: `b:window-tree`, creation numbering does not change any root band. -/
theorem rootChildren_coverage {shape : LocalShape} (fixed : LocalFixed shape)
    (group : Fin shape.groups) (base : Fin shape.baseCount) (x : ℝ) :
    QueueCovers (rootChildren fixed) group base x ↔
      x ∈ Set.Ioc (fixed.heightScale base) fixed.windowLength := by
  rw [← rootChildrenRaw_coverage fixed group base x]
  constructor
  · rintro ⟨u, hu, hcov⟩
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hu
    exact ⟨(rootChildrenRaw fixed).get j, List.get_mem _ _, hcov⟩
  · rintro ⟨u, hu, hcov⟩
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hu
    exact ⟨_, List.mem_ofFn.2 ⟨j, rfl⟩, hcov⟩

/-- Paper: `b:window-tree`, the final leaves cover every upper height in every group and base. -/
theorem parameterTree_coverage {shape : LocalShape} (fixed : LocalFixed shape)
    (group : Fin shape.groups) (base : Fin shape.baseCount) (x : ℝ) :
    QueueCovers (parameterTree fixed).pending group base x ↔
      x ∈ Set.Ioc (fixed.heightScale base) fixed.windowLength :=
  (processGenerations_coverage fixed (shape.degree - 2) (rootState fixed) group base x).trans
    (rootChildren_coverage fixed group base x)

/-- Paper: `b:window-tree`, the number of final leaves is strictly positive. -/
theorem parameterTree_leaf_count_pos {shape : LocalShape} (fixed : LocalFixed shape) :
    0 < (parameterTree fixed).pending.length := by
  let group := fixed.reference.1
  let base := fixed.reference.2.1
  have hx : fixed.windowLength ∈ Set.Ioc (fixed.heightScale base) fixed.windowLength := by
    exact ⟨(rootBand fixed base).lower_lt_upper, le_rfl⟩
  obtain ⟨u, hu, _⟩ := (parameterTree_coverage fixed group base fixed.windowLength).2 hx
  apply Nat.pos_of_ne_zero
  intro h
  rw [List.length_eq_zero_iff.1 h] at hu
  exact List.not_mem_nil hu

end GelfondSarnak.Parameters
