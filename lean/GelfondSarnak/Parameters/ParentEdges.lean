module

public import GelfondSarnak.Parameters.NodeOrders

@[expose] public section

/-! # Exact recorded parents and the strict creation-order property of every edge -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Parameters

open Classical Targets

/-- The node's parent identifier and gamma come from the same actual processing record. -/
def RecordedParent {shape : LocalShape} (fixed : LocalFixed shape)
    (state : TreeAccumulator shape) (u : BandNode shape) : Prop :=
  (u.parent = 0 ∧ u.parentGamma = rootGamma fixed) ∨
    ∃ r ∈ state.processed, u.parent = r.node.creation ∧ u.parentGamma = r.gamma fixed

/-- Paper: `b:window-tree`, advancing the history preserves every existing exact parent record. -/
theorem recordedParent_advance {shape : LocalShape} (fixed : LocalFixed shape)
    (state : TreeAccumulator shape) (r : ProcessingRecord shape) (hp : r.previousGamma ≤ r.node.parentGamma)
    {u : BandNode shape} (hu : RecordedParent fixed state u) :
    RecordedParent fixed (advanceAccumulator fixed state r hp) u := by
  rcases hu with hu | ⟨r', hr', hu⟩
  · exact Or.inl hu
  · exact Or.inr ⟨r', List.mem_append.2 (Or.inl hr'), hu⟩

/-- Paper: `b:window-tree`, every child stores its exact newly recorded parent, not only an equal
numerical gamma. -/
theorem advanceAccumulator_exact_parents {shape : LocalShape} (fixed : LocalFixed shape)
    (state : TreeAccumulator shape) (hstate : ∀ u ∈ state.created, RecordedParent fixed state u)
    (r : ProcessingRecord shape) (hp : r.previousGamma ≤ r.node.parentGamma) :
    ∀ u ∈ (advanceAccumulator fixed state r hp).created,
      RecordedParent fixed (advanceAccumulator fixed state r hp) u := by
  intro u hu
  rcases List.mem_append.1 hu with hu | hu
  · exact recordedParent_advance fixed state r hp (hstate u hu)
  · have hh := recordChildren_fields fixed r hp _ hu
    exact Or.inr ⟨r, List.mem_append.2 (Or.inr (by simp)), hh.2.2.2.1, hh.2.2.2.2⟩

/-- Paper: `b:window-tree`, generation processing preserves exact parent records for all created
nodes. -/
theorem processNodes_exact_parents {shape : LocalShape} (fixed : LocalFixed shape)
    (todo waiting : List (BandNode shape)) (state : TreeAccumulator shape)
    (htodo : ∀ u ∈ todo, state.lastGamma ≤ u.parentGamma)
    (hwaiting : ∀ u ∈ waiting, state.lastGamma ≤ u.parentGamma)
    (hstate : ∀ u ∈ state.created, RecordedParent fixed state u) :
    ∀ u ∈ (processNodes fixed todo waiting state htodo hwaiting).created,
      RecordedParent fixed (processNodes fixed todo waiting state htodo hwaiting).toTreeAccumulator u := by
  induction todo generalizing waiting state with
  | nil => exact hstate
  | cons u rest ih =>
    simp only [processNodes]
    apply ih
    exact advanceAccumulator_exact_parents fixed state hstate _ _

/-- Paper: `b:window-tree`, all bounded-depth iterations retain the same exact parent identities. -/
theorem processGenerations_exact_parents {shape : LocalShape} (fixed : LocalFixed shape)
    (n : ℕ) (state : TreeState shape)
    (hstate : ∀ u ∈ state.created, RecordedParent fixed state.toTreeAccumulator u) :
    ∀ u ∈ (processGenerations fixed n state).created,
      RecordedParent fixed (processGenerations fixed n state).toTreeAccumulator u := by
  induction n generalizing state with
  | zero => exact hstate
  | succ n ih =>
    apply ih
    exact processNodes_exact_parents fixed _ _ _ _ _ hstate

/-- Paper: `b:window-tree`, every actual parent is either the root or one of the recorded internal
nodes with its own gamma. -/
theorem parameterTree_exact_parents {shape : LocalShape} (fixed : LocalFixed shape) :
    ∀ u ∈ (parameterTree fixed).created, RecordedParent fixed (parameterTree fixed).toTreeAccumulator u := by
  apply processGenerations_exact_parents
  intro u hu
  have hh := rootChildren_fields fixed hu
  exact Or.inl hh.2

/-- Paper: `b:window-tree`, every creation number in a consecutive history is positive and bounded
by its length. -/
theorem consecutiveCreation_mem_bounds {shape : LocalShape} {nodes : List (BandNode shape)}
    (hnodes : ConsecutiveCreation nodes) {u : BandNode shape} (hu : u ∈ nodes) :
    1 ≤ u.creation ∧ u.creation ≤ nodes.length := by
  have hm : u.creation ∈ nodes.map BandNode.creation := List.mem_map.2 ⟨u, hu, rfl⟩
  rw [hnodes] at hm
  obtain ⟨i, hi, heq⟩ := List.mem_range'.1 hm
  omega

/-- Paper: `b:window-tree`, processing a node creates children strictly later than every existing
node, in particular their parent. -/
theorem processNodes_parent_precedes {shape : LocalShape} (fixed : LocalFixed shape)
    (todo waiting : List (BandNode shape)) (state : TreeAccumulator shape)
    (htodo : ∀ u ∈ todo, state.lastGamma ≤ u.parentGamma)
    (hwaiting : ∀ u ∈ waiting, state.lastGamma ≤ u.parentGamma)
    (hnumbered : ConsecutiveCreation state.created)
    (hpartition : state.processed.map ProcessingRecord.node ++ (todo ++ waiting) = state.created)
    (hstate : ∀ u ∈ state.created, u.parent < u.creation) :
    ∀ u ∈ (processNodes fixed todo waiting state htodo hwaiting).created, u.parent < u.creation := by
  induction todo generalizing waiting state with
  | nil => exact hstate
  | cons u rest ih =>
    have humem : u ∈ state.created := by
      rw [← hpartition]
      simp
    have hubound := (consecutiveCreation_mem_bounds hnumbered humem).2
    simp only [processNodes]
    apply ih
    · exact advanceAccumulator_consecutive fixed state hnumbered _ _
    · simp only [advanceAccumulator, List.map_append, List.map_cons, List.map_nil, currentRecord]
      rw [← hpartition]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    · intro v hv
      rcases List.mem_append.1 hv with hv | hv
      · exact hstate v hv
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hv
        change u.creation < state.created.length + 1 + j.val
        omega

/-- Paper: `b:window-tree`, bounded-depth iteration retains strict parent-before-child creation
order. -/
theorem processGenerations_parent_precedes {shape : LocalShape} (fixed : LocalFixed shape)
    (n : ℕ) (state : TreeState shape) (hnumbered : ConsecutiveCreation state.created)
    (hpartition : QueuePartition state) (hstate : ∀ u ∈ state.created, u.parent < u.creation) :
    ∀ u ∈ (processGenerations fixed n state).created, u.parent < u.creation := by
  induction n generalizing state with
  | zero => exact hstate
  | succ n ih =>
    apply ih
    · exact processNodes_consecutive fixed _ _ _ _ _ hnumbered
    · exact processNodes_queue_partition fixed _ _ _ _ _ (by simpa only [List.append_nil, QueuePartition] using hpartition)
    · exact processNodes_parent_precedes fixed _ _ _ _ _ hnumbered
        (by simpa only [List.append_nil, QueuePartition] using hpartition) hstate

/-- Paper: `b:window-tree`, the actual finite tree is causal: each parent was created strictly
before its child. -/
theorem parameterTree_parent_precedes {shape : LocalShape} (fixed : LocalFixed shape) :
    ∀ u ∈ (parameterTree fixed).created, u.parent < u.creation := by
  apply processGenerations_parent_precedes fixed _ (rootState fixed) (rootChildren_consecutive fixed)
  · simp [QueuePartition, rootState]
  · intro u hu
    have hh := (rootChildren_fields fixed hu).2.1
    rw [hh]
    exact (consecutiveCreation_mem_bounds (rootChildren_consecutive fixed) hu).1

end GelfondSarnak.Parameters
