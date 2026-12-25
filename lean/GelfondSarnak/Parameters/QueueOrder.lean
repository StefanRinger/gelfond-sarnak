module

public import GelfondSarnak.Parameters.TreeCoherence

@[expose] public section

/-! # The processed prefix and pending queue partition the exact creation order -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Parameters

open Classical Targets

/-- The already processed nodes followed by the pending queue are the full creation history. -/
def QueuePartition {shape : LocalShape} (state : TreeState shape) : Prop :=
  state.processed.map ProcessingRecord.node ++ state.pending = state.created

/-- Paper: `b:window-tree`, processing a queue preserves its exact prefix partition of the creation
history. -/
theorem processNodes_queue_partition {shape : LocalShape} (fixed : LocalFixed shape)
    (todo waiting : List (BandNode shape)) (state : TreeAccumulator shape)
    (htodo : ∀ u ∈ todo, state.lastGamma ≤ u.parentGamma)
    (hwaiting : ∀ u ∈ waiting, state.lastGamma ≤ u.parentGamma)
    (hpartition : state.processed.map ProcessingRecord.node ++ (todo ++ waiting) = state.created) :
    QueuePartition (processNodes fixed todo waiting state htodo hwaiting) := by
  induction todo generalizing waiting state with
  | nil => simpa only [QueuePartition, processNodes, List.nil_append] using hpartition
  | cons u rest ih =>
    simp only [processNodes]
    apply ih
    simp only [advanceAccumulator, List.map_append, List.map_cons, List.map_nil, currentRecord]
    rw [← hpartition]
    simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- Paper: `b:window-tree`, every generation and hence the whole finite tree obeys creation-order
processing. -/
theorem processGenerations_queue_partition {shape : LocalShape} (fixed : LocalFixed shape)
    (n : ℕ) (state : TreeState shape) (hpartition : QueuePartition state) :
    QueuePartition (processGenerations fixed n state) := by
  induction n generalizing state with
  | zero => exact hpartition
  | succ n ih =>
    apply ih
    apply processNodes_queue_partition
    simpa only [List.append_nil, QueuePartition] using hpartition

/-- Paper: `b:window-tree`, the terminal leaves follow all processed internal nodes in creation
order. -/
theorem parameterTree_queue_partition {shape : LocalShape} (fixed : LocalFixed shape) :
    QueuePartition (parameterTree fixed) := by
  apply processGenerations_queue_partition
  simp [QueuePartition, rootState]

/-- Paper: `b:window-tree`, processing records and leaves together have exactly the consecutive
creation indices. -/
theorem parameterTree_creation_partition {shape : LocalShape} (fixed : LocalFixed shape) :
    (parameterTree fixed).processed.map (fun r => r.node.creation) ++
      (parameterTree fixed).pending.map BandNode.creation =
        List.range' 1 ((parameterTree fixed).processed.length + (parameterTree fixed).pending.length) := by
  have hp := parameterTree_queue_partition fixed
  have hlen := congrArg List.length hp
  simp only [List.length_append, List.length_map] at hlen
  have hh := congrArg (List.map BandNode.creation) hp
  simp only [List.map_append, List.map_map, Function.comp_def] at hh
  rw [parameterTree_consecutive fixed] at hh
  rw [← hlen] at hh
  exact hh

/-- Paper: `b:window-tree`, internal records occupy exactly the creation prefix. -/
theorem parameterTree_processed_creation {shape : LocalShape} (fixed : LocalFixed shape) :
    (parameterTree fixed).processed.map (fun r => r.node.creation) =
      List.range' 1 (parameterTree fixed).processed.length := by
  have hh := congrArg (List.take (parameterTree fixed).processed.length) (parameterTree_creation_partition fixed)
  rw [List.take_left' (by simp)] at hh
  rw [← List.range'_append_1] at hh
  rw [List.take_left' (by simp)] at hh
  exact hh

/-- Paper: `b:window-tree`, numbering leaves in pending order is exactly numbering them in creation
order. -/
theorem parameterTree_leaf_creation {shape : LocalShape} (fixed : LocalFixed shape) :
    (parameterTree fixed).pending.map BandNode.creation =
      List.range' (1 + (parameterTree fixed).processed.length) (parameterTree fixed).pending.length := by
  have hh := congrArg (List.drop (parameterTree fixed).processed.length) (parameterTree_creation_partition fixed)
  rw [List.drop_left' (by simp)] at hh
  simpa only [List.drop_range', Nat.min_eq_left (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, Nat.mul_one] using hh

/-- Paper: `b:window-tree`, a zero-based leaf index gives its exact globally unique creation number.
-/
theorem parameterTree_leaf_creation_at {shape : LocalShape} (fixed : LocalFixed shape)
    (i : Fin (parameterTree fixed).pending.length) :
    ((parameterTree fixed).pending.get i).creation = 1 + (parameterTree fixed).processed.length + i.val := by
  have hh := congrArg (fun l : List ℕ => l[i.val]?) (parameterTree_leaf_creation fixed)
  simpa only [List.getElem?_map, List.getElem?_eq_getElem i.isLt, Option.map_some, List.get_eq_getElem,
    List.getElem?_range' i.isLt, Nat.one_mul, Option.some.injEq] using hh

end GelfondSarnak.Parameters
