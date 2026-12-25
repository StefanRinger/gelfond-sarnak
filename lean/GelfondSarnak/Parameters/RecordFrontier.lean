module

public import GelfondSarnak.Parameters.ParentEdges

@[expose] public section

/-! # The exact creation-time frontier retained by every processing record -/

set_option autoImplicit false
noncomputable section
open Classical

namespace GelfondSarnak.Parameters
open Targets

/-- The record stores the whole processed prefix and the exact consecutive
pending interval. The parent cutoff identifies precisely which nodes had
already been created when this record was made. -/
def RecordFrontier {shape : LocalShape} (state : TreeAccumulator shape)
    (r : ProcessingRecord shape) : Prop :=
  r.earlier = List.range r.node.creation ∧
  r.pendingOther = List.range' (r.node.creation + 1) r.pendingOther.length ∧
  r.node.creation + r.pendingOther.length ≤ state.created.length ∧
  (∀ u ∈ state.created, u.parent < r.node.creation ↔
    u.creation ≤ r.node.creation + r.pendingOther.length)

/-- Paper: b:window-tree. A consecutive queue has a consecutive processed
prefix and its next node has the next creation identifier. -/
theorem queue_numbering {shape : LocalShape} (state : TreeAccumulator shape)
    (u : BandNode shape) (rest : List (BandNode shape))
    (hn : ConsecutiveCreation state.created)
    (hp : state.processed.map ProcessingRecord.node ++ u :: rest = state.created) :
    state.processed.map (fun r => r.node.creation) = List.range' 1 state.processed.length ∧
    u.creation = state.processed.length + 1 ∧
    rest.map BandNode.creation = List.range' (u.creation + 1) rest.length := by
  have hl := congrArg List.length hp
  simp only [List.length_append, List.length_map, List.length_cons] at hl
  have hm := congrArg (List.map BandNode.creation) hp
  simp only [List.map_append, List.map_map, Function.comp_def, List.map_cons] at hm
  rw [hn] at hm
  have hfirst := congrArg (List.take state.processed.length) hm
  rw [List.take_left' (by simp)] at hfirst
  rw [← hl, ← List.range'_append_1, List.take_left' (by simp)] at hfirst
  have hrest := congrArg (List.drop state.processed.length) hm
  rw [List.drop_left' (by simp)] at hrest
  simp only [← hl, List.drop_range', Nat.min_eq_left (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, Nat.mul_one] at hrest
  rw [List.range'_succ] at hrest
  obtain ⟨hu, hr⟩ := List.cons.inj hrest
  refine ⟨hfirst, ?_, ?_⟩
  · omega
  · simpa only [hu] using hr

/-- Paper: b:window-tree. At its creation, the record contains exactly
the actual processed translations and all other pending nodes. -/
theorem currentRecord_frontier {shape : LocalShape} (state : TreeAccumulator shape)
    (u : BandNode shape) (rest : List (BandNode shape))
    (hn : ConsecutiveCreation state.created)
    (hp : state.processed.map ProcessingRecord.node ++ u :: rest = state.created)
    (hparents : ∀ v ∈ state.created, v.parent ≤ state.processed.length) :
    RecordFrontier state (currentRecord state u rest) := by
  obtain ⟨hprocessed, hu, hrest⟩ := queue_numbering state u rest hn hp
  have hl := congrArg List.length hp
  simp only [List.length_append, List.length_map, List.length_cons] at hl
  have hcut : u.creation + rest.length = state.created.length := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · change 0 :: state.processed.map (fun r => r.node.creation) = List.range u.creation
    rw [hprocessed, hu, List.range_eq_range', List.range'_succ]
  · change rest.map BandNode.creation = List.range' (u.creation + 1) (rest.map BandNode.creation).length
    simpa only [List.length_map] using hrest
  · simpa only [currentRecord, List.length_map, hcut] using (le_refl state.created.length)
  · intro v hv
    change v.parent < u.creation ↔ v.creation ≤ u.creation + (rest.map BandNode.creation).length
    simp only [List.length_map, hcut]
    exact iff_of_true (by have := hparents v hv; omega)
      (consecutiveCreation_mem_bounds hn hv).2

/-- Paper: b:window-tree. A later processing step preserves an earlier
record's exact frontier; its newly created children lie strictly later. -/
theorem recordFrontier_advance {shape : LocalShape} (fixed : LocalFixed shape)
    (state : TreeAccumulator shape) (r : ProcessingRecord shape)
    (hp : r.previousGamma ≤ r.node.parentGamma) (old : ProcessingRecord shape)
    (hold : RecordFrontier state old) (horder : old.node.creation ≤ r.node.creation) :
    RecordFrontier (advanceAccumulator fixed state r hp) old := by
  refine ⟨hold.1, hold.2.1, ?_, ?_⟩
  · exact hold.2.2.1.trans (by simp only [advanceAccumulator, List.length_append]; omega)
  · intro u hu
    rcases List.mem_append.1 hu with hu | hu
    · exact hold.2.2.2 u hu
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hu
      change r.node.creation < old.node.creation ↔
        state.created.length + 1 + j.val ≤ old.node.creation + old.pendingOther.length
      have hb := hold.2.2.1
      omega

/-- Paper: b:window-tree. Recording the current node leaves its stored
frontier unchanged while its own newly created children lie beyond it. -/
theorem currentRecord_frontier_advance {shape : LocalShape} (fixed : LocalFixed shape)
    (state : TreeAccumulator shape) (u : BandNode shape) (rest : List (BandNode shape))
    (hn : ConsecutiveCreation state.created)
    (hq : state.processed.map ProcessingRecord.node ++ u :: rest = state.created)
    (hparents : ∀ v ∈ state.created, v.parent ≤ state.processed.length)
    (hp : (currentRecord state u rest).previousGamma ≤ (currentRecord state u rest).node.parentGamma) :
    RecordFrontier (advanceAccumulator fixed state (currentRecord state u rest) hp)
      (currentRecord state u rest) :=
  recordFrontier_advance fixed state _ hp _ (currentRecord_frontier state u rest hn hq hparents) le_rfl

/-- Paper: b:window-tree. The exact record frontiers and the numerical
parent cutoff are preserved through an entire creation-order queue. -/
theorem processNodes_record_frontiers {shape : LocalShape} (fixed : LocalFixed shape)
    (todo waiting : List (BandNode shape)) (state : TreeAccumulator shape)
    (htodo : ∀ u ∈ todo, state.lastGamma ≤ u.parentGamma)
    (hwaiting : ∀ u ∈ waiting, state.lastGamma ≤ u.parentGamma)
    (hn : ConsecutiveCreation state.created)
    (hq : state.processed.map ProcessingRecord.node ++ (todo ++ waiting) = state.created)
    (hparents : ∀ u ∈ state.created, u.parent ≤ state.processed.length)
    (hrecords : ∀ r ∈ state.processed, RecordFrontier state r) :
    (∀ u ∈ (processNodes fixed todo waiting state htodo hwaiting).created,
      u.parent ≤ (processNodes fixed todo waiting state htodo hwaiting).processed.length) ∧
    (∀ r ∈ (processNodes fixed todo waiting state htodo hwaiting).processed,
      RecordFrontier (processNodes fixed todo waiting state htodo hwaiting).toTreeAccumulator r) := by
  induction todo generalizing waiting state with
  | nil => exact ⟨hparents, hrecords⟩
  | cons u rest ih =>
    have hq' : state.processed.map ProcessingRecord.node ++ u :: (rest ++ waiting) = state.created :=
      by simpa only [List.cons_append] using hq
    obtain ⟨hprocessed, hu, _⟩ := queue_numbering state u (rest ++ waiting) hn hq'
    simp only [processNodes]
    apply ih
    · exact advanceAccumulator_consecutive fixed state hn _ _
    · simp only [advanceAccumulator, List.map_append, List.map_cons, List.map_nil, currentRecord]
      rw [← hq]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    · intro v hv
      rcases List.mem_append.1 hv with hv | hv
      · have hb := hparents v hv
        simpa only [advanceAccumulator, List.length_append, List.length_singleton] using Nat.le_succ_of_le hb
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hv
        simpa only [advanceAccumulator, recordChild, currentRecord, List.length_append, List.length_singleton, hu]
          using (le_refl (state.processed.length + 1))
    · intro r hr
      rcases List.mem_append.1 hr with hr | hr
      · apply recordFrontier_advance fixed state _ _ r (hrecords r hr)
        have hm : r.node.creation ∈ state.processed.map (fun v => v.node.creation) :=
          List.mem_map.2 ⟨r, hr, rfl⟩
        rw [hprocessed] at hm
        have hb := List.mem_range'.1 hm
        change r.node.creation ≤ u.creation
        rw [hu]
        omega
      · have heq : r = currentRecord state u (rest ++ waiting) := List.mem_singleton.1 hr
        subst r
        exact currentRecord_frontier_advance fixed state u (rest ++ waiting) hn hq' hparents _

/-- Paper: b:window-tree. Every generation preserves the original exact
creation-time frontier stored in every earlier record. -/
theorem processGenerations_record_frontiers {shape : LocalShape} (fixed : LocalFixed shape)
    (n : ℕ) (state : TreeState shape) (hn : ConsecutiveCreation state.created)
    (hq : QueuePartition state)
    (hparents : ∀ u ∈ state.created, u.parent ≤ state.processed.length)
    (hrecords : ∀ r ∈ state.processed, RecordFrontier state.toTreeAccumulator r) :
    (∀ u ∈ (processGenerations fixed n state).created,
      u.parent ≤ (processGenerations fixed n state).processed.length) ∧
    (∀ r ∈ (processGenerations fixed n state).processed,
      RecordFrontier (processGenerations fixed n state).toTreeAccumulator r) := by
  induction n generalizing state with
  | zero => exact ⟨hparents, hrecords⟩
  | succ n ih =>
    have hh := processNodes_record_frontiers fixed state.pending [] state.toTreeAccumulator
      state.pendingGamma (by simp) hn (by simpa only [List.append_nil, QueuePartition] using hq) hparents hrecords
    exact ih (processGeneration fixed state) (processNodes_consecutive fixed _ _ _ _ _ hn)
      (processNodes_queue_partition fixed _ _ _ _ _ (by simpa only [List.append_nil, QueuePartition] using hq)) hh.1 hh.2

/-- Paper: b:sp-formal, b:sp-aff.
Every actual processing record stores exactly its original creation-time
frontier, even when interpreted in the final completed tree. -/
theorem parameterTree_record_frontier {shape : LocalShape} (fixed : LocalFixed shape)
    {r : ProcessingRecord shape} (hr : r ∈ (parameterTree fixed).processed) :
    RecordFrontier (parameterTree fixed).toTreeAccumulator r := by
  have hh := processGenerations_record_frontiers fixed (shape.degree - 2) (rootState fixed)
    (rootChildren_consecutive fixed) (by simp [QueuePartition, rootState])
    (fun u hu => by change u.parent ≤ 0; exact (rootChildren_fields fixed hu).2.1.le)
    (by simp [rootState])
  exact hh.2 r hr

/-- Paper: b:window-tree. Every nonroot parent belongs to the processed
prefix; in particular a final leaf cannot have any child. -/
theorem parameterTree_parent_processed_bound {shape : LocalShape} (fixed : LocalFixed shape)
    {u : BandNode shape} (hu : u ∈ (parameterTree fixed).created) :
    u.parent ≤ (parameterTree fixed).processed.length := by
  have hh := processGenerations_record_frontiers fixed (shape.degree - 2) (rootState fixed)
    (rootChildren_consecutive fixed) (by simp [QueuePartition, rootState])
    (fun u hu => by change u.parent ≤ 0; exact (rootChildren_fields fixed hu).2.1.le)
    (by simp [rootState])
  exact hh.1 u hu

end GelfondSarnak.Parameters
