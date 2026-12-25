module

public import GelfondSarnak.Parameters.ActualTreeSteps

@[expose] public section

/-! # Every formal callback reads only steps created before its child -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Parameters

open Classical Targets

/-- A nonroot edge retains the parent's labels and only reads older step identifiers. -/
def RecordedCausalParent {shape : LocalShape} (state : TreeAccumulator shape) (u : BandNode shape) : Prop :=
  u.parent = 0 ∨ ∃ r ∈ state.processed,
    u.parent = r.node.creation ∧ u.group = r.node.group ∧ u.base = r.node.base ∧
      (∀ j ∈ r.earlier, j < u.creation) ∧ (∀ j ∈ r.pendingOther, j < u.creation)

/-- Paper: `b:window-tree`, extending the record list preserves every old causal parent witness. -/
theorem recordedCausalParent_advance {shape : LocalShape} (fixed : LocalFixed shape)
    (state : TreeAccumulator shape) (r : ProcessingRecord shape) (hp : r.previousGamma ≤ r.node.parentGamma)
    {u : BandNode shape} (hu : RecordedCausalParent state u) :
    RecordedCausalParent (advanceAccumulator fixed state r hp) u := by
  rcases hu with hu | ⟨r', hr', hu⟩
  · exact Or.inl hu
  · exact Or.inr ⟨r', List.mem_append.2 (Or.inl hr'), hu⟩

/-- Paper: `b:window-tree`, the pending queue used at a parent's turn consists entirely of earlier
creations. -/
theorem processNodes_causal_metadata {shape : LocalShape} (fixed : LocalFixed shape)
    (todo waiting : List (BandNode shape)) (state : TreeAccumulator shape)
    (htodo : ∀ u ∈ todo, state.lastGamma ≤ u.parentGamma)
    (hwaiting : ∀ u ∈ waiting, state.lastGamma ≤ u.parentGamma)
    (hnumbered : ConsecutiveCreation state.created)
    (hpartition : state.processed.map ProcessingRecord.node ++ (todo ++ waiting) = state.created)
    (hstate : ∀ u ∈ state.created, RecordedCausalParent state u) :
    ∀ u ∈ (processNodes fixed todo waiting state htodo hwaiting).created,
      RecordedCausalParent (processNodes fixed todo waiting state htodo hwaiting).toTreeAccumulator u := by
  induction todo generalizing waiting state with
  | nil => exact hstate
  | cons u rest ih =>
    have hprocessed (r : ProcessingRecord shape) (hr : r ∈ state.processed) : r.node ∈ state.created := by
      rw [← hpartition]
      exact List.mem_append.2 (Or.inl (List.mem_map.2 ⟨r, hr, rfl⟩))
    have hpending (v : BandNode shape) (hv : v ∈ rest ++ waiting) : v ∈ state.created := by
      rw [← hpartition]
      exact List.mem_append.2 (Or.inr (by simpa only [List.cons_append, List.mem_cons] using Or.inr hv))
    simp only [processNodes]
    apply ih
    · exact advanceAccumulator_consecutive fixed state hnumbered _ _
    · simp only [advanceAccumulator, List.map_append, List.map_cons, List.map_nil, currentRecord]
      rw [← hpartition]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    · intro v hv
      rcases List.mem_append.1 hv with hv | hv
      · exact recordedCausalParent_advance fixed state _ _ (hstate v hv)
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hv
        refine Or.inr ⟨currentRecord state u (rest ++ waiting), List.mem_append.2 (Or.inr (by simp)),
          rfl, rfl, rfl, ?_, ?_⟩
        · intro z hz
          rcases List.mem_cons.1 hz with hz | hz
          · subst z
            change 0 < state.created.length + 1 + j.val
            omega
          · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hz
            have hh := (consecutiveCreation_mem_bounds hnumbered (hprocessed r hr)).2
            change r.node.creation < state.created.length + 1 + j.val
            omega
        · intro z hz
          obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hz
          have hh := (consecutiveCreation_mem_bounds hnumbered (hpending v hv)).2
          change v.creation < state.created.length + 1 + j.val
          omega

/-- Paper: `b:window-tree`, every generation retains the original causal record information. -/
theorem processGenerations_causal_metadata {shape : LocalShape} (fixed : LocalFixed shape)
    (n : ℕ) (state : TreeState shape) (hnumbered : ConsecutiveCreation state.created)
    (hpartition : QueuePartition state)
    (hstate : ∀ u ∈ state.created, RecordedCausalParent state.toTreeAccumulator u) :
    ∀ u ∈ (processGenerations fixed n state).created,
      RecordedCausalParent (processGenerations fixed n state).toTreeAccumulator u := by
  induction n generalizing state with
  | zero => exact hstate
  | succ n ih =>
    apply ih
    · exact processNodes_consecutive fixed _ _ _ _ _ hnumbered
    · exact processNodes_queue_partition fixed _ _ _ _ _ (by simpa only [List.append_nil, QueuePartition] using hpartition)
    · exact processNodes_causal_metadata fixed _ _ _ _ _ hnumbered
        (by simpa only [List.append_nil, QueuePartition] using hpartition) hstate

/-- Paper: `b:window-tree`, every actual formal callback has only earlier-created step inputs. -/
theorem parameterTree_causal_metadata {shape : LocalShape} (fixed : LocalFixed shape) :
    ∀ u ∈ (parameterTree fixed).created, RecordedCausalParent (parameterTree fixed).toTreeAccumulator u := by
  apply processGenerations_causal_metadata fixed _ (rootState fixed) (rootChildren_consecutive fixed)
  · simp [QueuePartition, rootState]
  · intro u hu
    exact Or.inl (rootChildren_fields fixed hu).2.1

/-- Paper: `b:sp-formal`, the literal parent lookup preserves the group and base and reads only
entries before the child. -/
theorem parentRecord_causal_fields {shape : LocalShape} (fixed : LocalFixed shape)
    {u : BandNode shape} (hu : u ∈ (parameterTree fixed).created) (hp : u.parent ≠ 0) :
    let r := parentRecord fixed u hu hp
    u.group = r.node.group ∧ u.base = r.node.base ∧
      (∀ j ∈ r.earlier, j < u.creation) ∧ (∀ j ∈ r.pendingOther, j < u.creation) := by
  rcases parameterTree_causal_metadata fixed u hu with hzero | ⟨r, hr, hparent, hrest⟩
  · exact (hp hzero).elim
  · have hs := parentRecord_spec fixed u hu hp
    have heq : r = parentRecord fixed u hu hp :=
      processed_record_eq_of_creation_eq fixed hr hs.1 (hparent.symm.trans hs.2.1)
    simpa only [heq] using hrest

end GelfondSarnak.Parameters
