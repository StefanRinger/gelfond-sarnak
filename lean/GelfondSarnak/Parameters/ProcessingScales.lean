module

public import GelfondSarnak.Parameters.RecordFrontier
public import GelfondSarnak.Parameters.TreeIndices

@[expose] public section

/-! # Exact monotonicity of the actual processing-scale history -/

set_option autoImplicit false
noncomputable section
open Classical

namespace GelfondSarnak.Parameters
open Targets

/-- Every later record sees a contraction no larger than every earlier
record's selected contraction; the current state retains the same bound. -/
def ProcessingScales {shape : LocalShape} (fixed : LocalFixed shape)
    (state : TreeAccumulator shape) : Prop :=
  (∀ r ∈ state.processed, state.lastGamma ≤ r.gamma fixed) ∧
  (∀ r ∈ state.processed, ∀ s ∈ state.processed,
    r.node.creation < s.node.creation → s.previousGamma ≤ r.gamma fixed)

/-- Paper: b:window-tree. Appending the actual next record preserves all
past-to-future scale inequalities, with no numerical choice omitted. -/
theorem processingScales_advance {shape : LocalShape} (fixed : LocalFixed shape)
    (state : TreeAccumulator shape) (hstate : ProcessingScales fixed state)
    (r : ProcessingRecord shape) (hp : r.previousGamma ≤ r.node.parentGamma)
    (hprevious : r.previousGamma = state.lastGamma)
    (horder : ∀ s ∈ state.processed, s.node.creation < r.node.creation) :
    ProcessingScales fixed (advanceAccumulator fixed state r hp) := by
  have hnew : r.gamma fixed ≤ state.lastGamma := by
    have h := r.gamma_le_previous fixed
    rw [hprevious] at h
    linarith [state.lastGamma_pos]
  constructor
  · intro s hs
    rcases List.mem_append.1 hs with hs | hs
    · exact hnew.trans (hstate.1 s hs)
    · have heq : s = r := List.mem_singleton.1 hs
      subst s
      exact le_rfl
  · intro s hs t ht hst
    rcases List.mem_append.1 hs with hs | hs <;> rcases List.mem_append.1 ht with ht | ht
    · exact hstate.2 s hs t ht hst
    · have heq : t = r := List.mem_singleton.1 ht
      subst t
      exact hprevious ▸ hstate.1 s hs
    · have heq : s = r := List.mem_singleton.1 hs
      subst s
      have h := horder t ht
      omega
    · have hs' : s = r := List.mem_singleton.1 hs
      have ht' : t = r := List.mem_singleton.1 ht
      subst s
      subst t
      omega

/-- Paper: b:window-tree. Actual queue processing preserves the exact
scale inequalities between every pair of recorded creation indices. -/
theorem processNodes_processing_scales {shape : LocalShape} (fixed : LocalFixed shape)
    (todo waiting : List (BandNode shape)) (state : TreeAccumulator shape)
    (htodo : ∀ u ∈ todo, state.lastGamma ≤ u.parentGamma)
    (hwaiting : ∀ u ∈ waiting, state.lastGamma ≤ u.parentGamma)
    (hn : ConsecutiveCreation state.created)
    (hq : state.processed.map ProcessingRecord.node ++ (todo ++ waiting) = state.created)
    (hstate : ProcessingScales fixed state) :
    ProcessingScales fixed (processNodes fixed todo waiting state htodo hwaiting).toTreeAccumulator := by
  induction todo generalizing waiting state with
  | nil => exact hstate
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
    · apply processingScales_advance fixed state hstate _ _ rfl
      intro s hs
      have hm : s.node.creation ∈ state.processed.map (fun v => v.node.creation) :=
        List.mem_map.2 ⟨s, hs, rfl⟩
      rw [hprocessed, List.mem_range'_1] at hm
      change s.node.creation < u.creation
      omega

/-- Paper: b:window-tree. Bounded-depth iteration preserves the entire
original scale history, including records from earlier generations. -/
theorem processGenerations_processing_scales {shape : LocalShape} (fixed : LocalFixed shape)
    (n : ℕ) (state : TreeState shape) (hn : ConsecutiveCreation state.created)
    (hq : QueuePartition state) (hstate : ProcessingScales fixed state.toTreeAccumulator) :
    ProcessingScales fixed (processGenerations fixed n state).toTreeAccumulator := by
  induction n generalizing state with
  | zero => exact hstate
  | succ n ih =>
    apply ih
    · exact processNodes_consecutive fixed _ _ _ _ _ hn
    · exact processNodes_queue_partition fixed _ _ _ _ _ (by simpa only [List.append_nil, QueuePartition] using hq)
    · exact processNodes_processing_scales fixed _ _ _ _ _ hn
        (by simpa only [List.append_nil, QueuePartition] using hq) hstate

/-- Paper: b:window-tree, b:sp-aff.
Every actually later internal node has a previous contraction at most
the current record's contraction. This controls the pending coordinates. -/
theorem parameterTree_later_previousGamma {shape : LocalShape} (fixed : LocalFixed shape)
    {r s : ProcessingRecord shape} (hr : r ∈ (parameterTree fixed).processed)
    (hs : s ∈ (parameterTree fixed).processed) (horder : r.node.creation < s.node.creation) :
    s.previousGamma ≤ r.gamma fixed := by
  have h := processGenerations_processing_scales fixed (shape.degree - 2) (rootState fixed)
    (rootChildren_consecutive fixed) (by simp [QueuePartition, rootState])
    (by simp [ProcessingScales, rootState])
  exact h.2 r hr s hs horder

/-- Paper: b:sp-aff. A later internal node has the exact pending
scale bound obtained from the original previous-gamma definition. -/
theorem parameterTree_later_scale {shape : LocalShape} (fixed : LocalFixed shape)
    {r s : ProcessingRecord shape} (hr : r ∈ (parameterTree fixed).processed)
    (hs : s ∈ (parameterTree fixed).processed) (horder : r.node.creation < s.node.creation) :
    s.nu ≤ r.gamma fixed / (1000 * (shape.degree : ℝ) ^ 2) := by
  exact div_le_div_of_nonneg_right (parameterTree_later_previousGamma fixed hr hs horder) (by positivity)

end GelfondSarnak.Parameters
