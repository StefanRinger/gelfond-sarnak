module

public import GelfondSarnak.Parameters.TreeState

@[expose] public section

/-!
# A bounded-depth breadth-first parameter construction

A generation processes the queue that existed at its start, in creation
order. Its newly created children are appended to a separate queue. The
recursive call therefore depends only on the already pending nodes and
terminates structurally even though the branching numbers vary.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Parameters

open Targets

/-- Process one complete generation, keeping freshly created children out of
its recursion argument. The exact pending count includes these children
when a later node of the current generation is processed. -/
def processNodes {shape : LocalShape} (fixed : LocalFixed shape)
    (todo waiting : List (BandNode shape)) (state : TreeAccumulator shape)
    (htodo : ∀ u ∈ todo, state.lastGamma ≤ u.parentGamma)
    (hwaiting : ∀ u ∈ waiting, state.lastGamma ≤ u.parentGamma) : TreeState shape :=
  match todo with
  | [] => { toTreeAccumulator := state, pending := waiting, pendingGamma := hwaiting }
  | u :: rest =>
    let r := currentRecord state u (rest ++ waiting)
    have hp : r.previousGamma ≤ r.node.parentGamma := htodo u (by simp)
    let children := recordChildren fixed r hp (state.created.length + 1)
    let next := advanceAccumulator fixed state r hp
    have hle : r.gamma fixed ≤ state.lastGamma := by
      have hh := r.gamma_le_previous fixed
      change r.gamma fixed ≤ state.lastGamma
      change r.gamma fixed ≤ state.lastGamma / 1000000 at hh
      linarith [state.lastGamma_pos]
    have hrest : ∀ v ∈ rest, next.lastGamma ≤ v.parentGamma := by
      intro v hv
      exact hle.trans (htodo v (by simp only [List.mem_cons]; exact Or.inr hv))
    have hnext : ∀ v ∈ waiting ++ children, next.lastGamma ≤ v.parentGamma := by
      intro v hv
      rcases List.mem_append.1 hv with hv | hv
      · exact hle.trans (hwaiting v hv)
      · exact le_of_eq (recordChildren_fields fixed r hp _ hv).2.2.2.2.symm
    processNodes fixed rest (waiting ++ children) next hrest hnext

/-- Paper: `b:window-tree`, a whole generation is a finite structurally recursive operation. -/
def processGeneration {shape : LocalShape} (fixed : LocalFixed shape) (state : TreeState shape) : TreeState shape :=
  processNodes fixed state.pending [] state.toTreeAccumulator state.pendingGamma (by simp)

/-- The finite number of descents, with no bound on the branching numbers required. -/
def processGenerations {shape : LocalShape} (fixed : LocalFixed shape) : ℕ → TreeState shape → TreeState shape
  | 0, state => state
  | n + 1, state => processGenerations fixed n (processGeneration fixed state)

/-- Paper: `b:window-tree`, processing a generation lowers its common order by exactly one. -/
theorem processNodes_pending_order {shape : LocalShape} (fixed : LocalFixed shape)
    (todo waiting : List (BandNode shape)) (state : TreeAccumulator shape)
    (htodo : ∀ u ∈ todo, state.lastGamma ≤ u.parentGamma)
    (hwaiting : ∀ u ∈ waiting, state.lastGamma ≤ u.parentGamma)
    (k : ℕ) (horder : ∀ u ∈ todo, u.order = k + 1) (hwaitOrder : ∀ u ∈ waiting, u.order = k) :
    ∀ u ∈ (processNodes fixed todo waiting state htodo hwaiting).pending, u.order = k := by
  induction todo generalizing waiting state with
  | nil => exact hwaitOrder
  | cons u rest ih =>
    simp only [processNodes]
    apply ih
    · intro v hv
      exact horder v (by simp only [List.mem_cons]; exact Or.inr hv)
    · intro v hv
      rcases List.mem_append.1 hv with hv | hv
      · exact hwaitOrder v hv
      · have hh := recordChildren_fields fixed (currentRecord state u (rest ++ waiting))
          (htodo u (by simp)) (state.created.length + 1) hv
        have hu := horder u (by simp)
        simpa only [currentRecord, hu, Nat.add_sub_cancel] using hh.1

/-- Paper: `b:window-tree`, the pending queue after one generation has the child order. -/
theorem processGeneration_pending_order {shape : LocalShape} (fixed : LocalFixed shape)
    (state : TreeState shape) (k : ℕ) (horder : ∀ u ∈ state.pending, u.order = k + 1) :
    ∀ u ∈ (processGeneration fixed state).pending, u.order = k :=
  processNodes_pending_order fixed state.pending [] state.toTreeAccumulator state.pendingGamma
    (by simp) k horder (by simp)

/-- Paper: `b:window-tree`, bounded depth leaves only nodes of the prescribed final order. -/
theorem processGenerations_pending_order {shape : LocalShape} (fixed : LocalFixed shape)
    (n k : ℕ) (state : TreeState shape) (horder : ∀ u ∈ state.pending, u.order = k + n) :
    ∀ u ∈ (processGenerations fixed n state).pending, u.order = k := by
  induction n generalizing state with
  | zero => simpa only [Nat.add_zero, processGenerations] using horder
  | succ n ih =>
    apply ih (processGeneration fixed state)
    apply processGeneration_pending_order fixed state (k + n)
    simpa only [Nat.add_assoc] using horder

/-- Paper: `b:window-tree`, each queued node is processed exactly once in its generation. -/
theorem processNodes_processed_length {shape : LocalShape} (fixed : LocalFixed shape)
    (todo waiting : List (BandNode shape)) (state : TreeAccumulator shape)
    (htodo : ∀ u ∈ todo, state.lastGamma ≤ u.parentGamma)
    (hwaiting : ∀ u ∈ waiting, state.lastGamma ≤ u.parentGamma) :
    (processNodes fixed todo waiting state htodo hwaiting).processed.length =
      state.processed.length + todo.length := by
  induction todo generalizing waiting state with
  | nil => simp [processNodes]
  | cons u rest ih =>
    simp only [processNodes]
    erw [ih]
    simp only [advanceAccumulator, List.length_append, List.length_cons, List.length_nil]
    omega

/-- Paper: `b:window-tree`, generation processing appends exactly its old pending-node count. -/
theorem processGeneration_processed_length {shape : LocalShape} (fixed : LocalFixed shape)
    (state : TreeState shape) :
    (processGeneration fixed state).processed.length = state.processed.length + state.pending.length :=
  processNodes_processed_length fixed _ _ _ _ _

end GelfondSarnak.Parameters
