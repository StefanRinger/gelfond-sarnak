module

public import GelfondSarnak.Parameters.QueueOrder

@[expose] public section

/-! # Internal-node orders in the actual finite processing history -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Parameters

open Classical Targets

/-- Paper: `b:window-tree`, a generation appends only the orders actually present in its pending
queue. -/
theorem processNodes_processed_orders {shape : LocalShape} (fixed : LocalFixed shape)
    (todo waiting : List (BandNode shape)) (state : TreeAccumulator shape)
    (htodo : ∀ u ∈ todo, state.lastGamma ≤ u.parentGamma)
    (hwaiting : ∀ u ∈ waiting, state.lastGamma ≤ u.parentGamma) (lower upper : ℕ)
    (hstate : ∀ r ∈ state.processed, lower ≤ r.node.order ∧ r.node.order < upper)
    (horders : ∀ u ∈ todo, lower ≤ u.order ∧ u.order < upper) :
    ∀ r ∈ (processNodes fixed todo waiting state htodo hwaiting).processed,
      lower ≤ r.node.order ∧ r.node.order < upper := by
  induction todo generalizing waiting state with
  | nil => exact hstate
  | cons u rest ih =>
    simp only [processNodes]
    apply ih
    · intro r hr
      rcases List.mem_append.1 hr with hr | hr
      · exact hstate r hr
      · have heq := List.mem_singleton.1 hr
        subst r
        exact horders u (by simp)
    · intro v hv
      exact horders v (List.mem_cons.2 (Or.inr hv))

/-- Paper: `b:window-tree`, bounded-depth processing stops before processing the terminal leaf
order. -/
theorem processGenerations_processed_orders {shape : LocalShape} (fixed : LocalFixed shape)
    (n terminal upper : ℕ) (state : TreeState shape)
    (hstate : ∀ r ∈ state.processed, terminal + 1 ≤ r.node.order ∧ r.node.order < upper)
    (hpending : ∀ u ∈ state.pending, u.order = terminal + n)
    (hupper : terminal + n < upper) :
    ∀ r ∈ (processGenerations fixed n state).processed,
      terminal + 1 ≤ r.node.order ∧ r.node.order < upper := by
  induction n generalizing state with
  | zero => exact hstate
  | succ n ih =>
    apply ih (processGeneration fixed state)
    · apply processNodes_processed_orders fixed _ _ _ _ _ (terminal + 1) upper hstate
      intro u hu
      rw [hpending u hu]
      exact ⟨by omega, hupper⟩
    · apply processGeneration_pending_order fixed state (terminal + n)
      simpa only [Nat.add_assoc] using hpending
    · omega

/-- Paper: `b:window-tree`, `b:sp-formal`, every recorded nonroot internal node has order between
two and `s-1`. -/
theorem parameterTree_processed_orders {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ r ∈ (parameterTree fixed).processed, 2 ≤ r.node.order ∧ r.node.order < shape.degree := by
  apply processGenerations_processed_orders fixed (shape.degree - 2) 1 shape.degree (rootState fixed)
  · simp [rootState]
  · intro u hu
    have hh := (rootChildren_fields fixed hu).1
    omega
  · omega

/-- Paper: `b:window-tree`, a record's coefficient count uses a legitimate nonnegative degree
difference. -/
theorem parameterTree_record_coefficient_count {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {r : ProcessingRecord shape} (hr : r ∈ (parameterTree fixed).processed) :
    r.coefficients = shape.positionCount r.node.base *
      (1 + r.pendingOther.length + (shape.degree - r.node.order)).choose (shape.degree - r.node.order) := by
  have ho := (parameterTree_processed_orders fixed hs r hr).2.le
  unfold ProcessingRecord.coefficients coefficientCount
  congr 2
  omega

end GelfondSarnak.Parameters
