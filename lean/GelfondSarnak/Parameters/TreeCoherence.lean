module

public import GelfondSarnak.Parameters.EpsilonMargins

@[expose] public section

/-! # Creation numbers, recorded parent scales and pending-node coherence -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Parameters

open Classical Targets

/-- Creation numbers form exactly the initial segment after the root. -/
def ConsecutiveCreation {shape : LocalShape} (nodes : List (BandNode shape)) : Prop :=
  nodes.map BandNode.creation = List.range' 1 nodes.length

/-- Paper: `b:window-tree`, a newly created child batch has precisely its consecutive creation
indices. -/
theorem recordChildren_creation {shape : LocalShape} (fixed : LocalFixed shape)
    (r : ProcessingRecord shape) (hp : r.previousGamma ≤ r.node.parentGamma) (first : ℕ) :
    (recordChildren fixed r hp first).map BandNode.creation =
      List.range' first (subdivisionCount r.node.band.width (r.gamma fixed)) := by
  apply List.ext_getElem
  · simp [recordChildren]
  · intro i hi hj
    simp [recordChildren, recordChild]

/-- Paper: `b:window-tree`, root children start the global creation order at one. -/
theorem rootChildren_consecutive {shape : LocalShape} (fixed : LocalFixed shape) :
    ConsecutiveCreation (rootChildren fixed) := by
  unfold ConsecutiveCreation
  apply List.ext_getElem
  · simp [rootChildren]
  · intro i hi hj
    simp [rootChildren, Nat.add_comm]

/-- Paper: `b:window-tree`, processing a node extends the creation interval without collisions or
omissions. -/
theorem advanceAccumulator_consecutive {shape : LocalShape} (fixed : LocalFixed shape)
    (state : TreeAccumulator shape) (hstate : ConsecutiveCreation state.created)
    (r : ProcessingRecord shape) (hp : r.previousGamma ≤ r.node.parentGamma) :
    ConsecutiveCreation (advanceAccumulator fixed state r hp).created := by
  unfold ConsecutiveCreation at *
  simp only [advanceAccumulator, List.map_append, hstate, recordChildren_creation,
    List.length_append, recordChildren_length]
  simpa only [Nat.add_comm state.created.length 1] using
    (List.range'_append_1 (s := 1) (m := state.created.length)
      (n := subdivisionCount r.node.band.width (r.gamma fixed)))

/-- Paper: `b:window-tree`, every completed generation preserves the exact creation numbering. -/
theorem processNodes_consecutive {shape : LocalShape} (fixed : LocalFixed shape)
    (todo waiting : List (BandNode shape)) (state : TreeAccumulator shape)
    (htodo : ∀ u ∈ todo, state.lastGamma ≤ u.parentGamma)
    (hwaiting : ∀ u ∈ waiting, state.lastGamma ≤ u.parentGamma)
    (hstate : ConsecutiveCreation state.created) :
    ConsecutiveCreation (processNodes fixed todo waiting state htodo hwaiting).created := by
  induction todo generalizing waiting state with
  | nil => exact hstate
  | cons u rest ih =>
    simp only [processNodes]
    apply ih
    exact advanceAccumulator_consecutive fixed state hstate _ _

/-- Paper: `b:window-tree`, bounded-depth iteration retains consecutive creation numbers. -/
theorem processGenerations_consecutive {shape : LocalShape} (fixed : LocalFixed shape)
    (n : ℕ) (state : TreeState shape) (hstate : ConsecutiveCreation state.created) :
    ConsecutiveCreation (processGenerations fixed n state).created := by
  induction n generalizing state with
  | zero => exact hstate
  | succ n ih =>
    apply ih
    exact processNodes_consecutive fixed _ _ _ _ _ hstate

/-- Paper: `b:window-tree`, every actual nonroot node has a unique positive creation index. -/
theorem parameterTree_consecutive {shape : LocalShape} (fixed : LocalFixed shape) :
    ConsecutiveCreation (parameterTree fixed).created :=
  processGenerations_consecutive fixed _ (rootState fixed) (rootChildren_consecutive fixed)

/-- A parent's gamma is either the root parameter or belongs to an already recorded internal node.
-/
def RecordedGamma {shape : LocalShape} (fixed : LocalFixed shape)
    (state : TreeAccumulator shape) (gamma : ℝ) : Prop :=
  gamma = rootGamma fixed ∨ ∃ r ∈ state.processed, gamma = r.gamma fixed

/-- Each created node records an actual internal parent's parameter. -/
def CreatedParentsRecorded {shape : LocalShape} (fixed : LocalFixed shape)
    (state : TreeAccumulator shape) : Prop :=
  ∀ u ∈ state.created, RecordedGamma fixed state u.parentGamma

/-- Paper: `b:window-tree`, recording a new node preserves every previously recorded parent scale.
-/
theorem recordedGamma_advance {shape : LocalShape} (fixed : LocalFixed shape)
    (state : TreeAccumulator shape) (r : ProcessingRecord shape)
    (hp : r.previousGamma ≤ r.node.parentGamma) {gamma : ℝ} (hgamma : RecordedGamma fixed state gamma) :
    RecordedGamma fixed (advanceAccumulator fixed state r hp) gamma := by
  rcases hgamma with hgamma | ⟨r', hr', hgamma⟩
  · exact Or.inl hgamma
  · exact Or.inr ⟨r', List.mem_append.2 (Or.inl hr'), hgamma⟩

/-- Paper: `b:window-tree`, every newly created child's parent scale is put into the processed
record at the same step. -/
theorem advanceAccumulator_parents_recorded {shape : LocalShape} (fixed : LocalFixed shape)
    (state : TreeAccumulator shape) (hstate : CreatedParentsRecorded fixed state)
    (r : ProcessingRecord shape) (hp : r.previousGamma ≤ r.node.parentGamma) :
    CreatedParentsRecorded fixed (advanceAccumulator fixed state r hp) := by
  intro u hu
  rcases List.mem_append.1 hu with hu | hu
  · exact recordedGamma_advance fixed state r hp (hstate u hu)
  · exact Or.inr ⟨r, List.mem_append.2 (Or.inr (by simp)),
      (recordChildren_fields fixed r hp _ hu).2.2.2.2⟩

/-- Paper: `b:window-tree`, processing a generation preserves the actual recorded parent of every
created node. -/
theorem processNodes_parents_recorded {shape : LocalShape} (fixed : LocalFixed shape)
    (todo waiting : List (BandNode shape)) (state : TreeAccumulator shape)
    (htodo : ∀ u ∈ todo, state.lastGamma ≤ u.parentGamma)
    (hwaiting : ∀ u ∈ waiting, state.lastGamma ≤ u.parentGamma)
    (hstate : CreatedParentsRecorded fixed state) :
    CreatedParentsRecorded fixed (processNodes fixed todo waiting state htodo hwaiting).toTreeAccumulator := by
  induction todo generalizing waiting state with
  | nil => exact hstate
  | cons u rest ih =>
    simp only [processNodes]
    apply ih
    exact advanceAccumulator_parents_recorded fixed state hstate _ _

/-- Paper: `b:window-tree`, bounded-depth processing preserves the recorded-parent invariant. -/
theorem processGenerations_parents_recorded {shape : LocalShape} (fixed : LocalFixed shape)
    (n : ℕ) (state : TreeState shape) (hstate : CreatedParentsRecorded fixed state.toTreeAccumulator) :
    CreatedParentsRecorded fixed (processGenerations fixed n state).toTreeAccumulator := by
  induction n generalizing state with
  | zero => exact hstate
  | succ n ih =>
    apply ih
    exact processNodes_parents_recorded fixed _ _ _ _ _ hstate

/-- Paper: `b:window-tree`, the parent parameter of every actual created node belongs to the finite
internal list. -/
theorem parameterTree_parents_recorded {shape : LocalShape} (fixed : LocalFixed shape) :
    CreatedParentsRecorded fixed (parameterTree fixed).toTreeAccumulator := by
  apply processGenerations_parents_recorded
  intro u hu
  exact Or.inl (rootChildren_fields fixed hu).2.2

/-- Paper: `b:window-tree`, pending nodes remain among the actual created nodes after every
processing step. -/
theorem processNodes_pending_created {shape : LocalShape} (fixed : LocalFixed shape)
    (todo waiting : List (BandNode shape)) (state : TreeAccumulator shape)
    (htodo : ∀ u ∈ todo, state.lastGamma ≤ u.parentGamma)
    (hwaiting : ∀ u ∈ waiting, state.lastGamma ≤ u.parentGamma)
    (hcreated : ∀ u ∈ todo ++ waiting, u ∈ state.created) :
    ∀ u ∈ (processNodes fixed todo waiting state htodo hwaiting).pending,
      u ∈ (processNodes fixed todo waiting state htodo hwaiting).created := by
  induction todo generalizing waiting state with
  | nil =>
    intro u hu
    exact hcreated u (by simpa only [List.nil_append, processNodes] using hu)
  | cons u rest ih =>
    simp only [processNodes]
    apply ih
    intro v hv
    rcases List.mem_append.1 hv with hv | hv
    · exact List.mem_append.2 (Or.inl (hcreated v (List.mem_append.2
        (Or.inl (List.mem_cons.2 (Or.inr hv))))))
    · rcases List.mem_append.1 hv with hv | hv
      · exact List.mem_append.2 (Or.inl (hcreated v (List.mem_append.2 (Or.inr hv))))
      · exact List.mem_append.2 (Or.inr hv)

/-- Paper: `b:window-tree`, every terminal pending node has been created in the recorded history. -/
theorem processGenerations_pending_created {shape : LocalShape} (fixed : LocalFixed shape)
    (n : ℕ) (state : TreeState shape) (hcreated : ∀ u ∈ state.pending, u ∈ state.created) :
    ∀ u ∈ (processGenerations fixed n state).pending, u ∈ (processGenerations fixed n state).created := by
  induction n generalizing state with
  | zero => exact hcreated
  | succ n ih =>
    apply ih
    apply processNodes_pending_created
    simpa only [List.append_nil] using hcreated

/-- Paper: `b:window-tree`, every leaf is an actual created node. -/
theorem parameterTree_leaf_created {shape : LocalShape} (fixed : LocalFixed shape) :
    ∀ u ∈ (parameterTree fixed).pending, u ∈ (parameterTree fixed).created := by
  apply processGenerations_pending_created
  exact fun _ h => h

/-- Paper: `b:sp-width`, the global internal minimum controls the parent scale of every actual node.
-/
theorem minimumGamma_le_parent {shape : LocalShape} (fixed : LocalFixed shape)
    {u : BandNode shape} (hu : u ∈ (parameterTree fixed).created) :
    minimumGamma fixed ≤ u.parentGamma := by
  rcases parameterTree_parents_recorded fixed u hu with hroot | ⟨r, hr, hgamma⟩
  · rw [hroot]
    exact minimumGamma_le_root fixed
  · rw [hgamma]
    exact minimumGamma_le_record fixed hr

/-- Paper: `b:sp-width`, every actual child band survives rounding under the single already selected
epsilon. -/
theorem actual_node_band_survives {shape : LocalShape} (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree)
    {u : BandNode shape} (hu : u ∈ (parameterTree fixed).created) :
    (shape.degree : ℝ) + 5 < u.band.width / localEpsilon fixed :=
  localEpsilon_band_survives fixed hs (minimumGamma_le_parent fixed hu) u.width_lower

end GelfondSarnak.Parameters
