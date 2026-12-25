module

public import GelfondSarnak.Parameters.TreeCoherence

@[expose] public section

/-! # Every created height band stays inside its original root band -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Parameters

open Classical Targets

/-- Paper: `b:window-tree`, both child endpoints lie between the parent endpoints. -/
theorem childBand_endpoint_bounds (I : HeightBand) {gamma : ℝ} (hgamma : 0 < gamma)
    (j : Fin (subdivisionCount I.width gamma)) :
    I.lower ≤ (childBand I hgamma j).lower ∧ (childBand I hgamma j).upper ≤ I.upper := by
  have hm := (subdivisionEndpoint_strictMono I hgamma).monotone
  constructor
  · simpa only [childBand, subdivisionEndpoint_zero] using hm (Nat.zero_le j.val)
  · simpa only [childBand, subdivisionEndpoint_last I hgamma] using hm (Nat.succ_le_of_lt j.isLt)

/-- A node's band retains the lower and upper fixed endpoints of its own base. -/
def NodeInRootBand {shape : LocalShape} (fixed : LocalFixed shape) (u : BandNode shape) : Prop :=
  fixed.heightScale u.base ≤ u.band.lower ∧ u.band.upper ≤ fixed.windowLength

/-- Paper: `b:window-tree`, a root child retains the original base's height bounds. -/
theorem rootChildren_in_root_band {shape : LocalShape} (fixed : LocalFixed shape)
    {u : BandNode shape} (hu : u ∈ rootChildren fixed) : NodeInRootBand fixed u := by
  obtain ⟨index, rfl⟩ := List.mem_ofFn.1 hu
  have hraw : (rootChildrenRaw fixed).get index ∈ rootChildrenRaw fixed := List.get_mem _ _
  obtain ⟨pair, _, hj⟩ := List.mem_flatMap.1 hraw
  obtain ⟨j, heq⟩ := List.mem_ofFn.1 hj
  dsimp only [NodeInRootBand]
  rw [← heq]
  exact childBand_endpoint_bounds (rootBand fixed pair.2) (rootGamma_pos fixed) j

/-- Paper: `b:window-tree`, all later children retain the root-band bounds of their parent. -/
theorem recordChildren_in_root_band {shape : LocalShape} (fixed : LocalFixed shape)
    (r : ProcessingRecord shape) (hp : r.previousGamma ≤ r.node.parentGamma) (first : ℕ)
    (hr : NodeInRootBand fixed r.node) {u : BandNode shape}
    (hu : u ∈ recordChildren fixed r hp first) : NodeInRootBand fixed u := by
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hu
  have hh := childBand_endpoint_bounds r.node.band (r.gamma_pos fixed) j
  exact ⟨hr.1.trans hh.1, hh.2.trans hr.2⟩

/-- Paper: `b:window-tree`, processing a generation preserves the fixed root-band bounds for created
and pending nodes. -/
theorem processNodes_in_root_band {shape : LocalShape} (fixed : LocalFixed shape)
    (todo waiting : List (BandNode shape)) (state : TreeAccumulator shape)
    (htodo : ∀ u ∈ todo, state.lastGamma ≤ u.parentGamma)
    (hwaiting : ∀ u ∈ waiting, state.lastGamma ≤ u.parentGamma)
    (hcreated : ∀ u ∈ state.created, NodeInRootBand fixed u)
    (htodoBand : ∀ u ∈ todo, NodeInRootBand fixed u)
    (hwaitingBand : ∀ u ∈ waiting, NodeInRootBand fixed u) :
    (∀ u ∈ (processNodes fixed todo waiting state htodo hwaiting).created, NodeInRootBand fixed u) ∧
    (∀ u ∈ (processNodes fixed todo waiting state htodo hwaiting).pending, NodeInRootBand fixed u) := by
  induction todo generalizing waiting state with
  | nil => exact ⟨hcreated, hwaitingBand⟩
  | cons u rest ih =>
    simp only [processNodes]
    apply ih
    · intro v hv
      rcases List.mem_append.1 hv with hv | hv
      · exact hcreated v hv
      · exact recordChildren_in_root_band fixed _ _ _ (htodoBand u (by simp)) hv
    · intro v hv
      exact htodoBand v (List.mem_cons.2 (Or.inr hv))
    · intro v hv
      rcases List.mem_append.1 hv with hv | hv
      · exact hwaitingBand v hv
      · exact recordChildren_in_root_band fixed _ _ _ (htodoBand u (by simp)) hv

/-- Paper: `b:window-tree`, all finite descents preserve the fixed root-band bounds. -/
theorem processGenerations_in_root_band {shape : LocalShape} (fixed : LocalFixed shape)
    (n : ℕ) (state : TreeState shape)
    (hcreated : ∀ u ∈ state.created, NodeInRootBand fixed u)
    (hpending : ∀ u ∈ state.pending, NodeInRootBand fixed u) :
    (∀ u ∈ (processGenerations fixed n state).created, NodeInRootBand fixed u) ∧
    (∀ u ∈ (processGenerations fixed n state).pending, NodeInRootBand fixed u) := by
  induction n generalizing state with
  | zero => exact ⟨hcreated, hpending⟩
  | succ n ih =>
    have hh := processNodes_in_root_band fixed state.pending [] state.toTreeAccumulator
      state.pendingGamma (by simp) hcreated hpending (by simp)
    exact ih (processGeneration fixed state) hh.1 hh.2

/-- Paper: `b:window-tree`, every actual created node belongs to its original base's root band. -/
theorem parameterTree_in_root_band {shape : LocalShape} (fixed : LocalFixed shape) :
    ∀ u ∈ (parameterTree fixed).created, NodeInRootBand fixed u := by
  exact (processGenerations_in_root_band fixed _ (rootState fixed)
    (fun _ hu => rootChildren_in_root_band fixed hu) (fun _ hu => rootChildren_in_root_band fixed hu)).1

/-- Paper: `b:sp-width`, every actual band has positive lower and upper endpoints. -/
theorem parameterTree_endpoint_pos {shape : LocalShape} (fixed : LocalFixed shape)
    {u : BandNode shape} (hu : u ∈ (parameterTree fixed).created) :
    0 < u.band.lower ∧ 0 < u.band.upper := by
  have hh := parameterTree_in_root_band fixed u hu
  have hlo := (fixed.heightScale_pos u.base).trans_le hh.1
  exact ⟨hlo, hlo.trans u.band.lower_lt_upper⟩

end GelfondSarnak.Parameters
