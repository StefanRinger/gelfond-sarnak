module

public import GelfondSarnak.Parameters.TreeBounds

@[expose] public section

/-! # Every noninitial endpoint is separated from the shifted bottom height -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Parameters

open Classical Targets

/-- Paper: `b:window-tree`, a positive subdivision index moves by at least one full child width. -/
theorem childBand_lower_gap (I : HeightBand) {gamma : ℝ} (hgamma : 0 < gamma)
    (hwidth : gamma ≤ I.width) (j : Fin (subdivisionCount I.width gamma)) (hj : 0 < j.val) :
    gamma / 21 ≤ (childBand I hgamma j).lower - I.lower := by
  have hstep := le_subdivision_width hgamma hwidth
  have hjR : (1 : ℝ) ≤ j.val := by exact_mod_cast hj
  have hnonneg : 0 ≤ I.width / (subdivisionCount I.width gamma : ℝ) :=
    le_trans (by positivity) hstep
  have hh := mul_le_mul_of_nonneg_right hjR hnonneg
  change gamma / 21 ≤ I.lower + (j.val : ℝ) * (I.width / subdivisionCount I.width gamma) - I.lower
  linarith

/-- An endpoint is either the original bottom or is at least one child width above it. -/
def NodeLowerGap {shape : LocalShape} (fixed : LocalFixed shape) (u : BandNode shape) : Prop :=
  u.band.lower = fixed.heightScale u.base ∨
    u.parentGamma / 21 ≤ u.band.lower - fixed.heightScale u.base

/-- Paper: `b:window-tree`, the initial subdivision has the asserted bottom-endpoint alternative. -/
theorem rootChildren_lower_gap {shape : LocalShape} (fixed : LocalFixed shape)
    {u : BandNode shape} (hu : u ∈ rootChildren fixed) : NodeLowerGap fixed u := by
  obtain ⟨index, rfl⟩ := List.mem_ofFn.1 hu
  have hraw : (rootChildrenRaw fixed).get index ∈ rootChildrenRaw fixed := List.get_mem _ _
  obtain ⟨pair, _, hj⟩ := List.mem_flatMap.1 hraw
  obtain ⟨j, heq⟩ := List.mem_ofFn.1 hj
  dsimp only [NodeLowerGap]
  rw [← heq]
  by_cases hjzero : j.val = 0
  · exact Or.inl (by simp only [rootChild, childBand, hjzero, subdivisionEndpoint_zero, rootBand])
  · exact Or.inr (childBand_lower_gap (rootBand fixed pair.2) (rootGamma_pos fixed)
      (rootGamma_le_width fixed pair.2) j (by omega))

/-- Paper: `b:window-tree`, the lower-endpoint alternative is preserved under every later
subdivision. -/
theorem recordChildren_lower_gap {shape : LocalShape} (fixed : LocalFixed shape)
    (r : ProcessingRecord shape) (hp : r.previousGamma ≤ r.node.parentGamma) (first : ℕ)
    (hband : NodeInRootBand fixed r.node) (hgap : NodeLowerGap fixed r.node)
    {u : BandNode shape} (hu : u ∈ recordChildren fixed r hp first) : NodeLowerGap fixed u := by
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hu
  by_cases hjzero : j.val = 0
  · have hlower : (recordChild fixed r hp first j).band.lower = r.node.band.lower := by
      simp only [recordChild, childBand, hjzero, subdivisionEndpoint_zero]
    change (recordChild fixed r hp first j).band.lower = fixed.heightScale r.node.base ∨
      r.gamma fixed / 21 ≤ (recordChild fixed r hp first j).band.lower - fixed.heightScale r.node.base
    rw [hlower]
    rcases hgap with hgap | hgap
    · exact Or.inl hgap
    · right
      have hgamma := r.gamma_le_previous fixed
      have hparent : r.gamma fixed ≤ r.node.parentGamma := by linarith [r.previousGamma_pos]
      linarith
  · right
    have hh := childBand_lower_gap r.node.band (r.gamma_pos fixed) (r.gamma_le_width fixed hp) j (by omega)
    change r.gamma fixed / 21 ≤ (childBand r.node.band (r.gamma_pos fixed) j).lower - fixed.heightScale r.node.base
    linarith [hband.1]

/-- Paper: `b:window-tree`, any node property preserved by child creation holds throughout one
generation. -/
theorem processNodes_preserves_property {shape : LocalShape} (fixed : LocalFixed shape)
    (P : BandNode shape → Prop)
    (hchildren : ∀ (r : ProcessingRecord shape) (hp : r.previousGamma ≤ r.node.parentGamma) (first : ℕ),
      P r.node → ∀ u ∈ recordChildren fixed r hp first, P u)
    (todo waiting : List (BandNode shape)) (state : TreeAccumulator shape)
    (htodo : ∀ u ∈ todo, state.lastGamma ≤ u.parentGamma)
    (hwaiting : ∀ u ∈ waiting, state.lastGamma ≤ u.parentGamma)
    (hcreated : ∀ u ∈ state.created, P u) (htodoP : ∀ u ∈ todo, P u) (hwaitingP : ∀ u ∈ waiting, P u) :
    (∀ u ∈ (processNodes fixed todo waiting state htodo hwaiting).created, P u) ∧
    (∀ u ∈ (processNodes fixed todo waiting state htodo hwaiting).pending, P u) := by
  induction todo generalizing waiting state with
  | nil => exact ⟨hcreated, hwaitingP⟩
  | cons u rest ih =>
    simp only [processNodes]
    apply ih
    · intro v hv
      rcases List.mem_append.1 hv with hv | hv
      · exact hcreated v hv
      · exact hchildren _ _ _ (htodoP u (by simp)) v hv
    · intro v hv
      exact htodoP v (List.mem_cons.2 (Or.inr hv))
    · intro v hv
      rcases List.mem_append.1 hv with hv | hv
      · exact hwaitingP v hv
      · exact hchildren _ _ _ (htodoP u (by simp)) v hv

/-- Paper: `b:window-tree`, every child-preserved property holds through the full bounded-depth
construction. -/
theorem processGenerations_preserves_property {shape : LocalShape} (fixed : LocalFixed shape)
    (P : BandNode shape → Prop)
    (hchildren : ∀ (r : ProcessingRecord shape) (hp : r.previousGamma ≤ r.node.parentGamma) (first : ℕ),
      P r.node → ∀ u ∈ recordChildren fixed r hp first, P u)
    (n : ℕ) (state : TreeState shape)
    (hcreated : ∀ u ∈ state.created, P u) (hpending : ∀ u ∈ state.pending, P u) :
    (∀ u ∈ (processGenerations fixed n state).created, P u) ∧
    (∀ u ∈ (processGenerations fixed n state).pending, P u) := by
  induction n generalizing state with
  | zero => exact ⟨hcreated, hpending⟩
  | succ n ih =>
    have hh := processNodes_preserves_property fixed P hchildren state.pending [] state.toTreeAccumulator
      state.pendingGamma (by simp) hcreated hpending (by simp)
    exact ih (processGeneration fixed state) hh.1 hh.2

/-- Paper: `b:sp-width`, every noninitial actual endpoint is separated from its original bottom by
the recorded parent scale. -/
theorem parameterTree_lower_gap {shape : LocalShape} (fixed : LocalFixed shape) :
    ∀ u ∈ (parameterTree fixed).created, NodeLowerGap fixed u := by
  have hroot : ∀ u ∈ (rootState fixed).created, NodeInRootBand fixed u ∧ NodeLowerGap fixed u := by
    intro u hu
    exact ⟨rootChildren_in_root_band fixed hu, rootChildren_lower_gap fixed hu⟩
  have hh := processGenerations_preserves_property fixed
    (fun u => NodeInRootBand fixed u ∧ NodeLowerGap fixed u)
    (fun r hp first hr u hu => ⟨recordChildren_in_root_band fixed r hp first hr.1 hu,
      recordChildren_lower_gap fixed r hp first hr.1 hr.2 hu⟩)
    (shape.degree - 2) (rootState fixed) hroot hroot
  exact fun u hu => (hh.1 u hu).2

end GelfondSarnak.Parameters
