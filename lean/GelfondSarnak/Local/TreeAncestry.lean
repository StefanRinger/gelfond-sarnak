module

public import GelfondSarnak.Local.ActualTaylorEdge

@[expose] public section

/-! # Exact orders and nested height bands on the actual affine path -/

set_option autoImplicit false
noncomputable section
open Classical

namespace GelfondSarnak.Local
open Parameters Targets

/-- The order and band information needed to propagate Taylor returns along an actual edge. -/
def AffineParentData {shape : LocalShape} (state : TreeAccumulator shape) (u : BandNode shape) : Prop :=
  (u.parent = 0 ∧ u.order = shape.degree - 1) ∨ ∃ r ∈ state.processed,
    u.parent = r.node.creation ∧ u.order = r.node.order - 1 ∧
      r.node.band.lower ≤ u.band.lower ∧ u.band.upper ≤ r.node.band.upper

/-- Paper: `b:window-tree`, already recorded affine ancestry persists after a processing step. -/
theorem affineParentData_advance {shape : LocalShape} (fixed : LocalFixed shape)
    (state : TreeAccumulator shape) (r : ProcessingRecord shape) (hp : r.previousGamma ≤ r.node.parentGamma)
    {u : BandNode shape} (hu : AffineParentData state u) :
    AffineParentData (advanceAccumulator fixed state r hp) u := by
  rcases hu with hu | ⟨r', hr', hrest⟩
  · exact Or.inl hu
  · exact Or.inr ⟨r', List.mem_append.2 (Or.inl hr'), hrest⟩

/-- Paper: `b:window-tree`, every newly created edge decreases the order and stays inside its
parent's real band. -/
theorem advanceAccumulator_affine_ancestry {shape : LocalShape} (fixed : LocalFixed shape)
    (state : TreeAccumulator shape) (hstate : ∀ u ∈ state.created, AffineParentData state u)
    (r : ProcessingRecord shape) (hp : r.previousGamma ≤ r.node.parentGamma) :
    ∀ u ∈ (advanceAccumulator fixed state r hp).created,
      AffineParentData (advanceAccumulator fixed state r hp) u := by
  intro u hu
  rcases List.mem_append.1 hu with hu | hu
  · exact affineParentData_advance fixed state r hp (hstate u hu)
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hu
    exact Or.inr ⟨r, List.mem_append.2 (Or.inr (by simp)), rfl, rfl,
      (childBand_endpoint_bounds r.node.band (r.gamma_pos fixed) j).1,
      (childBand_endpoint_bounds r.node.band (r.gamma_pos fixed) j).2⟩

/-- Paper: `b:window-tree`, queue processing retains exact affine ancestry. -/
theorem processNodes_affine_ancestry {shape : LocalShape} (fixed : LocalFixed shape)
    (todo waiting : List (BandNode shape)) (state : TreeAccumulator shape)
    (htodo : ∀ u ∈ todo, state.lastGamma ≤ u.parentGamma)
    (hwaiting : ∀ u ∈ waiting, state.lastGamma ≤ u.parentGamma)
    (hstate : ∀ u ∈ state.created, AffineParentData state u) :
    ∀ u ∈ (processNodes fixed todo waiting state htodo hwaiting).created,
      AffineParentData (processNodes fixed todo waiting state htodo hwaiting).toTreeAccumulator u := by
  induction todo generalizing waiting state with
  | nil => exact hstate
  | cons u rest ih =>
    simp only [processNodes]
    apply ih
    exact advanceAccumulator_affine_ancestry fixed state hstate _ _

/-- Paper: `b:window-tree`, finite generation processing retains exact affine ancestry. -/
theorem processGenerations_affine_ancestry {shape : LocalShape} (fixed : LocalFixed shape)
    (n : ℕ) (state : TreeState shape)
    (hstate : ∀ u ∈ state.created, AffineParentData state.toTreeAccumulator u) :
    ∀ u ∈ (processGenerations fixed n state).created,
      AffineParentData (processGenerations fixed n state).toTreeAccumulator u := by
  induction n generalizing state with
  | zero => exact hstate
  | succ n ih =>
    apply ih
    exact processNodes_affine_ancestry fixed _ _ _ _ _ hstate

/-- Paper: `b:window-tree`, every node has its literal parent order and nested real band. -/
theorem parameterTree_affine_ancestry {shape : LocalShape} (fixed : LocalFixed shape) :
    ∀ u ∈ (parameterTree fixed).created, AffineParentData (parameterTree fixed).toTreeAccumulator u := by
  apply processGenerations_affine_ancestry
  intro u hu
  exact Or.inl ⟨(rootChildren_fields fixed hu).2.1, (rootChildren_fields fixed hu).1⟩

/-- Paper: `b:sp-aff`, actual nonroot parent lookup preserves the exact order decrement and band
containment. -/
theorem parentRecord_affine_fields {shape : LocalShape} (fixed : LocalFixed shape)
    {u : BandNode shape} (hu : u ∈ (parameterTree fixed).created) (hp : u.parent ≠ 0) :
    let r := parentRecord fixed u hu hp
    u.order = r.node.order - 1 ∧ r.node.band.lower ≤ u.band.lower ∧ u.band.upper ≤ r.node.band.upper := by
  rcases parameterTree_affine_ancestry fixed u hu with hzero | ⟨r, hr, hparent, hrest⟩
  · exact (hp hzero.1).elim
  · have hs := parentRecord_spec fixed u hu hp
    have heq : r = parentRecord fixed u hu hp :=
      processed_record_eq_of_creation_eq fixed hr hs.1 (hparent.symm.trans hs.2.1)
    simpa only [heq] using hrest

/-- Paper: `b:sp-aff`, root children have precisely the starting Taylor order `s-1`. -/
theorem actual_root_child_order {shape : LocalShape} (fixed : LocalFixed shape)
    {u : BandNode shape} (hu : u ∈ (parameterTree fixed).created) (hp : u.parent = 0) :
    u.order = shape.degree - 1 := by
  rcases parameterTree_affine_ancestry fixed u hu with hroot | ⟨r, hr, hparent, _⟩
  · exact hroot.2
  · have hb := (consecutiveCreation_mem_bounds (parameterTree_consecutive fixed) (processed_node_created fixed hr)).1
    omega

/-- Paper: `b:sp-aff`, nested real bands give nested literal integer height ranges, including the
exceptional original bottom convention. -/
theorem nested_node_height_range {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    {u v : BandNode shape} (hu : u ∈ (parameterTree fixed).created)
    (hv : v ∈ (parameterTree fixed).created) (hbase : v.base = u.base)
    (hlower : u.band.lower ≤ v.band.lower) (hupper : v.band.upper ≤ u.band.upper)
    (hN : 1 < N) (hQ : 2 ≤ localBaseRadix fixed (localEpsilon fixed) N u.base)
    (hQupper : (localBaseRadix fixed (localEpsilon fixed) N u.base : ℝ) ≤ N ^ localEpsilon fixed) :
    nodeHeightRange grid v ⊆ nodeHeightRange grid u := by
  have hlog : 0 ≤ Real.logb (localBaseRadix fixed (localEpsilon fixed) N u.base : ℝ) N := by
    apply div_nonneg (Real.log_nonneg hN.le)
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ localBaseRadix fixed (localEpsilon fixed) N u.base by omega))
  have hlo : nodeLowerHeight grid u ≤ nodeLowerHeight grid v := by
    by_cases hbottom : u.band.lower = fixed.heightScale u.base
    · rw [nodeLowerHeight, if_pos hbottom]
      simpa only [hbase] using nodeLowerHeight_ge_bottom hs grid hv hN (by simpa only [hbase] using hQ) (by simpa only [hbase] using hQupper)
    · have hnot : v.band.lower ≠ fixed.heightScale v.base := by
        intro heq
        have hu0 := (parameterTree_in_root_band fixed u hu).1
        rw [hbase] at heq
        apply hbottom
        linarith
      rw [nodeLowerHeight, if_neg hbottom, nodeLowerHeight, if_neg hnot]
      simp only [roundedHeight, hbase]
      exact Nat.ceil_mono (mul_le_mul_of_nonneg_right hlower hlog)
  have hhi : nodeUpperHeight grid v ≤ nodeUpperHeight grid u := by
    simp only [nodeUpperHeight, roundedHeight, hbase]
    exact Nat.ceil_mono (mul_le_mul_of_nonneg_right hupper hlog)
  intro height hheight
  have hh := Finset.mem_Ioc.1 hheight
  exact Finset.mem_Ioc.2 ⟨hlo.trans_lt hh.1, hh.2.trans hhi⟩

end GelfondSarnak.Local
