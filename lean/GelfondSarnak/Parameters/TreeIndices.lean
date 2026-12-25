module

public import GelfondSarnak.Parameters.ParentEdges

@[expose] public section

/-! # Exact indexed lookup of records and nodes in creation order -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Parameters

open Classical Targets

/-- The node at its zero-based position in the full creation history. -/
def treeNode {shape : LocalShape} (fixed : LocalFixed shape)
    (i : Fin (parameterTree fixed).created.length) : BandNode shape := (parameterTree fixed).created.get i

/-- The nonroot internal processing record at its zero-based creation position. -/
def treeRecord {shape : LocalShape} (fixed : LocalFixed shape)
    (i : Fin (parameterTree fixed).processed.length) : ProcessingRecord shape := (parameterTree fixed).processed.get i

/-- Paper: `b:window-tree`, indexed node lookup returns precisely creation number `i+1`. -/
theorem treeNode_creation {shape : LocalShape} (fixed : LocalFixed shape)
    (i : Fin (parameterTree fixed).created.length) : (treeNode fixed i).creation = i.val + 1 := by
  have hh := congrArg (fun l : List ℕ => l[i.val]?) (parameterTree_consecutive fixed)
  simpa only [List.getElem?_map, List.getElem?_eq_getElem i.isLt, Option.map_some, List.get_eq_getElem,
    List.getElem?_range' i.isLt, Nat.one_mul, Option.some.injEq, treeNode, Nat.add_comm] using hh

/-- Paper: `b:window-tree`, indexed internal-record lookup returns precisely creation number `i+1`.
-/
theorem treeRecord_creation {shape : LocalShape} (fixed : LocalFixed shape)
    (i : Fin (parameterTree fixed).processed.length) : (treeRecord fixed i).node.creation = i.val + 1 := by
  have hh := congrArg (fun l : List ℕ => l[i.val]?) (parameterTree_processed_creation fixed)
  simpa only [List.getElem?_map, List.getElem?_eq_getElem i.isLt, Option.map_some, List.get_eq_getElem,
    List.getElem?_range' i.isLt, Nat.one_mul, Option.some.injEq, treeRecord, Nat.add_comm] using hh

/-- Paper: `b:window-tree`, every recorded internal node occurs in the actual creation history. -/
theorem processed_node_created {shape : LocalShape} (fixed : LocalFixed shape)
    {r : ProcessingRecord shape} (hr : r ∈ (parameterTree fixed).processed) :
    r.node ∈ (parameterTree fixed).created := by
  rw [← parameterTree_queue_partition fixed]
  exact List.mem_append.2 (Or.inl (List.mem_map.2 ⟨r, hr, rfl⟩))

/-- Paper: `b:window-tree`, an actual creation identifier identifies exactly one node. -/
theorem created_node_eq_of_creation_eq {shape : LocalShape} (fixed : LocalFixed shape)
    {u v : BandNode shape} (hu : u ∈ (parameterTree fixed).created)
    (hv : v ∈ (parameterTree fixed).created) (hcreation : u.creation = v.creation) : u = v := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hu
  obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hv
  have hi := treeNode_creation fixed i
  have hj := treeNode_creation fixed j
  have hij : i = j := Fin.ext (by change (treeNode fixed i).creation = (treeNode fixed j).creation at hcreation; omega)
  rw [hij]

/-- Paper: `b:window-tree`, an actual creation identifier identifies exactly one internal record. -/
theorem processed_record_eq_of_creation_eq {shape : LocalShape} (fixed : LocalFixed shape)
    {r r' : ProcessingRecord shape} (hr : r ∈ (parameterTree fixed).processed)
    (hr' : r' ∈ (parameterTree fixed).processed) (hcreation : r.node.creation = r'.node.creation) : r = r' := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hr
  obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hr'
  have hi := treeRecord_creation fixed i
  have hj := treeRecord_creation fixed j
  have hij : i = j := Fin.ext (by change (treeRecord fixed i).node.creation = (treeRecord fixed j).node.creation at hcreation; omega)
  rw [hij]

/-- Paper: `b:window-tree`, a positive nonroot parent has an actual internal record. -/
theorem parentRecord_exists {shape : LocalShape} (fixed : LocalFixed shape) (u : BandNode shape)
    (hu : u ∈ (parameterTree fixed).created) (hp : u.parent ≠ 0) :
    ∃ r ∈ (parameterTree fixed).processed, u.parent = r.node.creation ∧ u.parentGamma = r.gamma fixed := by
  rcases parameterTree_exact_parents fixed u hu with hroot | hparent
  · exact (hp hroot.1).elim
  · exact hparent

/-- A positive nonroot parent has a uniquely determined actual internal record. -/
def parentRecord {shape : LocalShape} (fixed : LocalFixed shape) (u : BandNode shape)
    (hu : u ∈ (parameterTree fixed).created) (hp : u.parent ≠ 0) : ProcessingRecord shape :=
  Classical.choose (parentRecord_exists fixed u hu hp)

/-- Paper: `b:window-tree`, parent lookup returns its actual record, identifier and contraction
parameter together. -/
theorem parentRecord_spec {shape : LocalShape} (fixed : LocalFixed shape) (u : BandNode shape)
    (hu : u ∈ (parameterTree fixed).created) (hp : u.parent ≠ 0) :
    parentRecord fixed u hu hp ∈ (parameterTree fixed).processed ∧
      u.parent = (parentRecord fixed u hu hp).node.creation ∧
      u.parentGamma = (parentRecord fixed u hu hp).gamma fixed := by
  exact Classical.choose_spec (parentRecord_exists fixed u hu hp)

/-- Paper: `b:window-tree`, a root child has exactly the root contraction parameter. -/
theorem root_parent_gamma {shape : LocalShape} (fixed : LocalFixed shape) {u : BandNode shape}
    (hu : u ∈ (parameterTree fixed).created) (hp : u.parent = 0) : u.parentGamma = rootGamma fixed := by
  rcases parameterTree_exact_parents fixed u hu with hroot | ⟨r, hr, hparent, hgamma⟩
  · exact hroot.2
  · have hh := consecutiveCreation_mem_bounds (parameterTree_consecutive fixed) (processed_node_created fixed hr)
    omega

/-- The deterministic scale uses the actual internal record, and the factor-two upper leaf scale
otherwise. -/
def treeNodeScale {shape : LocalShape} (fixed : LocalFixed shape) (creation : ℕ) : ℝ :=
  if hzero : creation = 0 then 1
  else if hinternal : creation ≤ (parameterTree fixed).processed.length then
    (treeRecord fixed ⟨creation - 1, by omega⟩).nu
  else
    2 * localEpsilon fixed * leafDifferenceExponent shape.degree (leafCount fixed)
      (creation - (parameterTree fixed).processed.length - 1)

/-- Paper: `b:window-tree`, the indexed root exponent is exactly one. -/
theorem treeNodeScale_zero {shape : LocalShape} (fixed : LocalFixed shape) : treeNodeScale fixed 0 = 1 := by
  simp [treeNodeScale]

/-- Paper: `b:window-tree`, every indexed scale is positive. -/
theorem treeNodeScale_pos {shape : LocalShape} (fixed : LocalFixed shape) (creation : ℕ) :
    0 < treeNodeScale fixed creation := by
  unfold treeNodeScale
  split_ifs
  · norm_num
  · exact ProcessingRecord.nu_pos _
  · have hF : (0 : ℝ) < leafDifferenceExponent shape.degree (leafCount fixed)
        (creation - (parameterTree fixed).processed.length - 1) := by
      exact_mod_cast leafDifferenceExponent_pos shape.degree_pos _ _
    exact mul_pos (mul_pos (by norm_num) (localEpsilon_pos fixed)) hF

/-- Paper: `b:window-tree`, indexed lookup recovers the actual scale at every internal record. -/
theorem treeNodeScale_record {shape : LocalShape} (fixed : LocalFixed shape)
    {r : ProcessingRecord shape} (hr : r ∈ (parameterTree fixed).processed) :
    treeNodeScale fixed r.node.creation = r.nu := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hr
  change treeNodeScale fixed (treeRecord fixed i).node.creation = (treeRecord fixed i).nu
  rw [treeRecord_creation]
  simp only [treeNodeScale, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, dite_false, ite_false, Nat.add_sub_cancel]
  rw [dif_pos (show i.val + 1 ≤ (parameterTree fixed).processed.length by omega)]

/-- Paper: `b:window-tree`, the numerical scale of every parent controls its actual gamma by the
original factor 1000. -/
theorem parent_gamma_le_scale {shape : LocalShape} (fixed : LocalFixed shape)
    {u : BandNode shape} (hu : u ∈ (parameterTree fixed).created) :
    u.parentGamma ≤ fixed.kappa * treeNodeScale fixed u.parent / 1000 := by
  rcases parameterTree_exact_parents fixed u hu with hroot | ⟨r, hr, hparent, hgamma⟩
  · rw [hroot.1, hroot.2, treeNodeScale_zero]
    exact nodeGamma_le_kappa_nu (kappa_pos fixed).le (by norm_num) _ _
  · rw [hparent, hgamma, treeNodeScale_record fixed hr]
    exact nodeGamma_le_kappa_nu (kappa_pos fixed).le r.nu_pos.le _ _

end GelfondSarnak.Parameters
