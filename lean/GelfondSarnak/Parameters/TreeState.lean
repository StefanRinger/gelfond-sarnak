module

public import GelfondSarnak.Parameters.Subdivision
public import GelfondSarnak.Parameters.Exponents

@[expose] public section

/-! # The finite state carried by the local parameter construction -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Parameters

open Targets

/-- A nonroot node retains its group, base, order, band, parent and creation number. -/
structure BandNode (shape : LocalShape) where
  order : ℕ
  group : Fin shape.groups
  base : Fin shape.baseCount
  band : HeightBand
  parent : ℕ
  creation : ℕ
  parentGamma : ℝ
  parentGamma_pos : 0 < parentGamma
  width_lower : parentGamma / 21 ≤ band.width
  width_upper : band.width ≤ parentGamma / 20

/-- The information available when one internal node is processed. Pending
nodes are recorded before its children exist. The root has creation number zero. -/
structure ProcessingRecord (shape : LocalShape) where
  node : BandNode shape
  earlier : List ℕ
  pendingOther : List ℕ
  previousGamma : ℝ
  previousGamma_pos : 0 < previousGamma

/-- Paper: `b:window-tree`, the exact scale selected from the preceding processed node. -/
def ProcessingRecord.nu {shape : LocalShape} (r : ProcessingRecord shape) : ℝ :=
  nextNu shape.degree r.previousGamma

/-- Paper: `b:sp-formal`, the exact number of padded formal coefficients, computed before child
creation. -/
def ProcessingRecord.coefficients {shape : LocalShape} (r : ProcessingRecord shape) : ℕ :=
  coefficientCount (shape.positionCount r.node.base) r.pendingOther.length shape.degree r.node.order

/-- Paper: `b:window-tree`, the exact contraction parameter at a nonroot node. -/
def ProcessingRecord.gamma {shape : LocalShape} (fixed : LocalFixed shape)
    (r : ProcessingRecord shape) : ℝ :=
  nodeGamma fixed.kappa r.nu r.coefficients r.node.order

/-- Paper: `b:window-tree`, every processed node has positive scale. -/
theorem ProcessingRecord.nu_pos {shape : LocalShape} (r : ProcessingRecord shape) : 0 < r.nu :=
  nextNu_pos shape.degree_pos r.previousGamma_pos

/-- Paper: `b:window-tree`, every processed node has positive contraction parameter. -/
theorem ProcessingRecord.gamma_pos {shape : LocalShape} (fixed : LocalFixed shape)
    (r : ProcessingRecord shape) : 0 < r.gamma fixed :=
  nodeGamma_pos (kappa_pos fixed) r.nu_pos _ _

/-- Paper: `b:window-tree`, contraction parameters decrease in processing order. -/
theorem ProcessingRecord.gamma_le_previous {shape : LocalShape} (fixed : LocalFixed shape)
    (r : ProcessingRecord shape) : r.gamma fixed ≤ r.previousGamma / 1000000 :=
  nodeGamma_next_le shape.degree_pos (kappa_le_one fixed) r.previousGamma_pos _ _

/-- Paper: `b:window-tree`, the next subdivision parameter is smaller than the already fixed band
width. -/
theorem ProcessingRecord.gamma_le_width {shape : LocalShape} (fixed : LocalFixed shape)
    (r : ProcessingRecord shape) (hparent : r.previousGamma ≤ r.node.parentGamma) :
    r.gamma fixed ≤ r.node.band.width := by
  have hγ := r.gamma_le_previous fixed
  have hw := r.node.width_lower
  linarith [r.previousGamma_pos]

/-- One step records all nodes created so far and the already processed prefix. -/
structure TreeAccumulator (shape : LocalShape) where
  created : List (BandNode shape)
  processed : List (ProcessingRecord shape)
  lastGamma : ℝ
  lastGamma_pos : 0 < lastGamma
  processedParent : ∀ r ∈ processed, r.previousGamma ≤ r.node.parentGamma

/-- Paper: `b:window-tree`, a processing record only reads the prefix and pending queue. -/
def currentRecord {shape : LocalShape} (state : TreeAccumulator shape)
    (node : BandNode shape) (pendingOther : List (BandNode shape)) : ProcessingRecord shape where
  node := node
  earlier := 0 :: state.processed.map (fun r => r.node.creation)
  pendingOther := pendingOther.map BandNode.creation
  previousGamma := state.lastGamma
  previousGamma_pos := state.lastGamma_pos

/-- Paper: `b:window-tree`, a child is assigned its data before any of its own children are
considered. -/
def recordChild {shape : LocalShape} (fixed : LocalFixed shape)
    (r : ProcessingRecord shape) (hparent : r.previousGamma ≤ r.node.parentGamma)
    (first : ℕ) (j : Fin (subdivisionCount r.node.band.width (r.gamma fixed))) : BandNode shape where
  order := r.node.order - 1
  group := r.node.group
  base := r.node.base
  band := childBand r.node.band (r.gamma_pos fixed) j
  parent := r.node.creation
  creation := first + j.val
  parentGamma := r.gamma fixed
  parentGamma_pos := r.gamma_pos fixed
  width_lower := (childBand_width_bounds r.node.band (r.gamma_pos fixed) (r.gamma_le_width fixed hparent) j).1
  width_upper := (childBand_width_bounds r.node.band (r.gamma_pos fixed) (r.gamma_le_width fixed hparent) j).2

/-- The finite ordered child list. -/
def recordChildren {shape : LocalShape} (fixed : LocalFixed shape)
    (r : ProcessingRecord shape) (hparent : r.previousGamma ≤ r.node.parentGamma)
    (first : ℕ) : List (BandNode shape) := List.ofFn (recordChild fixed r hparent first)

/-- Paper: `b:window-tree`, the number of children is exactly the prescribed ceiling. -/
theorem recordChildren_length {shape : LocalShape} (fixed : LocalFixed shape)
    (r : ProcessingRecord shape) (hparent : r.previousGamma ≤ r.node.parentGamma) (first : ℕ) :
    (recordChildren fixed r hparent first).length = subdivisionCount r.node.band.width (r.gamma fixed) := by
  simp [recordChildren]

/-- Paper: `b:window-tree`, children descend by one order and retain their parent's group and base.
-/
theorem recordChildren_fields {shape : LocalShape} (fixed : LocalFixed shape)
    (r : ProcessingRecord shape) (hparent : r.previousGamma ≤ r.node.parentGamma) (first : ℕ)
    {v : BandNode shape} (hv : v ∈ recordChildren fixed r hparent first) :
    v.order = r.node.order - 1 ∧ v.group = r.node.group ∧ v.base = r.node.base ∧
      v.parent = r.node.creation ∧ v.parentGamma = r.gamma fixed := by
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hv
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Append the new children and the current processing record. -/
def advanceAccumulator {shape : LocalShape} (fixed : LocalFixed shape)
    (state : TreeAccumulator shape) (r : ProcessingRecord shape)
    (hparent : r.previousGamma ≤ r.node.parentGamma) : TreeAccumulator shape where
  created := state.created ++ recordChildren fixed r hparent (state.created.length + 1)
  processed := state.processed ++ [r]
  lastGamma := r.gamma fixed
  lastGamma_pos := r.gamma_pos fixed
  processedParent := by
    intro r' hr'
    rcases List.mem_append.1 hr' with hr' | hr'
    · exact state.processedParent r' hr'
    · have heq : r' = r := List.mem_singleton.1 hr'
      subst r'
      exact hparent

/-- A generation result retains all still pending nodes and its scale invariant. -/
structure TreeState (shape : LocalShape) extends TreeAccumulator shape where
  pending : List (BandNode shape)
  pendingGamma : ∀ u ∈ pending, lastGamma ≤ u.parentGamma

end GelfondSarnak.Parameters
