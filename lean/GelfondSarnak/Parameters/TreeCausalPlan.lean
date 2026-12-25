module

public import GelfondSarnak.Parameters.TreeIndices
public import GelfondSarnak.Parameters.NodeOrders
public import GelfondSarnak.Parameters.CausalRecursion

@[expose] public section

/-! # The actual parameter tree supplies every causal numerical hypothesis -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Parameters

open Classical Targets

/-- Paper: `b:window-tree`, every actual internal record has at least one padded coefficient. -/
theorem treeRecord_coefficients_pos {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {r : ProcessingRecord shape} (hr : r ∈ (parameterTree fixed).processed) :
    0 < r.coefficients := by
  rw [parameterTree_record_coefficient_count fixed hs hr]
  exact Nat.mul_pos (shape.positionCount_pos r.node.base) (Nat.choose_pos (by omega))

/-- Paper: `b:window-tree`, the exact selected scales satisfy the analytic child margin on every
actual edge. -/
theorem treeNodeScale_child_margin {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {u : BandNode shape} (hu : u ∈ (parameterTree fixed).created) :
    treeNodeScale fixed u.creation ≤ fixed.kappa * treeNodeScale fixed u.parent / 1000000 := by
  have hid := consecutiveCreation_mem_bounds (parameterTree_consecutive fixed) hu
  have hp := parent_gamma_le_scale fixed hu
  by_cases hi : u.creation ≤ (parameterTree fixed).processed.length
  · let i : Fin (parameterTree fixed).processed.length := ⟨u.creation - 1, by omega⟩
    let r := treeRecord fixed i
    have hr : r ∈ (parameterTree fixed).processed := List.get_mem _ _
    have hc : r.node.creation = u.creation := by
      dsimp only [r]
      rw [treeRecord_creation]
      dsimp only [i]
      omega
    have hru : r.node = u := created_node_eq_of_creation_eq fixed (processed_node_created fixed hr) hu hc
    rw [← hc, treeNodeScale_record fixed hr]
    have hprev := (parameterTree fixed).processedParent r hr
    rw [hru] at hprev
    have hnu := nextNu_le shape.degree_pos r.previousGamma_pos.le
    change r.nu ≤ _ at hnu
    linarith
  · have hlength := congrArg List.length (parameterTree_queue_partition fixed)
    simp only [List.length_append, List.length_map] at hlength
    have he : u.creation - (parameterTree fixed).processed.length - 1 < leafCount fixed := by
      unfold leafCount
      omega
    rw [treeNodeScale, dif_neg (by omega : u.creation ≠ 0), dif_neg hi]
    exact leaf_selection_exponent_bound fixed hs he (treeNodeScale_pos fixed u.parent)
      (minimumGamma_le_parent fixed hu) hp

/-- The order used to choose a node's incoming multiplier is its parent's actual order. -/
def treeParentOrder {shape : LocalShape} (fixed : LocalFixed shape)
    (i : Fin (parameterTree fixed).created.length) : ℕ :=
  if hp : (treeNode fixed i).parent = 0 then shape.degree
  else (parentRecord fixed (treeNode fixed i) (List.get_mem _ _) hp).node.order

/-- The coefficient count used at an edge is one at the root and the actual recorded count
elsewhere. -/
def treeParentCoefficients {shape : LocalShape} (fixed : LocalFixed shape)
    (i : Fin (parameterTree fixed).created.length) : ℕ :=
  if hp : (treeNode fixed i).parent = 0 then 1
  else (parentRecord fixed (treeNode fixed i) (List.get_mem _ _) hp).coefficients

/-- Paper: `b:window-tree`, `b:sp-formal`, the literal finite parameter tree is a valid causal
analytic plan. -/
def treeCausalPlan {shape : LocalShape} (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree) :
    CausalStepPlan fixed (parameterTree fixed).created.length where
  parent i := (treeNode fixed i).parent
  parent_le i := by
    have hh := parameterTree_parent_precedes fixed (treeNode fixed i) (List.get_mem _ _)
    rw [treeNode_creation] at hh
    omega
  scale := treeNodeScale fixed
  scale_zero := treeNodeScale_zero fixed
  scale_pos i _ := treeNodeScale_pos fixed i
  order := treeParentOrder fixed
  coefficients := treeParentCoefficients fixed
  coefficients_pos i := by
    unfold treeParentCoefficients
    split_ifs with hp
    · norm_num
    · exact treeRecord_coefficients_pos fixed hs (parentRecord_spec fixed (treeNode fixed i) (List.get_mem _ _) hp).1
  root_order i hp := by simp only [treeParentOrder, dif_pos hp]
  root_coefficients i hp := by simp only [treeParentCoefficients, dif_pos hp]
  nonroot_order i hp := by
    simp only [treeParentOrder, dif_neg hp]
    exact parameterTree_processed_orders fixed hs _ (parentRecord_spec fixed (treeNode fixed i) (List.get_mem _ _) hp).1
  child_margin i := by
    have hh := treeNodeScale_child_margin fixed hs (u := treeNode fixed i) (List.get_mem _ _)
    rwa [treeNode_creation] at hh

end GelfondSarnak.Parameters
