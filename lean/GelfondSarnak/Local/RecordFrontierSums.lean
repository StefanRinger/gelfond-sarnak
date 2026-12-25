module

public import GelfondSarnak.Parameters.RecordFrontier
public import GelfondSarnak.Local.FiniteListSums

@[expose] public section

/-! # Exact sums over the recorded processed prefix and pending frontier -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets

/-- Paper: b:sp-formal, b:sp-aff.
The actual frontier sum is precisely the current subtree and the stored
pending list, with no missing node and no multiplicity. -/
theorem record_frontier_sum {shape : LocalShape} (fixed : LocalFixed shape)
    {r : ProcessingRecord shape} (hr : r ∈ (parameterTree fixed).processed) (f : ℕ → ℤ) :
    (∑ i : Fin (parameterTree fixed).created.length,
      if r.node.creation - 1 ≤ i.val ∧ (treeNode fixed i).parent ≤ r.node.creation - 1
      then f (i.val + 1) else 0) = f r.node.creation + (r.pendingOther.map f).sum := by
  have hrecord := parameterTree_record_frontier fixed hr
  have hid := consecutiveCreation_mem_bounds (parameterTree_consecutive fixed) (processed_node_created fixed hr)
  have hh := sum_fin_creation_interval (n := (parameterTree fixed).created.length)
    (k := r.node.creation) (m := r.pendingOther.length + 1) hid.1 (by have := hrecord.2.2.1; omega) f
  calc
    _ = ∑ i : Fin (parameterTree fixed).created.length,
        if r.node.creation ≤ i.val + 1 ∧ i.val + 1 < r.node.creation + (r.pendingOther.length + 1)
        then f (i.val + 1) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      have hcut := hrecord.2.2.2 (treeNode fixed i) (List.get_mem _ _)
      rw [treeNode_creation] at hcut
      have heq : (r.node.creation - 1 ≤ i.val ∧ (treeNode fixed i).parent ≤ r.node.creation - 1) ↔
          (r.node.creation ≤ i.val + 1 ∧ i.val + 1 < r.node.creation + (r.pendingOther.length + 1)) := by omega
      simp only [heq]
    _ = _ := hh
    _ = _ := by rw [List.range'_succ, List.map_cons, List.sum_cons, ← hrecord.2.1]

/-- Paper: b:sp-formal, b:sp-aff.
The stored earlier list contains exactly the root and all preceding
internal creation identifiers, with their original coefficients. -/
theorem record_prefix_sum {shape : LocalShape} (fixed : LocalFixed shape)
    {r : ProcessingRecord shape} (hr : r ∈ (parameterTree fixed).processed) (f : ℕ → ℤ) :
    f 0 + (∑ i : Fin (parameterTree fixed).created.length,
      if i.val < r.node.creation - 1 then f (i.val + 1) else 0) = (r.earlier.map f).sum := by
  have hrecord := parameterTree_record_frontier fixed hr
  have hid := consecutiveCreation_mem_bounds (parameterTree_consecutive fixed) (processed_node_created fixed hr)
  have hh := sum_fin_creation_interval (n := (parameterTree fixed).created.length)
    (k := 1) (m := r.node.creation - 1) (by omega) (by omega) f
  have hsum : (∑ i : Fin (parameterTree fixed).created.length,
      if i.val < r.node.creation - 1 then f (i.val + 1) else 0) =
      ((List.range' 1 (r.node.creation - 1)).map f).sum := by
    apply Eq.trans _ hh
    apply Finset.sum_congr rfl
    intro i _
    have heq : i.val < r.node.creation - 1 ↔
        1 ≤ i.val + 1 ∧ i.val + 1 < 1 + (r.node.creation - 1) := by omega
    simp only [heq]
  rw [hsum, hrecord.1, List.range_eq_range', show r.node.creation = (r.node.creation - 1) + 1 by omega,
    List.range'_succ, List.map_cons, List.sum_cons]
  simp only [Nat.add_sub_cancel, zero_add]

end GelfondSarnak.Local
