module

public import GelfondSarnak.Local.SubtreeFrontier
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! # Exact finite-list sums for stored tree frontiers -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local

/-- Sum a literal nonrepeating sublist inside the original finite index space. -/
theorem sum_fin_of_list {n : ℕ} (l : List ℕ) (hl : l.Nodup)
    (hbound : ∀ i ∈ l, i < n) (f : ℕ → ℤ) :
    (∑ i : Fin n, if i.val ∈ l then f i.val else 0) = (l.map f).sum := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i ∈ l then f i else 0), ← Finset.sum_filter]
  have heq : (Finset.range n).filter (fun i => i ∈ l) = l.toFinset := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hbound i h, h⟩⟩
  rw [heq]
  exact List.sum_toFinset f hl

/-- The exact consecutive interval sum, with endpoints still in creation order. -/
theorem sum_fin_interval {n k m : ℕ} (hbound : k + m ≤ n) (f : ℕ → ℤ) :
    (∑ i : Fin n, if k ≤ i.val ∧ i.val < k + m then f i.val else 0) =
      ((List.range' k m).map f).sum := by
  have h := sum_fin_of_list (n := n) (List.range' k m) (List.nodup_range' 1)
    (fun i hi => by obtain ⟨j, hj, heq⟩ := List.mem_range'.1 hi; omega) f
  simpa only [List.mem_range'_1] using h

/-- Convert a literal positive creation interval to its original finite node indices. -/
theorem sum_fin_creation_interval {n k m : ℕ} (hk : 1 ≤ k) (hbound : k + m ≤ n + 1)
    (f : ℕ → ℤ) :
    (∑ i : Fin n, if k ≤ i.val + 1 ∧ i.val + 1 < k + m then f (i.val + 1) else 0) =
      ((List.range' k m).map f).sum := by
  have h := sum_fin_interval (n := n) (k := k - 1) (m := m) (by omega) (fun i => f (i + 1))
  have hl : (List.range' (k - 1) m).map (fun i => f (i + 1)) = (List.range' k m).map f := by
    have heq : List.map (fun i => i + 1) (List.range' (k - 1) m) = List.range' k m := by
      simpa only [Nat.add_comm _ 1, Nat.add_sub_of_le hk] using
        (List.map_add_range' (a := 1) (k - 1) m 1)
    rw [← heq, List.map_map]
    rfl
  rw [hl] at h
  apply Eq.trans _ h
  apply Finset.sum_congr rfl
  intro i _
  have heq : (k ≤ i.val + 1 ∧ i.val + 1 < k + m) ↔
      (k - 1 ≤ i.val ∧ i.val < k - 1 + m) := by omega
  simp only [heq]

end GelfondSarnak.Local
