import GelfondSarnak.Morphic.OAITree

/-!
# Disjoint subfamilies of integer intervals

OAI, proof of Lemma 14.4: "Hence at most `2J + 1` intervals overlap at a vertex. Greedily
coloring closed intervals ... One color retains at least a `1/(2J + 1)` fraction of pairwise
vertex-disjoint intervals."

We prove the underlying combinatorial fact for closed integer intervals `[l i, r i]`: if every
point is covered by at most `k` intervals of a finite family, then the family contains a pairwise
disjoint subfamily of size at least a `1/k` fraction of the family. The proof is the greedy
argument: pick an interval with the smallest right endpoint, discard every interval meeting it
(all of them contain that right endpoint, so there are at most `k`), and recurse.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

open Classical

/-- A family of integer intervals `[l i, r i]` in which every point lies in at most `k` of them
contains a pairwise disjoint subfamily with at least a `1/k` fraction of the members. -/
theorem exists_disjoint_subfamily {ι : Type*} (I : Finset ι) (l r : ι → ℕ)
    (hlr : ∀ i ∈ I, l i ≤ r i) (k : ℕ)
    (hcover : ∀ x : ℕ, (I.filter fun i => l i ≤ x ∧ x ≤ r i).card ≤ k) :
    ∃ J ⊆ I, I.card ≤ k * J.card ∧ ∀ i ∈ J, ∀ j ∈ J, i ≠ j → r i < l j ∨ r j < l i := by
  induction I using Finset.strongInduction with
  | H I ih =>
    rcases I.eq_empty_or_nonempty with hI | hI
    · exact ⟨∅, by simp, by simp [hI], by simp⟩
    obtain ⟨i₀, hi₀, hmin⟩ := I.exists_min_image r hI
    -- `S`: the intervals meeting `[l i₀, r i₀]`; `I'`: the rest, all to the right of `r i₀`.
    set S := I.filter fun j => l j ≤ r i₀ with hS
    set I' := I.filter fun j => ¬ l j ≤ r i₀ with hI'
    have hi₀I' : i₀ ∉ I' := by
      intro h
      rw [hI', Finset.mem_filter] at h
      exact h.2 (hlr i₀ hi₀)
    have hsub : I' ⊂ I := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, ?_⟩
      intro heq
      exact hi₀I' (heq ▸ hi₀)
    obtain ⟨J', hJ'I', hcard', hdisj'⟩ := ih I' hsub
      (fun i hi => hlr i (Finset.filter_subset _ _ hi))
      (fun x => le_trans
        (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _)))
        (hcover x))
    have hScard : S.card ≤ k := by
      refine le_trans (Finset.card_le_card ?_) (hcover (r i₀))
      intro j hj
      rw [hS, Finset.mem_filter] at hj
      rw [Finset.mem_filter]
      exact ⟨hj.1, hj.2, hmin j hj.1⟩
    have hi₀J' : i₀ ∉ J' := fun h => hi₀I' (hJ'I' h)
    have key : ∀ j ∈ J', r i₀ < l j := by
      intro j hj
      have h := hJ'I' hj
      rw [hI', Finset.mem_filter] at h
      exact Nat.lt_of_not_le h.2
    have hsplit : S.card + I'.card = I.card :=
      Finset.card_filter_add_card_filter_not (s := I) (fun j => l j ≤ r i₀)
    refine ⟨insert i₀ J', ?_, ?_, ?_⟩
    · exact Finset.insert_subset hi₀ (hJ'I'.trans (Finset.filter_subset _ _))
    · rw [Finset.card_insert_of_notMem hi₀J', mul_add, mul_one]
      omega
    · intro i hi j hj hij
      rw [Finset.mem_insert] at hi hj
      rcases hi with rfl | hi <;> rcases hj with rfl | hj
      · exact absurd rfl hij
      · exact Or.inl (key j hj)
      · exact Or.inr (key i hi)
      · exact hdisj' i hi j hj hij

end GelfondSarnak.Morphic
