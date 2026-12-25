import Mathlib

/-!
# Independent sets for bounded dependencies

OAI, proof of Lemma 14.6: "On the selected primes draw a directed dependency edge `p → q` if the
test for `p` contains `q`. Its outdegree is at most `JD`. Every induced subgraph of the underlying
undirected graph has average degree at most `2JD`. Successively choose a vertex of degree at most
`2JD` and delete its neighbors. The resulting independent set has size at least a constant times
`B^{1-2ρ}/(JD + 1)`."

`exists_indep_subset`: if every element of a finite set `s` depends on at most `d` elements, some
subset `t` with `|s| ≤ (2d + 1)|t|` has no dependencies between distinct members. The proof picks
an element of in-degree at most `d` (it exists by double counting), keeps it, deletes it together
with its in- and out-neighbours, and recurses.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

open Classical

/-- Some element of a nonempty set has at most `d` in-neighbours, if every out-degree is at
most `d` (double counting). -/
theorem exists_low_indegree {α : Type*} (s : Finset α) (hs : s.Nonempty) (dep : α → Finset α)
    (d : ℕ) (hd : ∀ x ∈ s, (dep x).card ≤ d) :
    ∃ y ∈ s, (s.filter fun x => y ∈ dep x).card ≤ d := by
  have hsum : ∑ y ∈ s, (s.filter fun x => y ∈ dep x).card ≤ ∑ _y ∈ s, d := by
    calc ∑ y ∈ s, (s.filter fun x => y ∈ dep x).card
        = ∑ y ∈ s, ∑ x ∈ s, (if y ∈ dep x then 1 else 0) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.card_filter]
      _ = ∑ x ∈ s, ∑ y ∈ s, (if y ∈ dep x then 1 else 0) := Finset.sum_comm
      _ = ∑ x ∈ s, (s.filter fun y => y ∈ dep x).card := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.card_filter]
      _ ≤ ∑ _x ∈ s, d := by
          refine Finset.sum_le_sum fun x hx => ?_
          calc (s.filter fun y => y ∈ dep x).card ≤ (dep x).card := by
                refine Finset.card_le_card fun y hy => ?_
                exact (Finset.mem_filter.1 hy).2
            _ ≤ d := hd x hx
  exact Finset.exists_le_of_sum_le hs hsum

/-- OAI, proof of Lemma 14.6 (independent set): if every member of `s` depends on at most `d`
elements, a subset `t` with `|s| ≤ (2d+1)|t|` has no dependency between distinct members. -/
theorem exists_indep_subset {α : Type*} (dep : α → Finset α) (d : ℕ) :
    ∀ s : Finset α, (∀ x ∈ s, (dep x).card ≤ d) →
      ∃ t ⊆ s, s.card ≤ (2 * d + 1) * t.card ∧ ∀ x ∈ t, ∀ y ∈ t, y ∈ dep x → y = x := by
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
  intro hd
  rcases s.eq_empty_or_nonempty with hs | hs
  · exact ⟨∅, by simp [hs], by simp [hs], by simp⟩
  obtain ⟨y, hy, hyin⟩ := exists_low_indegree s hs dep d hd
  set N : Finset α := insert y ((s.filter fun x => y ∈ dep x) ∪ (dep y ∩ s)) with hN
  have hNcard : N.card ≤ 2 * d + 1 := by
    calc N.card ≤ ((s.filter fun x => y ∈ dep x) ∪ (dep y ∩ s)).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ (s.filter fun x => y ∈ dep x).card + (dep y ∩ s).card + 1 := by
          have := Finset.card_union_le (s.filter fun x => y ∈ dep x) (dep y ∩ s)
          omega
      _ ≤ d + d + 1 := by
          have h2 : (dep y ∩ s).card ≤ d :=
            (Finset.card_le_card Finset.inter_subset_left).trans (hd y hy)
          omega
      _ = 2 * d + 1 := by ring
  have hyN : y ∈ N := Finset.mem_insert_self _ _
  set s' := s \ N with hs'
  have hss : s' ⊂ s := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.sdiff_subset, fun h => ?_⟩
    have : y ∈ s' := h ▸ hy
    exact (Finset.mem_sdiff.1 this).2 hyN
  obtain ⟨t', ht's, hcard', hind'⟩ :=
    ih s' hss fun x hx => hd x (Finset.mem_sdiff.1 hx).1
  have hyt' : y ∉ t' := fun h => (Finset.mem_sdiff.1 (ht's h)).2 hyN
  refine ⟨insert y t', ?_, ?_, ?_⟩
  · exact Finset.insert_subset hy (ht's.trans Finset.sdiff_subset)
  · have h1 : s.card ≤ s'.card + N.card := by
      have := Finset.card_le_card_sdiff_add_card (s := s) (t := N)
      omega
    rw [Finset.card_insert_of_notMem hyt']
    nlinarith
  · intro x hx z hz hzx
    rcases Finset.mem_insert.1 hx with rfl | hx'
    · rcases Finset.mem_insert.1 hz with rfl | hz'
      · rfl
      · exfalso
        have hzs' := ht's hz'
        have hzs := (Finset.mem_sdiff.1 hzs').1
        refine (Finset.mem_sdiff.1 hzs').2 ?_
        rw [hN]
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hzx, hzs⟩))
    · rcases Finset.mem_insert.1 hz with rfl | hz'
      · exfalso
        have hxs' := ht's hx'
        have hxs := (Finset.mem_sdiff.1 hxs').1
        refine (Finset.mem_sdiff.1 hxs').2 ?_
        rw [hN]
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hxs, hzx⟩))
      · exact hind' x hx' z hz' hzx

end GelfondSarnak.Morphic
