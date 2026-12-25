import GelfondSarnak.Morphic.OAITreePaths

/-!
# Hitting paths in a forest

OAI, Lemma 14.2 (Hitting paths in a forest): "Let a finite forest carry a finite family of
nonempty edge paths. If the family has no `t` pairwise edge-disjoint paths, some set of fewer
than `2t` edges meets every path in the family.

Proof. Root each component. The top of a path is its vertex nearest that root. Choose a path
whose top has maximum depth, and mark its one or two edges incident with the top. Every path
sharing an edge with the chosen path must contain a marked edge. Indeed, a path sharing an edge
below a mark and avoiding that mark remains wholly in the component below it; its top would be
strictly deeper. Remove the paths hit by the marks and repeat. The paths chosen at successive
stages are pairwise edge-disjoint. There are fewer than `t` stages, so fewer than `2t` marked
edges suffice."

Lean representation. We work in a rooted tree `T : RTree` (a forest is handled by attaching
its components to a common root). A path is given by its endpoint pair `(u, v)` with `u ≠ v`;
its edge set is `T.pathE u v` (an edge is named by its lower endpoint) and its top is
`T.lca u v`. The marked edges of a path (`RTree.marks`) are its edges whose parent is the top;
there are at most two of them (`RTree.card_marks_le`). The key step (`RTree.mark_mem_pathE`):
if the top of `(u', v')` is not deeper than the top of `(u, v)` and the two paths share an
edge, then `(u', v')` contains a mark of `(u, v)`. The main result is
`RTree.exists_hitting_set`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Classical

namespace RTree

variable (T : RTree)

/-- The edge set of a path: the edges below the top on either side. -/
theorem pathE_eq_sdiff {u v : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V) :
    T.pathE u v = (T.anc u ∪ T.anc v) \ T.anc (T.lca u v) := by
  rw [← T.anc_inter_eq hu hv]
  unfold pathE
  ext w
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
  tauto

theorem mem_pathE_iff {u v w : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V) :
    w ∈ T.pathE u v ↔ (w ∈ T.anc u ∨ w ∈ T.anc v) ∧ w ∉ T.anc (T.lca u v) := by
  rw [T.pathE_eq_sdiff hu hv, Finset.mem_sdiff, Finset.mem_union]

/-- A path between distinct vertices has an edge. -/
theorem pathE_nonempty {u v : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V) (huv : u ≠ v) :
    (T.pathE u v).Nonempty := by
  by_cases h : u ∈ T.anc v
  · have h' : v ∉ T.anc u := fun h' => huv (T.anc_antisymm hu hv h h')
    exact ⟨v, Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨T.mem_anc_self v, h'⟩)⟩
  · exact ⟨u, Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨T.mem_anc_self u, h⟩)⟩

/-- Below a proper ancestor `ℓ` of `e` there is a child of `ℓ` among the ancestors of `e`. -/
theorem exists_child_mem_anc {e ℓ : ℕ} (he : e ∈ T.V) (hℓ : ℓ ∈ T.anc e) (hne : ℓ ≠ e) :
    ∃ m ∈ T.anc e, m ≠ 0 ∧ T.par m = ℓ := by
  revert hℓ hne
  refine T.induction_V (P := fun e => ℓ ∈ T.anc e → ℓ ≠ e →
    ∃ m ∈ T.anc e, m ≠ 0 ∧ T.par m = ℓ) ?_ ?_ e he
  · intro h hne
    rw [anc_zero, Finset.mem_singleton] at h
    exact absurd h hne
  · intro e he he0 ih hℓ hne
    rw [T.anc_eq_insert he he0, Finset.mem_insert] at hℓ
    rcases hℓ with h | h
    · exact absurd h hne
    · by_cases hp : ℓ = T.par e
      · exact ⟨e, T.mem_anc_self e, he0, hp.symm⟩
      · obtain ⟨m, hm, hm0, hpm⟩ := ih h hp
        exact ⟨m, T.anc_subset_of_mem he (T.par_mem_anc he he0) hm, hm0, hpm⟩

/-- The top of a path is an ancestor of each of its edges. -/
theorem lca_mem_anc_of_mem_pathE {u v e : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V)
    (he : e ∈ T.pathE u v) : T.lca u v ∈ T.anc e := by
  rw [T.mem_pathE_iff hu hv] at he
  obtain ⟨h1, h2⟩ := he
  have hl := T.lca_mem_anc hu hv
  rcases h1 with h1 | h1
  · rcases T.anc_total hu (Finset.mem_inter.1 hl).1 h1 with h | h
    · exact h
    · exact absurd h h2
  · rcases T.anc_total hv (Finset.mem_inter.1 hl).2 h1 with h | h
    · exact h
    · exact absurd h h2

/-- The marked edges of a path: its edges incident with its top. -/
def marks (u v : ℕ) : Finset ℕ := (T.pathE u v).filter fun w => T.par w = T.lca u v

theorem mem_marks {u v w : ℕ} : w ∈ T.marks u v ↔ w ∈ T.pathE u v ∧ T.par w = T.lca u v :=
  Finset.mem_filter

/-- Every edge of a path lies below one of its marks. -/
theorem exists_mark {u v e : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V) (he : e ∈ T.pathE u v) :
    ∃ m ∈ T.anc e, m ∈ T.marks u v := by
  have heV := T.pathE_subset_V hu hv he
  have hl := T.lca_mem_anc_of_mem_pathE hu hv he
  have he' := (T.mem_pathE_iff hu hv).1 he
  have hne : T.lca u v ≠ e := fun h => he'.2 (by rw [h]; exact T.mem_anc_self e)
  obtain ⟨m, hm, hm0, hpm⟩ := T.exists_child_mem_anc heV hl hne
  refine ⟨m, hm, T.mem_marks.2 ⟨(T.mem_pathE_iff hu hv).2 ⟨?_, ?_⟩, hpm⟩⟩
  · rcases he'.1 with h | h
    · exact Or.inl (T.anc_subset_of_mem hu h hm)
    · exact Or.inr (T.anc_subset_of_mem hv h hm)
  · intro hml
    have hmV := T.mem_V_of_mem_anc heV hm
    have h1 := T.le_of_mem_anc (T.mem_V_of_mem_anc heV hl) hml
    have h2 := T.par_lt m hmV hm0
    omega

/-- The key step: a path whose top is not deeper than the top of `(u, v)` and which shares an
edge with the path `(u, v)` contains a mark of `(u, v)`. -/
theorem mark_mem_pathE {u v u' v' e : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V) (hu' : u' ∈ T.V)
    (hv' : v' ∈ T.V) (hmax : T.depth (T.lca u' v') ≤ T.depth (T.lca u v))
    (he : e ∈ T.pathE u v) (he' : e ∈ T.pathE u' v') :
    ∃ m ∈ T.marks u v, m ∈ T.pathE u' v' := by
  obtain ⟨m, hme, hm⟩ := T.exists_mark hu hv he
  refine ⟨m, hm, ?_⟩
  have heV := T.pathE_subset_V hu hv he
  have hl := T.lca_mem_anc_of_mem_pathE hu hv he
  have hl' := T.lca_mem_anc_of_mem_pathE hu' hv' he'
  have hlV := T.mem_V_of_mem_anc heV hl
  have hl'V := T.mem_V_of_mem_anc heV hl'
  -- the top of the second path is an ancestor-or-self of the first top
  have htop : T.lca u' v' ∈ T.anc (T.lca u v) := by
    rcases T.anc_total heV hl hl' with h | h
    · by_cases heq : T.lca u v = T.lca u' v'
      · rw [heq]; exact T.mem_anc_self _
      · exact absurd hmax (not_le.2 (T.depth_lt_of_mem_anc hl'V h heq))
    · exact h
  have hm' := (T.mem_pathE_iff hu hv).1 (T.mem_marks.1 hm).1
  have he'' := (T.mem_pathE_iff hu' hv').1 he'
  rw [T.mem_pathE_iff hu' hv']
  refine ⟨?_, ?_⟩
  · rcases he''.1 with h | h
    · exact Or.inl (T.anc_subset_of_mem hu' h hme)
    · exact Or.inr (T.anc_subset_of_mem hv' h hme)
  · intro h
    exact hm'.2 (T.anc_subset_of_mem hlV htop h)

/-- Two marks of a path are never in ancestor relation unless equal. -/
theorem marks_eq_of_mem_anc {u v a b : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V)
    (ha : a ∈ T.marks u v) (hb : b ∈ T.marks u v) (hab : a ∈ T.anc b) : a = b := by
  rw [mem_marks] at ha hb
  have hbV := T.pathE_subset_V hu hv hb.1
  have hb0 : b ≠ 0 := fun h => T.zero_not_mem_pathE hu hv (by rw [← h]; exact hb.1)
  by_contra hne
  rw [T.anc_eq_insert hbV hb0, Finset.mem_insert] at hab
  rcases hab with h | h
  · exact hne h
  · rw [hb.2] at h
    exact ((T.mem_pathE_iff hu hv).1 ha.1).2 h

/-- A path has at most two marks. -/
theorem card_marks_le {u v : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V) : (T.marks u v).card ≤ 2 := by
  have hone : ∀ x ∈ T.V, ((T.marks u v).filter fun w => w ∈ T.anc x).card ≤ 1 := by
    intro x hx
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    rcases T.anc_total hx ha.2 hb.2 with h | h
    · exact T.marks_eq_of_mem_anc hu hv ha.1 hb.1 h
    · exact (T.marks_eq_of_mem_anc hu hv hb.1 ha.1 h).symm
  have hsub : T.marks u v ⊆ ((T.marks u v).filter fun w => w ∈ T.anc u) ∪
      ((T.marks u v).filter fun w => w ∈ T.anc v) := by
    intro w hw
    have := ((T.mem_pathE_iff hu hv).1 (T.mem_marks.1 hw).1).1
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    tauto
  calc (T.marks u v).card ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ 1 + 1 := Nat.add_le_add (hone u hu) (hone v hv)

end RTree

/-- OAI Lemma 14.2 (hitting paths), for tree paths given by their endpoint pairs. -/
theorem RTree.exists_hitting_set (T : RTree) (t : ℕ) («𝒫» : Finset (ℕ × ℕ))
    (hP : ∀ uv ∈ «𝒫», uv.1 ∈ T.V ∧ uv.2 ∈ T.V ∧ uv.1 ≠ uv.2)
    (hdisj : ¬ ∃ 𝒬 ⊆ «𝒫», 𝒬.card = t ∧ (𝒬 : Set (ℕ × ℕ)).Pairwise
      fun a b => Disjoint (T.pathE a.1 a.2) (T.pathE b.1 b.2)) :
    ∃ H ⊆ T.V, H.card < 2 * t ∧ ∀ uv ∈ «𝒫», (H ∩ T.pathE uv.1 uv.2).Nonempty := by
  induction t generalizing «𝒫» with
  | zero =>
    exact (hdisj ⟨∅, Finset.empty_subset _, Finset.card_empty, by simp⟩).elim
  | succ t ih =>
    rcases «𝒫».eq_empty_or_nonempty with h𝒫 | h𝒫
    · refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
      intro uv huv
      rw [h𝒫] at huv
      simp at huv
    -- a path whose top has maximal depth
    obtain ⟨P, hP𝒫, hPmax⟩ :=
      Finset.exists_max_image «𝒫» (fun uv => T.depth (T.lca uv.1 uv.2)) h𝒫
    obtain ⟨hu, hv, huv⟩ := hP P hP𝒫
    -- every member sharing an edge with `P` contains a mark of `P`
    have key : ∀ Q ∈ «𝒫», ¬ Disjoint (T.pathE P.1 P.2) (T.pathE Q.1 Q.2) →
        ¬ Disjoint (T.marks P.1 P.2) (T.pathE Q.1 Q.2) := by
      intro Q hQ hnd
      obtain ⟨hu', hv', -⟩ := hP Q hQ
      rw [Finset.not_disjoint_iff] at hnd ⊢
      obtain ⟨e, he, he'⟩ := hnd
      exact T.mark_mem_pathE hu hv hu' hv' (hPmax Q hQ) he he'
    -- the members missed by the marks
    obtain ⟨𝒫', h𝒫'⟩ : ∃ 𝒫' : Finset (ℕ × ℕ),
        𝒫' = «𝒫».filter fun Q => Disjoint (T.marks P.1 P.2) (T.pathE Q.1 Q.2) := ⟨_, rfl⟩
    have hmem' : ∀ Q, Q ∈ 𝒫' ↔ Q ∈ «𝒫» ∧ Disjoint (T.marks P.1 P.2) (T.pathE Q.1 Q.2) := by
      intro Q; rw [h𝒫', Finset.mem_filter]
    have hP'sub : 𝒫' ⊆ «𝒫» := fun Q hQ => ((hmem' Q).1 hQ).1
    have hPnot : P ∉ 𝒫' := by
      intro h
      refine key P hP𝒫 ?_ ((hmem' P).1 h).2
      rw [Finset.not_disjoint_iff]
      obtain ⟨e, he⟩ := T.pathE_nonempty hu hv huv
      exact ⟨e, he, he⟩
    have hdisj' : ¬ ∃ 𝒬 ⊆ 𝒫', 𝒬.card = t ∧ (𝒬 : Set (ℕ × ℕ)).Pairwise
        fun a b => Disjoint (T.pathE a.1 a.2) (T.pathE b.1 b.2) := by
      rintro ⟨𝒬, h𝒬, hcard, hpw⟩
      apply hdisj
      have hP𝒬 : P ∉ 𝒬 := fun h => hPnot (h𝒬 h)
      refine ⟨insert P 𝒬, Finset.insert_subset hP𝒫 (h𝒬.trans hP'sub),
        by rw [Finset.card_insert_of_notMem hP𝒬, hcard], ?_⟩
      rw [Finset.coe_insert, Set.pairwise_insert]
      refine ⟨hpw, fun Q hQ _ => ?_⟩
      have hQ' := h𝒬 hQ
      have hd : Disjoint (T.pathE P.1 P.2) (T.pathE Q.1 Q.2) := by
        by_contra hnd
        exact key Q (hP'sub hQ') hnd ((hmem' Q).1 hQ').2
      exact ⟨hd, hd.symm⟩
    obtain ⟨H', hH'V, hH'card, hH'⟩ := ih 𝒫' (fun uv huv => hP uv (hP'sub huv)) hdisj'
    refine ⟨H' ∪ T.marks P.1 P.2, Finset.union_subset hH'V ?_, ?_, ?_⟩
    · intro w hw
      exact T.pathE_subset_V hu hv (T.mem_marks.1 hw).1
    · have := T.card_marks_le hu hv
      have := Finset.card_union_le H' (T.marks P.1 P.2)
      omega
    · intro Q hQ
      by_cases hQ' : Q ∈ 𝒫'
      · obtain ⟨w, hw⟩ := hH' Q hQ'
        rw [Finset.mem_inter] at hw
        exact ⟨w, Finset.mem_inter.2 ⟨Finset.mem_union_left _ hw.1, hw.2⟩⟩
      · have hnd : ¬ Disjoint (T.marks P.1 P.2) (T.pathE Q.1 Q.2) := fun h =>
          hQ' ((hmem' Q).2 ⟨hQ, h⟩)
        rw [Finset.not_disjoint_iff] at hnd
        obtain ⟨w, hw, hw'⟩ := hnd
        exact ⟨w, Finset.mem_inter.2 ⟨Finset.mem_union_right _ hw, hw'⟩⟩

end

end GelfondSarnak.Morphic
