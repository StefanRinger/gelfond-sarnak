import GelfondSarnak.Morphic.OAITree

/-!
# Tree paths, components and blocks: tools for OAI Section 14.2

* `RTree.mem_pathE`: an edge `w` lies on the path from `u` to `v` iff it is an ancestor of
  exactly one endpoint; `RTree.mem_pathV_iff`: a vertex lies on the path iff its ancestor set
  is sandwiched, `anc u ∩ anc v ⊆ anc z ⊆ anc u ∪ anc v`.
* `RTree.pathV_subset_union` (the path from `u` to `w` lies in the union of the paths through
  `v`), `RTree.pathV_subset_of_mem` and `RTree.card_pathE_lt` (proper subpaths are
  shorter), `RTree.card_pathE` (`|pathE u v| = d(u) + d(v) − 2 d(lca)`).
* Connectivity inside a vertex set (`RTree.Joined`: the whole path lies in the set) and the number
  of components (`RTree.nComp`).
* Blocks (OAI, proof of Lemma 14.3: "cover the resulting forest by `O(B^ρ)` connected blocks of
  diameter at most `L`"). Instead of traversal segments we cut the tree at the anchors, the
  vertices whose depth is `≡ s (mod M)` for the least frequent residue `s`, and at a given set
  `X` of edges: `RTree.blockRoot u` is the deepest anchor-or-cut ancestor of `u`. Blocks are
  path-convex (`RTree.pathV_subset_block`), have depth range `< M`
  (`RTree.depth_lt_of_blockRoot`), contain no edge of `X`, and there are at most
  `|V|/M + |X| + 1` of them.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs Classical
open scoped BigOperators

namespace RTree

variable (T : RTree)

theorem mem_pathE {u v w : ℕ} : w ∈ T.pathE u v ↔ (w ∈ T.anc u ↔ w ∉ T.anc v) := by
  unfold pathE
  simp only [Finset.mem_union, Finset.mem_sdiff]
  tauto

theorem anc_eq_anc_iff {u v : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V) : T.anc u = T.anc v ↔ u = v := by
  constructor
  · intro h
    have h1 : u ∈ T.anc v := h ▸ T.mem_anc_self u
    have h2 : v ∈ T.anc u := h.symm ▸ T.mem_anc_self v
    exact T.anc_antisymm hu hv h1 h2
  · rintro rfl; rfl

theorem pathE_eq_empty_iff {u v : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V) :
    T.pathE u v = ∅ ↔ u = v := by
  rw [← T.anc_eq_anc_iff hu hv]
  constructor
  · intro h
    ext w
    have := T.mem_pathE (u := u) (v := v) (w := w)
    rw [h] at this
    simp only [Finset.notMem_empty, false_iff] at this
    tauto
  · intro h; unfold pathE; rw [h]; simp

/-- The sandwich characterization of path vertices. -/
theorem mem_pathV_iff {u v z : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V) :
    z ∈ T.pathV u v ↔ z ∈ T.V ∧ T.anc u ∩ T.anc v ⊆ T.anc z ∧ T.anc z ⊆ T.anc u ∪ T.anc v := by
  have hl := T.lca_mem_anc hu hv
  have hlu := (Finset.mem_inter.1 hl).1
  have hlv := (Finset.mem_inter.1 hl).2
  have hlV := T.mem_V_of_mem_anc hu hlu
  constructor
  · intro hz
    unfold pathV at hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · refine ⟨hlV, ?_, ?_⟩
      · rw [T.anc_inter_eq hu hv]
      · rw [← T.anc_inter_eq hu hv]; exact Finset.inter_subset_union
    · rcases Finset.mem_union.1 hz with h | h
      · obtain ⟨hzu, hzv⟩ := Finset.mem_sdiff.1 h
        have hzV := T.mem_V_of_mem_anc hu hzu
        refine ⟨hzV, ?_, (T.anc_subset_of_mem hu hzu).trans Finset.subset_union_left⟩
        rw [T.anc_inter_eq hu hv]
        rcases T.anc_total hu hzu hlu with h1 | h1
        · exact absurd (T.mem_anc_of_mem_anc hv hlv h1) hzv
        · exact T.anc_subset_of_mem hzV h1
      · obtain ⟨hzv, hzu⟩ := Finset.mem_sdiff.1 h
        have hzV := T.mem_V_of_mem_anc hv hzv
        refine ⟨hzV, ?_, (T.anc_subset_of_mem hv hzv).trans Finset.subset_union_right⟩
        rw [T.anc_inter_eq hu hv]
        rcases T.anc_total hv hzv hlv with h1 | h1
        · exact absurd (T.mem_anc_of_mem_anc hu hlu h1) hzu
        · exact T.anc_subset_of_mem hzV h1
  · rintro ⟨hzV, h1, h2⟩
    unfold pathV
    by_cases hzu : z ∈ T.anc u
    · by_cases hzv : z ∈ T.anc v
      · -- `z` is a common ancestor containing all common ancestors: it is the lca
        have hz1 : z ∈ T.anc (T.lca u v) := T.mem_anc_lca hu hv hzu hzv
        have hz2 : T.lca u v ∈ T.anc z := h1 (Finset.mem_inter.2 ⟨hlu, hlv⟩)
        rw [T.anc_antisymm hzV hlV hz1 hz2]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hzu, hzv⟩))
    · have := h2 (T.mem_anc_self z)
      rcases Finset.mem_union.1 this with h | h
      · exact absurd h hzu
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨h, hzu⟩))

theorem pathV_self {u : ℕ} (hu : u ∈ T.V) : T.pathV u u = {u} := by
  ext z
  rw [T.mem_pathV_iff hu hu, Finset.mem_singleton]
  constructor
  · rintro ⟨hzV, h1, h2⟩
    simp only [Finset.inter_self, Finset.union_self] at h1 h2
    exact T.anc_antisymm hzV hu (h1 (T.mem_anc_self u) |> fun h => by
      exact h2 (T.mem_anc_self z)) (h1 (T.mem_anc_self u))
  · rintro rfl
    simp [hu]

theorem pathE_subset_union (u v w : ℕ) : T.pathE u w ⊆ T.pathE u v ∪ T.pathE v w := by
  intro z hz
  rw [Finset.mem_union, T.mem_pathE, T.mem_pathE]
  rw [T.mem_pathE] at hz
  tauto

theorem lca_mem_pathV (u v : ℕ) : T.lca u v ∈ T.pathV u v := Finset.mem_insert_self _ _

/-- The path from `u` to `w` lies in the union of the paths through `v`. -/
theorem pathV_subset_union {u v w : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V) (hw : w ∈ T.V) :
    T.pathV u w ⊆ T.pathV u v ∪ T.pathV v w := by
  intro z hz
  unfold pathV at hz
  rcases Finset.mem_insert.1 hz with rfl | hz
  · -- the top of the path from `u` to `w`
    have hl := T.lca_mem_anc hu hw
    have hlu := (Finset.mem_inter.1 hl).1
    have hlw := (Finset.mem_inter.1 hl).2
    have hlV := T.mem_V_of_mem_anc hu hlu
    by_cases hlv : T.lca u w ∈ T.anc v
    · have h1 : T.lca u w ∈ T.anc (T.lca u v) := T.mem_anc_lca hu hv hlu hlv
      have h2 : T.lca u w ∈ T.anc (T.lca v w) := T.mem_anc_lca hv hw hlv hlw
      have huv := T.lca_mem_anc hu hv
      have hvw := T.lca_mem_anc hv hw
      rcases T.anc_total hv (Finset.mem_inter.1 huv).2 (Finset.mem_inter.1 hvw).1 with h3 | h3
      · -- `lca u v` is an ancestor of `lca v w`, hence of `w`
        have h4 : T.lca u v ∈ T.anc w := T.mem_anc_of_mem_anc hw (Finset.mem_inter.1 hvw).2 h3
        have h5 : T.lca u v ∈ T.anc (T.lca u w) :=
          T.mem_anc_lca hu hw (Finset.mem_inter.1 huv).1 h4
        have : T.lca u w = T.lca u v :=
          T.anc_antisymm hlV (T.mem_V_of_mem_anc hu (Finset.mem_inter.1 huv).1) h1 h5
        rw [this]; exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
      · have h4 : T.lca v w ∈ T.anc u := T.mem_anc_of_mem_anc hu (Finset.mem_inter.1 huv).1 h3
        have h5 : T.lca v w ∈ T.anc (T.lca u w) :=
          T.mem_anc_lca hu hw h4 (Finset.mem_inter.1 hvw).2
        have : T.lca u w = T.lca v w :=
          T.anc_antisymm hlV (T.mem_V_of_mem_anc hv (Finset.mem_inter.1 hvw).1) h2 h5
        rw [this]; exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hlu, hlv⟩)))
  · rcases Finset.mem_union.1 (T.pathE_subset_union u v w hz) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem h)
    · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem h)

/-- Subpaths: the path from `u` to a vertex `z` of the path from `u` to `v` lies in it, and the
two pieces partition its edges. -/
theorem pathE_split {u v z : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V) (hz : z ∈ T.pathV u v) :
    T.pathE u z ⊆ T.pathE u v ∧ T.pathE z v ⊆ T.pathE u v ∧
      Disjoint (T.pathE u z) (T.pathE z v) := by
  obtain ⟨-, h1, h2⟩ := (T.mem_pathV_iff hu hv).1 hz
  have key1 : T.pathE u z ⊆ T.pathE u v := by
    intro w hw
    rw [T.mem_pathE] at hw ⊢
    constructor
    · intro hwu hwv; exact (hw.1 hwu) (h1 (Finset.mem_inter.2 ⟨hwu, hwv⟩))
    · intro hwv
      by_contra hwu
      have hwz : w ∈ T.anc z := by
        by_contra hwz; exact hwu (hw.2 hwz)
      rcases Finset.mem_union.1 (h2 hwz) with h | h
      · exact hwu h
      · exact hwv h
  have key2 : T.pathE z v ⊆ T.pathE u v := by
    intro w hw
    rw [T.mem_pathE] at hw ⊢
    constructor
    · intro hwu hwv
      have hwz : w ∈ T.anc z := h1 (Finset.mem_inter.2 ⟨hwu, hwv⟩)
      exact hw.1 hwz hwv
    · intro hwv
      by_contra hwu
      by_cases hwz : w ∈ T.anc z
      · rcases Finset.mem_union.1 (h2 hwz) with h | h
        · exact hwu h
        · exact hwv h
      · exact hwv (by tauto)
  refine ⟨key1, key2, ?_⟩
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  have h3 := key1 hw1
  rw [T.mem_pathE] at hw1 hw2 h3
  tauto

theorem pathE_union {u v z : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V) (hz : z ∈ T.pathV u v) :
    T.pathE u v = T.pathE u z ∪ T.pathE z v := by
  obtain ⟨h1, h2, -⟩ := T.pathE_split hu hv hz
  refine le_antisymm ?_ (Finset.union_subset h1 h2)
  exact T.pathE_subset_union u z v

theorem card_pathE_add {u v z : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V) (hz : z ∈ T.pathV u v) :
    (T.pathE u z).card + (T.pathE z v).card = (T.pathE u v).card := by
  rw [T.pathE_union hu hv hz, Finset.card_union_of_disjoint (T.pathE_split hu hv hz).2.2]

/-- A proper subpath is shorter. -/
theorem card_pathE_lt {u v z : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V) (hz : z ∈ T.pathV u v)
    (hzv : z ≠ v) : (T.pathE u z).card < (T.pathE u v).card := by
  have hzV := (T.mem_pathV_iff hu hv).1 hz |>.1
  have h := T.card_pathE_add hu hv hz
  have : (T.pathE z v).card ≠ 0 := by
    rw [Ne, Finset.card_eq_zero, T.pathE_eq_empty_iff hzV hv]; exact hzv
  omega

theorem pathV_subset_of_mem {u v z : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V) (hz : z ∈ T.pathV u v) :
    T.pathV u z ⊆ T.pathV u v := by
  have hzV := (T.mem_pathV_iff hu hv).1 hz |>.1
  intro y hy
  rw [T.mem_pathV_iff hu hzV] at hy
  rw [T.mem_pathV_iff hu hv]
  obtain ⟨hyV, h1, h2⟩ := hy
  obtain ⟨-, h3, h4⟩ := (T.mem_pathV_iff hu hv).1 hz
  refine ⟨hyV, ?_, ?_⟩
  · intro w hw
    exact h1 (Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hw).1, h3 hw⟩)
  · intro w hw
    rcases Finset.mem_union.1 (h2 hw) with h | h
    · exact Finset.mem_union_left _ h
    · exact h4 h

/-- `|pathE u v| = d(u) + d(v) − 2 d(lca)`. -/
theorem card_pathE {u v : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V) :
    (T.pathE u v).card + 2 * T.depth (T.lca u v) = T.depth u + T.depth v := by
  unfold pathE
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; intro w h1 h2
    exact (Finset.mem_sdiff.1 h1).2 (Finset.mem_sdiff.1 h2).1)]
  have e1 := Finset.card_sdiff_add_card_inter (T.anc u) (T.anc v)
  have e2 := Finset.card_sdiff_add_card_inter (T.anc v) (T.anc u)
  rw [T.anc_inter_eq hu hv, card_anc, card_anc] at e1
  rw [Finset.inter_comm, T.anc_inter_eq hu hv, card_anc, card_anc] at e2
  omega

/-! ### Connectivity inside a vertex set -/

/-- `u` and `v` are joined inside `A`: the whole tree path lies in `A`. -/
def Joined (A : Finset ℕ) (u v : ℕ) : Prop := T.pathV u v ⊆ A

theorem joined_refl {A : Finset ℕ} {u : ℕ} (hu : u ∈ T.V) (huA : u ∈ A) : T.Joined A u u := by
  unfold Joined; rw [T.pathV_self hu]; simpa using huA

theorem joined_symm {A : Finset ℕ} {u v : ℕ} (h : T.Joined A u v) : T.Joined A v u := by
  unfold Joined at *; rwa [pathV_comm]

theorem joined_trans {A : Finset ℕ} {u v w : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V) (hw : w ∈ T.V)
    (h1 : T.Joined A u v) (h2 : T.Joined A v w) : T.Joined A u w :=
  (T.pathV_subset_union hu hv hw).trans (Finset.union_subset h1 h2)

/-- The representative of the component of `u` in `A`: its least joined vertex. -/
def compRep (A : Finset ℕ) (u : ℕ) : ℕ :=
  if h : (A.filter fun v => T.Joined A u v).Nonempty then
    (A.filter fun v => T.Joined A u v).min' h else u

/-- The number of components of `A`. -/
def nComp (A : Finset ℕ) : ℕ := (A.image (T.compRep A)).card

theorem compRep_eq {A : Finset ℕ} (hA : A ⊆ T.V) {u v : ℕ} (hu : u ∈ A) (hv : v ∈ A)
    (h : T.Joined A u v) : T.compRep A u = T.compRep A v := by
  have hfil : (A.filter fun w => T.Joined A u w) = (A.filter fun w => T.Joined A v w) := by
    ext w
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hw, h'⟩
      exact ⟨hw, T.joined_trans (hA hv) (hA hu) (hA hw) (T.joined_symm h) h'⟩
    · rintro ⟨hw, h'⟩
      exact ⟨hw, T.joined_trans (hA hu) (hA hv) (hA hw) h h'⟩
  have hu' : u ∈ A.filter fun w => T.Joined A u w :=
    Finset.mem_filter.2 ⟨hu, T.joined_refl (hA hu) hu⟩
  have hv' : v ∈ A.filter fun w => T.Joined A v w :=
    Finset.mem_filter.2 ⟨hv, T.joined_refl (hA hv) hv⟩
  unfold compRep
  rw [dite_cond_eq_true (eq_true ⟨u, hu'⟩), dite_cond_eq_true (eq_true ⟨v, hv'⟩)]
  simp only [hfil]

theorem joined_compRep {A : Finset ℕ} (hA : A ⊆ T.V) {u : ℕ} (hu : u ∈ A) :
    T.compRep A u ∈ A ∧ T.Joined A u (T.compRep A u) := by
  have hu' : u ∈ A.filter fun w => T.Joined A u w :=
    Finset.mem_filter.2 ⟨hu, T.joined_refl (hA hu) hu⟩
  unfold compRep
  rw [dite_cond_eq_true (eq_true ⟨u, hu'⟩)]
  have := Finset.min'_mem _ ⟨u, hu'⟩
  exact ⟨(Finset.mem_filter.1 this).1, (Finset.mem_filter.1 this).2⟩

/-- Components are separated: equal representatives mean joined vertices. -/
theorem joined_of_compRep_eq {A : Finset ℕ} (hA : A ⊆ T.V) {u v : ℕ} (hu : u ∈ A) (hv : v ∈ A)
    (h : T.compRep A u = T.compRep A v) : T.Joined A u v := by
  have h1 := (T.joined_compRep hA hu).2
  have h2 := (T.joined_compRep hA hv).2
  rw [h] at h1
  exact T.joined_trans (hA hu) (hA (T.joined_compRep hA hv).1) (hA hv) h1 (T.joined_symm h2)

/-- If a map `g : A → R` takes equal values only on joined vertices, then `A` has at most `|R|`
components. -/
theorem nComp_le {A : Finset ℕ} (hA : A ⊆ T.V) (R : Finset ℕ) (g : ℕ → ℕ)
    (hg : ∀ u ∈ A, g u ∈ R) (hjoin : ∀ u ∈ A, ∀ v ∈ A, g u = g v → T.Joined A u v) :
    T.nComp A ≤ R.card := by
  unfold nComp
  refine Finset.card_le_card_of_injOn (fun c => g c) ?_ ?_
  · intro c hc
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hc)
    exact Finset.mem_coe.2 (hg _ (T.joined_compRep hA hu).1)
  · intro c hc c' hc' hcc
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hc)
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hc')
    have h1 := T.joined_compRep hA hu
    have h2 := T.joined_compRep hA hv
    have e1 : T.compRep A u = T.compRep A (T.compRep A u) := T.compRep_eq hA hu h1.1 h1.2
    have e2 : T.compRep A v = T.compRep A (T.compRep A v) := T.compRep_eq hA hv h2.1 h2.2
    have e3 := T.compRep_eq hA h1.1 h2.1 (hjoin _ h1.1 _ h2.1 hcc)
    exact e1.trans (e3.trans e2.symm)

/-! ### Blocks -/

theorem depth_le_of_mem_anc {u w : ℕ} (hu : u ∈ T.V) (hw : w ∈ T.anc u) :
    T.depth w ≤ T.depth u := by
  have := Finset.card_le_card (T.anc_subset_of_mem hu hw)
  rw [card_anc, card_anc] at this
  omega

theorem depth_lt_of_mem_anc {u w : ℕ} (hu : u ∈ T.V) (hw : w ∈ T.anc u) (hne : w ≠ u) :
    T.depth w < T.depth u := by
  have hsub := T.anc_subset_of_mem hu hw
  have hu' : u ∉ T.anc w := fun h => hne (T.anc_antisymm (T.mem_V_of_mem_anc hu hw) hu hw h)
  have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun h =>
    hu' (h ▸ T.mem_anc_self u)⟩)
  rw [card_anc, card_anc] at this
  omega

/-- Every depth below `d(u)` is attained on the ancestor chain of `u`. -/
theorem exists_anc_depth {u : ℕ} (hu : u ∈ T.V) :
    ∀ d ≤ T.depth u, ∃ w ∈ T.anc u, T.depth w = d := by
  revert hu
  refine T.induction_V (P := fun u => ∀ d ≤ T.depth u, ∃ w ∈ T.anc u, T.depth w = d) ?_ ?_ u
  · intro d hd
    rw [depth_zero] at hd
    exact ⟨0, T.mem_anc_self 0, by rw [depth_zero]; omega⟩
  · intro v hv hv0 ih d hd
    rw [T.depth_par hv hv0] at hd
    rcases Nat.lt_or_ge d (T.depth (T.par v) + 1) with h | h
    · obtain ⟨w, hw, hwd⟩ := ih d (by omega)
      exact ⟨w, T.mem_anc_of_mem_anc hv (T.par_mem_anc hv hv0) hw, hwd⟩
    · exact ⟨v, T.mem_anc_self v, by rw [T.depth_par hv hv0]; omega⟩

/-- The block root of `u` for a root set `R ∋ 0`: its deepest ancestor-or-self in `R`. -/
def blockRoot (R : Finset ℕ) (u : ℕ) : ℕ := ((T.anc u ∩ R) ∪ {0}).max' ⟨0, by simp⟩

theorem blockRoot_mem {R : Finset ℕ} (hR : 0 ∈ R) {u : ℕ} (hu : u ∈ T.V) :
    T.blockRoot R u ∈ T.anc u ∩ R := by
  have hmem := Finset.max'_mem ((T.anc u ∩ R) ∪ {0}) ⟨0, by simp⟩
  rcases Finset.mem_union.1 hmem with h | h
  · exact h
  · rw [Finset.mem_singleton] at h
    unfold blockRoot; rw [h]
    exact Finset.mem_inter.2 ⟨T.zero_mem_anc hu, hR⟩

theorem le_blockRoot {R : Finset ℕ} {u w : ℕ} (hw : w ∈ T.anc u ∩ R) : w ≤ T.blockRoot R u :=
  Finset.le_max' _ w (Finset.mem_union_left _ hw)

theorem mem_anc_blockRoot {R : Finset ℕ} (hR : 0 ∈ R) {u w : ℕ} (hu : u ∈ T.V)
    (hw : w ∈ T.anc u ∩ R) : w ∈ T.anc (T.blockRoot R u) := by
  have hr := T.blockRoot_mem hR hu
  rcases T.anc_total hu (Finset.mem_inter.1 hw).1 (Finset.mem_inter.1 hr).1 with h | h
  · exact h
  · have h1 := T.le_of_mem_anc (T.mem_V_of_mem_anc hu (Finset.mem_inter.1 hw).1) h
    have h2 := T.le_blockRoot hw
    rw [le_antisymm h2 h1]; exact T.mem_anc_self _

theorem blockRoot_self {R : Finset ℕ} {u : ℕ} (hu : u ∈ T.V) (huR : u ∈ R) :
    T.blockRoot R u = u := by
  apply le_antisymm
  · unfold blockRoot
    refine Finset.max'_le _ _ _ fun w hw => ?_
    rcases Finset.mem_union.1 hw with h | h
    · exact T.le_of_mem_anc hu (Finset.mem_inter.1 h).1
    · rw [Finset.mem_singleton.1 h]; exact Nat.zero_le _
  · exact T.le_blockRoot (Finset.mem_inter.2 ⟨T.mem_anc_self u, huR⟩)

/-- Blocks are path-convex. -/
theorem pathV_subset_block {R : Finset ℕ} (hR : 0 ∈ R) {u v z : ℕ} (hu : u ∈ T.V)
    (hv : v ∈ T.V) (huv : T.blockRoot R u = T.blockRoot R v) (hz : z ∈ T.pathV u v) :
    T.blockRoot R z = T.blockRoot R u := by
  obtain ⟨hzV, h1, h2⟩ := (T.mem_pathV_iff hu hv).1 hz
  have hru := T.blockRoot_mem hR hu
  have hrv := T.blockRoot_mem hR hv
  rw [← huv] at hrv
  have hrz : T.blockRoot R u ∈ T.anc z ∩ R :=
    Finset.mem_inter.2 ⟨h1 (Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hru).1,
      (Finset.mem_inter.1 hrv).1⟩), (Finset.mem_inter.1 hru).2⟩
  apply le_antisymm
  · have hz' := T.blockRoot_mem hR hzV
    rcases Finset.mem_union.1 (h2 (Finset.mem_inter.1 hz').1) with h | h
    · exact T.le_blockRoot (Finset.mem_inter.2 ⟨h, (Finset.mem_inter.1 hz').2⟩)
    · rw [huv]; exact T.le_blockRoot (Finset.mem_inter.2 ⟨h, (Finset.mem_inter.1 hz').2⟩)
  · exact T.le_blockRoot hrz

/-- With all anchors (depth `≡ s mod M`) among the roots, a block has depth range `< M`. -/
theorem depth_lt_of_blockRoot {R : Finset ℕ} (hR : 0 ∈ R) {M s : ℕ} (hM : 0 < M) (hs : s < M)
    (hanch : ∀ v ∈ T.V, T.depth v % M = s → v ∈ R) {u : ℕ} (hu : u ∈ T.V) :
    T.depth u < T.depth (T.blockRoot R u) + M := by
  by_contra hcon
  push Not at hcon
  set r := T.blockRoot R u
  have hr := T.blockRoot_mem hR hu
  -- a depth in `(d(r), d(r) + M]` with residue `s`
  have hex : ∃ d, T.depth r + 1 ≤ d ∧ d % M = s :=
    ⟨(T.depth r + 1) * M + s, by nlinarith, by
      rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hs]⟩
  set d := Nat.find hex with hd
  have hdspec := Nat.find_spec hex
  rw [← hd] at hdspec
  have hdlt : d < T.depth r + 1 + M := by
    by_contra hge
    push Not at hge
    have hMd : M ≤ d := by omega
    have h2 : (d - M) % M = s := by
      have := hdspec.2
      rw [← Nat.sub_add_cancel hMd, Nat.add_mod_right] at this
      exact this
    have := Nat.find_min' hex ⟨by omega, h2⟩
    rw [← hd] at this
    omega
  have hdmod : d % M = s := hdspec.2
  have hdle : d ≤ T.depth u := by omega
  obtain ⟨w, hw, hwd⟩ := T.exists_anc_depth hu d hdle
  have hwV := T.mem_V_of_mem_anc hu hw
  have hwR : w ∈ R := hanch w hwV (by rw [hwd]; exact hdmod)
  have hwr := T.mem_anc_blockRoot hR hu (Finset.mem_inter.2 ⟨hw, hwR⟩)
  have h3 := T.depth_le_of_mem_anc (T.mem_V_of_mem_anc hu (Finset.mem_inter.1 hr).1) hwr
  have hrr : T.depth (T.blockRoot R u) = T.depth r := rfl
  omega

/-- A block has diameter at most `2(M − 1)`. -/
theorem card_pathE_block {R : Finset ℕ} (hR : 0 ∈ R) {M s : ℕ} (hM : 0 < M) (hs : s < M)
    (hanch : ∀ v ∈ T.V, T.depth v % M = s → v ∈ R) {u v : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V)
    (huv : T.blockRoot R u = T.blockRoot R v) : (T.pathE u v).card + 2 ≤ 2 * M := by
  have h1 := T.depth_lt_of_blockRoot hR hM hs hanch hu
  have h2 := T.depth_lt_of_blockRoot hR hM hs hanch hv
  have hc := T.card_pathE hu hv
  have hru := T.blockRoot_mem hR hu
  have hrv := T.blockRoot_mem hR hv
  rw [← huv] at hrv h2
  have hl := T.lca_mem_anc hu hv
  have hrl : T.blockRoot R u ∈ T.anc (T.lca u v) :=
    T.mem_anc_lca hu hv (Finset.mem_inter.1 hru).1 (Finset.mem_inter.1 hrv).1
  have := T.depth_le_of_mem_anc (T.mem_V_of_mem_anc hu (Finset.mem_inter.1 hl).1) hrl
  omega

/-- An edge whose lower endpoint is a root joins two different blocks. -/
theorem blockRoot_par_ne {R : Finset ℕ} (hR : 0 ∈ R) {w : ℕ} (hw : w ∈ T.V) (hw0 : w ≠ 0)
    (hwR : w ∈ R) : T.blockRoot R (T.par w) ≠ T.blockRoot R w := by
  rw [T.blockRoot_self hw hwR]
  intro h
  have := (Finset.mem_inter.1 (T.blockRoot_mem hR (T.par_mem w hw hw0))).1
  rw [h] at this
  exact T.par_not_mem_self hw hw0 this

/-- Some residue class of depths modulo `M` has at most `|V|/M` vertices. -/
theorem exists_sparse_depth_class {M : ℕ} (hM : 0 < M) :
    ∃ s < M, M * (T.V.filter fun v => T.depth v % M = s).card ≤ T.V.card := by
  by_contra hcon
  push Not at hcon
  have hsum : ∑ s ∈ Finset.range M, (T.V.filter fun v => T.depth v % M = s).card = T.V.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · rintro ⟨s, -, hv, -⟩; exact hv
      · intro hv; exact ⟨_, Nat.mod_lt _ hM, hv, rfl⟩
    · intro s _ s' _ hss'
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv hv'
      exact hss' ((Finset.mem_filter.1 hv).2.symm.trans (Finset.mem_filter.1 hv').2)
  have : M * T.V.card < M * T.V.card := by
    calc M * T.V.card = ∑ s ∈ Finset.range M, M * (T.V.filter fun v => T.depth v % M = s).card := by
          rw [← Finset.mul_sum, hsum]
      _ > ∑ _s ∈ Finset.range M, T.V.card := by
          refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.2 hM⟩ fun s hs => ?_
          exact hcon s (Finset.mem_range.1 hs)
      _ = M * T.V.card := by simp
  exact lt_irrefl _ this

end RTree

end

end GelfondSarnak.Morphic
