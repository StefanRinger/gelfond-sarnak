import GelfondSarnak.Morphic.OAIConfig

/-!
# Rooted trees in parent-array form and the first-visit tree of a line

OAI, Section 14.1: "For a closed line `d`, construct a rooted tree `T` on its distinct offsets as
follows. Start at `b₀ = 0`. Whenever a step reaches an offset not visited previously, add that
vertex and join it to the current vertex by the step just taken. Every other step is a return."

Lean representation. A rooted tree (`RTree`) has vertex set `V ⊆ ℕ`, root `0` and a parent map
with `par v < v` for `v ≠ 0`. The ancestors-or-self of `v` form `anc v`; the tree path between
`u` and `v` has edge set `anc u ∆ anc v` (`pathE`, an edge is named by its lower endpoint) and
vertex set `pathE u v ∪ {lca u v}` (`pathV`). Offsets telescope along ancestors
(`pos_sub_pos`): `b(v) − b(u) = ∑_{w ∈ anc v ∖ anc u} δ_w − ∑_{w ∈ anc u ∖ anc v} δ_w`.

The first-visit tree of a line with offsets `b` (`lineTree`) has as vertices the first-visit
times `t` (`b t ∉ {b 0, …, b (t−1)}`); the parent of `t` is the first visit of `b (t−1)`, and the
edge of `t` is the step `t − 1`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs Classical
open scoped BigOperators

/-- A finite rooted tree on `V ⊆ ℕ` with root `0` and parents of smaller index. -/
structure RTree where
  /-- The vertices -/
  V : Finset ℕ
  /-- The parent map -/
  par : ℕ → ℕ
  zero_mem : 0 ∈ V
  par_mem : ∀ v ∈ V, v ≠ 0 → par v ∈ V
  par_lt : ∀ v ∈ V, v ≠ 0 → par v < v

namespace RTree

variable (T : RTree)

/-- The ancestors-or-self of `v`. -/
def anc (v : ℕ) : Finset ℕ :=
  if h : v ≠ 0 ∧ T.par v < v then insert v (anc (T.par v)) else {v}
termination_by v
decreasing_by exact h.2

theorem anc_eq_insert {v : ℕ} (hv : v ∈ T.V) (h0 : v ≠ 0) :
    T.anc v = insert v (T.anc (T.par v)) := by
  rw [anc]; simp only [ne_eq, h0, not_false_eq_true, T.par_lt v hv h0, and_self, ↓reduceDIte]

theorem anc_zero : T.anc 0 = {0} := by rw [anc]; simp

theorem mem_anc_self (v : ℕ) : v ∈ T.anc v := by
  rw [anc]; split_ifs <;> simp

/-- Strong induction over the vertices. -/
theorem induction_V {P : ℕ → Prop} (h0 : P 0)
    (hs : ∀ v ∈ T.V, v ≠ 0 → P (T.par v) → P v) : ∀ v ∈ T.V, P v := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro hv
    by_cases hv0 : v = 0
    · subst hv0; exact h0
    · exact hs v hv hv0 (ih _ (T.par_lt v hv hv0) (T.par_mem v hv hv0))

theorem anc_subset_V {v : ℕ} (hv : v ∈ T.V) : T.anc v ⊆ T.V := by
  revert hv
  refine T.induction_V (P := fun v => T.anc v ⊆ T.V) ?_ ?_ v
  · rw [anc_zero]; simpa using T.zero_mem
  · intro v hv hv0 ih
    rw [T.anc_eq_insert hv hv0]
    exact Finset.insert_subset hv ih

theorem zero_mem_anc {v : ℕ} (hv : v ∈ T.V) : 0 ∈ T.anc v := by
  revert hv
  refine T.induction_V (P := fun v => 0 ∈ T.anc v) ?_ ?_ v
  · rw [anc_zero]; simp
  · intro v hv hv0 ih
    rw [T.anc_eq_insert hv hv0]
    exact Finset.mem_insert_of_mem ih

theorem le_of_mem_anc {v u : ℕ} (hv : v ∈ T.V) (hu : u ∈ T.anc v) : u ≤ v := by
  revert hv hu
  refine T.induction_V (P := fun v => u ∈ T.anc v → u ≤ v) ?_ ?_ v
  · rw [anc_zero]; simp
  · intro v hv hv0 ih hu
    rw [T.anc_eq_insert hv hv0, Finset.mem_insert] at hu
    rcases hu with rfl | hu
    · exact le_rfl
    · exact (ih hu).trans (T.par_lt v hv hv0).le

theorem par_mem_anc {v : ℕ} (hv : v ∈ T.V) (hv0 : v ≠ 0) : T.par v ∈ T.anc v := by
  rw [T.anc_eq_insert hv hv0]
  exact Finset.mem_insert_of_mem (T.mem_anc_self _)

/-- Transitivity: the ancestors of an ancestor are ancestors. -/
theorem anc_subset_of_mem {v u : ℕ} (hv : v ∈ T.V) (hu : u ∈ T.anc v) : T.anc u ⊆ T.anc v := by
  revert hv hu
  refine T.induction_V (P := fun v => u ∈ T.anc v → T.anc u ⊆ T.anc v) ?_ ?_ v
  · intro hu; rw [anc_zero] at hu; rw [Finset.mem_singleton.1 hu]
  · intro v hv hv0 ih hu
    rw [T.anc_eq_insert hv hv0] at hu ⊢
    rcases Finset.mem_insert.1 hu with rfl | hu
    · rw [T.anc_eq_insert hv hv0]
    · exact (ih hu).trans (Finset.subset_insert _ _)

theorem mem_anc_of_mem_anc {v u w : ℕ} (hv : v ∈ T.V) (hu : u ∈ T.anc v) (hw : w ∈ T.anc u) :
    w ∈ T.anc v := T.anc_subset_of_mem hv hu hw

/-- Ancestors of a vertex are totally ordered by the ancestor relation. -/
theorem anc_total {v u w : ℕ} (hv : v ∈ T.V) (hu : u ∈ T.anc v) (hw : w ∈ T.anc v) :
    u ∈ T.anc w ∨ w ∈ T.anc u := by
  revert hv hu hw
  refine T.induction_V (P := fun v => u ∈ T.anc v → w ∈ T.anc v → u ∈ T.anc w ∨ w ∈ T.anc u)
    ?_ ?_ v
  · intro hu hw
    rw [anc_zero, Finset.mem_singleton] at hu hw
    subst hu; subst hw; exact Or.inl (T.mem_anc_self _)
  · intro v hv hv0 ih hu hw
    rw [T.anc_eq_insert hv hv0, Finset.mem_insert] at hu hw
    rcases hu with rfl | hu
    · right
      rcases hw with rfl | hw
      · exact T.mem_anc_self _
      · rw [T.anc_eq_insert hv hv0]; exact Finset.mem_insert_of_mem hw
    · rcases hw with rfl | hw
      · left; rw [T.anc_eq_insert hv hv0]; exact Finset.mem_insert_of_mem hu
      · exact ih hu hw

theorem anc_antisymm {u v : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V) (h1 : u ∈ T.anc v)
    (h2 : v ∈ T.anc u) : u = v :=
  le_antisymm (T.le_of_mem_anc hv h1) (T.le_of_mem_anc hu h2)

theorem mem_V_of_mem_anc {v u : ℕ} (hv : v ∈ T.V) (hu : u ∈ T.anc v) : u ∈ T.V :=
  T.anc_subset_V hv hu

/-- The depth: the number of proper ancestors. -/
def depth (v : ℕ) : ℕ := (T.anc v).card - 1

theorem card_anc {v : ℕ} : (T.anc v).card = T.depth v + 1 := by
  unfold depth
  have : 0 < (T.anc v).card := Finset.card_pos.2 ⟨v, T.mem_anc_self v⟩
  omega

theorem depth_zero : T.depth 0 = 0 := by simp [depth, anc_zero]

theorem par_not_mem_self {v : ℕ} (hv : v ∈ T.V) (hv0 : v ≠ 0) : v ∉ T.anc (T.par v) := by
  intro h
  have := T.le_of_mem_anc (T.par_mem v hv hv0) h
  have := T.par_lt v hv hv0
  omega

theorem depth_par {v : ℕ} (hv : v ∈ T.V) (hv0 : v ≠ 0) : T.depth v = T.depth (T.par v) + 1 := by
  have h := congrArg Finset.card (T.anc_eq_insert hv hv0)
  rw [Finset.card_insert_of_notMem (T.par_not_mem_self hv hv0), card_anc, card_anc] at h
  omega

/-! ### Paths -/

/-- The edges of the tree path from `u` to `v`, each named by its lower endpoint. -/
def pathE (u v : ℕ) : Finset ℕ := (T.anc u \ T.anc v) ∪ (T.anc v \ T.anc u)

/-- The lowest common ancestor. -/
def lca (u v : ℕ) : ℕ := ((T.anc u ∩ T.anc v) ∪ {0}).max' ⟨0, by simp⟩

/-- The vertices of the tree path from `u` to `v`. -/
def pathV (u v : ℕ) : Finset ℕ := insert (T.lca u v) (T.pathE u v)

theorem pathE_comm (u v : ℕ) : T.pathE u v = T.pathE v u := by
  unfold pathE; rw [Finset.union_comm]

theorem lca_comm (u v : ℕ) : T.lca u v = T.lca v u := by
  unfold lca; simp only [Finset.inter_comm]

theorem pathV_comm (u v : ℕ) : T.pathV u v = T.pathV v u := by
  unfold pathV; rw [pathE_comm, lca_comm]

theorem lca_mem_anc {u v : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V) :
    T.lca u v ∈ T.anc u ∩ T.anc v := by
  have hmem := Finset.max'_mem ((T.anc u ∩ T.anc v) ∪ {0}) ⟨0, by simp⟩
  rcases Finset.mem_union.1 hmem with h | h
  · exact h
  · rw [Finset.mem_singleton] at h
    unfold lca; rw [h]
    exact Finset.mem_inter.2 ⟨T.zero_mem_anc hu, T.zero_mem_anc hv⟩

/-- Every common ancestor is an ancestor of the lca. -/
theorem mem_anc_lca {u v w : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V) (hwu : w ∈ T.anc u)
    (hwv : w ∈ T.anc v) : w ∈ T.anc (T.lca u v) := by
  have hl := T.lca_mem_anc hu hv
  have hle : w ≤ T.lca u v := Finset.le_max' _ w (Finset.mem_union_left _
    (Finset.mem_inter.2 ⟨hwu, hwv⟩))
  rcases T.anc_total hu hwu (Finset.mem_inter.1 hl).1 with h | h
  · exact h
  · have := T.le_of_mem_anc (T.mem_V_of_mem_anc hu hwu) h
    have heq : w = T.lca u v := le_antisymm hle this
    rw [heq]; exact T.mem_anc_self _

theorem anc_inter_eq {u v : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V) :
    T.anc u ∩ T.anc v = T.anc (T.lca u v) := by
  have hl := T.lca_mem_anc hu hv
  ext w
  constructor
  · intro hw
    exact T.mem_anc_lca hu hv (Finset.mem_inter.1 hw).1 (Finset.mem_inter.1 hw).2
  · intro hw
    exact Finset.mem_inter.2 ⟨T.mem_anc_of_mem_anc hu (Finset.mem_inter.1 hl).1 hw,
      T.mem_anc_of_mem_anc hv (Finset.mem_inter.1 hl).2 hw⟩

theorem zero_not_mem_pathE {u v : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V) : 0 ∉ T.pathE u v := by
  unfold pathE
  simp [T.zero_mem_anc hu, T.zero_mem_anc hv]

theorem pathE_subset_V {u v : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V) : T.pathE u v ⊆ T.V := by
  intro w hw
  rcases Finset.mem_union.1 hw with h | h
  · exact T.anc_subset_V hu (Finset.mem_sdiff.1 h).1
  · exact T.anc_subset_V hv (Finset.mem_sdiff.1 h).1

theorem pathV_subset_V {u v : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V) : T.pathV u v ⊆ T.V :=
  Finset.insert_subset (T.anc_subset_V hu (Finset.mem_inter.1 (T.lca_mem_anc hu hv)).1)
    (T.pathE_subset_V hu hv)

theorem pathE_self (u : ℕ) : T.pathE u u = ∅ := by simp [pathE]

theorem mem_pathV_left {u v : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V) : u ∈ T.pathV u v := by
  unfold pathV pathE
  by_cases h : u ∈ T.anc v
  · have : T.lca u v = u := by
      have h1 := T.mem_anc_lca hu hv (T.mem_anc_self u) h
      exact T.anc_antisymm (T.mem_V_of_mem_anc hu (Finset.mem_inter.1
        (T.lca_mem_anc hu hv)).1) hu (Finset.mem_inter.1 (T.lca_mem_anc hu hv)).1 h1
    rw [this]; exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_sdiff.2 ⟨T.mem_anc_self u, h⟩))

theorem mem_pathV_right {u v : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V) : v ∈ T.pathV u v := by
  rw [pathV_comm]; exact T.mem_pathV_left hv hu

/-- The parent of a path edge lies on the path. -/
theorem par_mem_pathV {u v w : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V) (hw : w ∈ T.pathE u v) :
    T.par w ∈ T.pathV u v := by
  have hw0 : w ≠ 0 := fun h => T.zero_not_mem_pathE hu hv (h ▸ hw)
  unfold pathV
  rcases Finset.mem_union.1 hw with h | h
  · obtain ⟨hwu, hwv⟩ := Finset.mem_sdiff.1 h
    have hwV := T.mem_V_of_mem_anc hu hwu
    have hpu : T.par w ∈ T.anc u := T.mem_anc_of_mem_anc hu hwu (T.par_mem_anc hwV hw0)
    by_cases hpv : T.par w ∈ T.anc v
    · -- the parent is a common ancestor below `w`, hence the lca
      have hl := T.mem_anc_lca hu hv hpu hpv
      have hlu := (Finset.mem_inter.1 (T.lca_mem_anc hu hv)).1
      rcases T.anc_total hu hlu hwu with h1 | h1
      · -- `lca` is an ancestor of `w`; `lca ≠ w` since `w ∉ anc v`
        have hlw : T.lca u v ≠ w := fun he =>
          hwv (he ▸ (Finset.mem_inter.1 (T.lca_mem_anc hu hv)).2)
        have : T.lca u v ∈ T.anc (T.par w) := by
          rw [T.anc_eq_insert hwV hw0, Finset.mem_insert] at h1
          rcases h1 with h1 | h1
          · exact absurd h1 hlw
          · exact h1
        rw [T.anc_antisymm (T.mem_V_of_mem_anc hu hpu)
          (T.mem_V_of_mem_anc hu hlu) hl this]
        exact Finset.mem_insert_self _ _
      · exact absurd (T.mem_anc_of_mem_anc hv (Finset.mem_inter.1
          (T.lca_mem_anc hu hv)).2 h1) hwv
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hpu, hpv⟩))
  · obtain ⟨hwv, hwu⟩ := Finset.mem_sdiff.1 h
    have hwV := T.mem_V_of_mem_anc hv hwv
    have hpv : T.par w ∈ T.anc v := T.mem_anc_of_mem_anc hv hwv (T.par_mem_anc hwV hw0)
    by_cases hpu : T.par w ∈ T.anc u
    · have hl := T.mem_anc_lca hu hv hpu hpv
      have hlv := (Finset.mem_inter.1 (T.lca_mem_anc hu hv)).2
      rcases T.anc_total hv hlv hwv with h1 | h1
      · have hlw : T.lca u v ≠ w := fun he =>
          hwu (he ▸ (Finset.mem_inter.1 (T.lca_mem_anc hu hv)).1)
        have : T.lca u v ∈ T.anc (T.par w) := by
          rw [T.anc_eq_insert hwV hw0, Finset.mem_insert] at h1
          rcases h1 with h1 | h1
          · exact absurd h1 hlw
          · exact h1
        rw [T.anc_antisymm (T.mem_V_of_mem_anc hv hpv)
          (T.mem_V_of_mem_anc hv hlv) hl this]
        exact Finset.mem_insert_self _ _
      · exact absurd (T.mem_anc_of_mem_anc hu (Finset.mem_inter.1
          (T.lca_mem_anc hu hv)).1 h1) hwu
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hpv, hpu⟩))

/-! ### Offsets along paths -/

/-- The offset of `v` obtained by summing the edge increments `δ` along its ancestors. -/
def pos (δ : ℕ → ℤ) (v : ℕ) : ℤ := ∑ w ∈ (T.anc v).erase 0, δ w

/-- `b(v) − b(u) = ∑_{w ∈ anc v ∖ anc u} δ_w − ∑_{w ∈ anc u ∖ anc v} δ_w`. -/
theorem pos_sub_pos (δ : ℕ → ℤ) {u v : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V) :
    T.pos δ v - T.pos δ u =
      ∑ w ∈ T.anc v \ T.anc u, δ w - ∑ w ∈ T.anc u \ T.anc v, δ w := by
  unfold pos
  have h0u := T.zero_mem_anc hu
  have h0v := T.zero_mem_anc hv
  have hsplit : ∀ X Y : Finset ℕ, 0 ∈ X → 0 ∈ Y →
      ∑ w ∈ X.erase 0, δ w = ∑ w ∈ (X ∩ Y).erase 0, δ w + ∑ w ∈ X \ Y, δ w := by
    intro X Y hX hY
    have hdisj : Disjoint ((X ∩ Y).erase 0) (X \ Y) := by
      rw [Finset.disjoint_left]
      intro w hw hw'
      exact (Finset.mem_sdiff.1 hw').2 (Finset.mem_inter.1 (Finset.mem_of_mem_erase hw)).2
    rw [← Finset.sum_union hdisj]
    congr 1
    ext w
    simp only [Finset.mem_erase, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨hw0, hwX⟩
      by_cases hwY : w ∈ Y
      · exact Or.inl ⟨hw0, hwX, hwY⟩
      · exact Or.inr ⟨hwX, hwY⟩
    · rintro (⟨hw0, hwX, -⟩ | ⟨hwX, hwY⟩)
      · exact ⟨hw0, hwX⟩
      · exact ⟨fun h => hwY (h ▸ hY), hwX⟩
  rw [hsplit (T.anc v) (T.anc u) h0v h0u, hsplit (T.anc u) (T.anc v) h0u h0v,
    Finset.inter_comm]
  ring

theorem pos_zero (δ : ℕ → ℤ) : T.pos δ 0 = 0 := by simp [pos, anc_zero]

theorem pos_par (δ : ℕ → ℤ) {v : ℕ} (hv : v ∈ T.V) (hv0 : v ≠ 0) :
    T.pos δ v = T.pos δ (T.par v) + δ v := by
  unfold pos
  rw [T.anc_eq_insert hv hv0, Finset.erase_insert_of_ne hv0, Finset.sum_insert
    (fun h => T.par_not_mem_self hv hv0 (Finset.mem_of_mem_erase h))]
  ring

end RTree

/-! ### The first-visit tree of a line -/

/-- The first visit of the offset `b j`. -/
def firstVisit (b : ℕ → ℤ) (j : ℕ) : ℕ := Nat.find (⟨j, rfl⟩ : ∃ t, b t = b j)

theorem firstVisit_spec (b : ℕ → ℤ) (j : ℕ) : b (firstVisit b j) = b j :=
  Nat.find_spec (⟨j, rfl⟩ : ∃ t, b t = b j)

theorem firstVisit_le (b : ℕ → ℤ) (j : ℕ) : firstVisit b j ≤ j :=
  Nat.find_min' _ rfl

theorem firstVisit_min (b : ℕ → ℤ) {j t : ℕ} (ht : b t = b j) : firstVisit b j ≤ t :=
  Nat.find_min' _ ht

theorem firstVisit_firstVisit (b : ℕ → ℤ) (j : ℕ) :
    firstVisit b (firstVisit b j) = firstVisit b j := by
  apply le_antisymm (firstVisit_le b _)
  exact firstVisit_min b (j := j) (t := firstVisit b (firstVisit b j))
    (by rw [firstVisit_spec b (firstVisit b j), firstVisit_spec b j])

theorem firstVisit_eq_iff (b : ℕ → ℤ) (j j' : ℕ) :
    firstVisit b j = firstVisit b j' ↔ b j = b j' := by
  constructor
  · intro h; rw [← firstVisit_spec b j, h, firstVisit_spec b j']
  · intro h; unfold firstVisit; simp_rw [h]

/-- The first-visit tree of a line of length `n` with offsets `b`. -/
def lineTree (n : ℕ) (b : ℕ → ℤ) : RTree where
  V := (Finset.range (n + 1)).filter fun t => firstVisit b t = t
  par := fun t => firstVisit b (t - 1)
  zero_mem := by
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, le_antisymm (firstVisit_le b 0) (Nat.zero_le _)⟩
  par_mem := by
    intro v hv _
    simp only [Finset.mem_filter, Finset.mem_range] at hv ⊢
    exact ⟨by have := firstVisit_le b (v - 1); omega, firstVisit_firstVisit b _⟩
  par_lt := by
    intro v _ hv0
    have := firstVisit_le b (v - 1)
    omega

theorem mem_lineTree_V {n : ℕ} {b : ℕ → ℤ} {t : ℕ} :
    t ∈ (lineTree n b).V ↔ t ≤ n ∧ firstVisit b t = t := by
  simp only [lineTree, Finset.mem_filter, Finset.mem_range]
  omega

theorem lineTree_par (n : ℕ) (b : ℕ → ℤ) (t : ℕ) :
    (lineTree n b).par t = firstVisit b (t - 1) := rfl

/-- Distinct vertices of the first-visit tree have distinct offsets. -/
theorem lineTree_inj {n : ℕ} {b : ℕ → ℤ} {u v : ℕ} (hu : u ∈ (lineTree n b).V)
    (hv : v ∈ (lineTree n b).V) (h : b u = b v) : u = v := by
  rw [mem_lineTree_V] at hu hv
  rw [← hu.2, ← hv.2]
  exact (firstVisit_eq_iff b u v).2 h

/-- The offsets of the first-visit tree telescope along tree edges:
`b(v) = ∑_{w ∈ anc v, w ≠ 0} (b(w) − b(w − 1))` when `b 0 = 0`. -/
theorem lineTree_pos {n : ℕ} {b : ℕ → ℤ} (hb0 : b 0 = 0) {v : ℕ}
    (hv : v ∈ (lineTree n b).V) :
    (lineTree n b).pos (fun w => b w - b (w - 1)) v = b v := by
  revert hv
  refine (lineTree n b).induction_V (P := fun v => (lineTree n b).pos
    (fun w => b w - b (w - 1)) v = b v) ?_ ?_ v
  · rw [RTree.pos_zero, hb0]
  · intro v hv hv0 ih
    rw [RTree.pos_par _ _ hv hv0, ih, lineTree_par, firstVisit_spec b (v - 1)]
    ring

end

end GelfondSarnak.Morphic
