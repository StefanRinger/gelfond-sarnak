import GelfondSarnak.Morphic.OAIPathSeq
import GelfondSarnak.Morphic.OAIOrderComb
import GelfondSarnak.Morphic.OAIIntervals

/-!
# Rerooting two blocks (OAI Lemma 14.4)

OAI Lemma 14.4 ("rerooting two blocks"). Let `B₁, B₂` be path-convex blocks of a rooted tree, `I`
a set of primes, and for `p ∈ I` let `A₁ p ⊆ B₁`, `A₂ p ⊆ B₂` be nonempty path-convex active sets
whose internal edges are exactly the edges of the block whose label contains `p`. If every edge
label has at most `J` primes and `|I| > k⁸`, then there are roots `c_j ∈ B_j`, a subfamily
`I' ⊆ I` with `(2J + 1)|I'| ≥ k + 1`, representatives `x_j p ∈ A_j p` and an order `ord` on `I'`
such that no edge on the path from `c_j` to `x_j p` carries `p`, and every prime of `I'` carried
by such an edge comes before `p`.

Tree toolkit (namespace `RTree`):
* `dist` (number of path edges), `dist_triangle`, `mem_pathV_of_dist_add` (a vertex lies on the
  path from `a` to `b` once the distances add up);
* `exists_median` (three vertices have a common point on their three paths);
* `mem_pathV_of_isNearest` (projection onto a path-convex set: the point of `A` nearest to `r`
  lies on the path from `r` to every point of `A`);
* path sequences: `dist_pathSeq` (`d(pathSeq i, pathSeq j) = j − i`), `eq_pathSeq_dist` (every
  path vertex is the sequence vertex at its distance), `pathChild_spec` (the endpoints of each step
  edge).

Main argument: take nearest representatives to arbitrary roots. The relation "`x q` lies strictly
between the root and `x p`" (`below`) is a strict partial order in each block, and an edge on the
path to `x p` carrying `q` puts `q` below `p` (`below_of_isNearest`). Mirsky's theorem (twice) and
Erdős–Szekeres reduce to an antichain in one block, or to chains in both blocks on which the two
depth orders agree or are reversed. In the reversed case the second block is rerooted at the
deepest representative (`reroot_block`): the active sets become intervals of one path, each point
lies in at most `2J + 1` of them, and a disjoint subfamily is extracted.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs Classical
open scoped BigOperators

namespace RTree

variable (T : RTree)

/-! ### Distances -/

/-- Tree distance: the number of edges on the path. -/
def dist (u v : ℕ) : ℕ := (T.pathE u v).card

theorem dist_comm (u v : ℕ) : T.dist u v = T.dist v u := by
  unfold dist; rw [pathE_comm]

theorem dist_self (u : ℕ) : T.dist u u = 0 := by
  simp [dist, pathE_self]

theorem dist_triangle (u v w : ℕ) : T.dist u w ≤ T.dist u v + T.dist v w :=
  (Finset.card_le_card (T.pathE_subset_union u v w)).trans (Finset.card_union_le _ _)

theorem dist_eq_zero_iff {u v : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V) : T.dist u v = 0 ↔ u = v := by
  unfold dist; rw [Finset.card_eq_zero, T.pathE_eq_empty_iff hu hv]

theorem dist_add_of_mem_pathV {u v w : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V) (hw : w ∈ T.pathV u v) :
    T.dist u w + T.dist w v = T.dist u v :=
  T.card_pathE_add hu hv hw

theorem dist_lt_of_mem_pathV {u v w : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V) (hw : w ∈ T.pathV u v)
    (hwv : w ≠ v) : T.dist u w < T.dist u v :=
  T.card_pathE_lt hu hv hw hwv

/-- A vertex lies on the path from `a` to `b` as soon as the distances add up. -/
theorem mem_pathV_of_dist_add {a b w : ℕ} (ha : a ∈ T.V) (hb : b ∈ T.V) (hw : w ∈ T.V)
    (h : T.dist a w + T.dist w b = T.dist a b) : w ∈ T.pathV a b := by
  have hZ : T.pathE a b ⊆ T.pathE a w ∪ T.pathE w b := T.pathE_subset_union a w b
  have hdisj : Disjoint (T.pathE a b) (T.pathE a w ∩ T.pathE w b) := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    rw [Finset.mem_inter] at hy'
    have h1 := T.mem_pathE.1 hy'.1
    have h2 := T.mem_pathE.1 hy'.2
    have h3 := T.mem_pathE.1 hy
    tauto
  have h1 : (T.pathE a b).card + (T.pathE a w ∩ T.pathE w b).card ≤
      (T.pathE a w ∪ T.pathE w b).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset hZ Finset.inter_subset_union)
  have h2 := Finset.card_union_add_card_inter (T.pathE a w) (T.pathE w b)
  have h3 : (T.pathE a w ∩ T.pathE w b).card = 0 := by
    unfold dist at h; omega
  rw [Finset.card_eq_zero] at h3
  have key : ∀ y, y ∈ T.pathE a w → y ∈ T.pathE w b → False := by
    intro y hy1 hy2
    have : y ∈ T.pathE a w ∩ T.pathE w b := Finset.mem_inter.2 ⟨hy1, hy2⟩
    rw [h3] at this
    exact Finset.notMem_empty _ this
  rw [T.mem_pathV_iff ha hb]
  refine ⟨hw, ?_, ?_⟩
  · intro y hy
    rw [Finset.mem_inter] at hy
    by_contra hyw
    exact key y (T.mem_pathE.2 (by tauto)) (T.mem_pathE.2 (by tauto))
  · intro y hy
    rw [Finset.mem_union]
    by_contra hy'
    push Not at hy'
    exact key y (T.mem_pathE.2 (by tauto)) (T.mem_pathE.2 (by tauto))

/-- The single edge between a vertex and its parent. -/
theorem pathE_par {w : ℕ} (hw : w ∈ T.V) (hw0 : w ≠ 0) : T.pathE w (T.par w) = {w} := by
  have hn := T.par_not_mem_self hw hw0
  ext y
  rw [T.mem_pathE, Finset.mem_singleton, T.anc_eq_insert hw hw0, Finset.mem_insert]
  constructor
  · intro h
    by_contra hne
    tauto
  · rintro rfl
    tauto

/-! ### Medians and projections -/

/-- Any three vertices have a common point on the three paths between them. -/
theorem exists_median {a b c : ℕ} (ha : a ∈ T.V) (hb : b ∈ T.V) (hc : c ∈ T.V) :
    ∃ m, m ∈ T.pathV a b ∧ m ∈ T.pathV b c ∧ m ∈ T.pathV a c := by
  have key : ∃ l ∈ T.V, (T.anc l = T.anc a ∩ T.anc b ∨ T.anc l = T.anc b ∩ T.anc c ∨
      T.anc l = T.anc a ∩ T.anc c) ∧ T.anc a ∩ T.anc b ⊆ T.anc l ∧
      T.anc b ∩ T.anc c ⊆ T.anc l ∧ T.anc a ∩ T.anc c ⊆ T.anc l := by
    have h1 := Finset.mem_inter.1 (T.lca_mem_anc ha hb)
    have h2 := Finset.mem_inter.1 (T.lca_mem_anc hb hc)
    have h3 := Finset.mem_inter.1 (T.lca_mem_anc ha hc)
    have v1 := T.mem_V_of_mem_anc ha h1.1
    have v2 := T.mem_V_of_mem_anc hb h2.1
    have v3 := T.mem_V_of_mem_anc ha h3.1
    rw [T.anc_inter_eq ha hb, T.anc_inter_eq hb hc, T.anc_inter_eq ha hc]
    rcases T.anc_total hb h1.2 h2.1 with h12 | h12
    · have s12 := T.anc_subset_of_mem v2 h12
      rcases T.anc_total hc h2.2 h3.2 with h23 | h23
      · have s23 := T.anc_subset_of_mem v3 h23
        exact ⟨_, v3, Or.inr (Or.inr rfl), s12.trans s23, s23, Finset.Subset.refl _⟩
      · have s32 := T.anc_subset_of_mem v2 h23
        exact ⟨_, v2, Or.inr (Or.inl rfl), s12, Finset.Subset.refl _, s32⟩
    · have s21 := T.anc_subset_of_mem v1 h12
      rcases T.anc_total ha h1.1 h3.1 with h13 | h13
      · have s13 := T.anc_subset_of_mem v3 h13
        exact ⟨_, v3, Or.inr (Or.inr rfl), s13, s21.trans s13, Finset.Subset.refl _⟩
      · have s31 := T.anc_subset_of_mem v1 h13
        exact ⟨_, v1, Or.inl rfl, Finset.Subset.refl _, s21, s31⟩
  obtain ⟨l, hl, hor, s1, s2, s3⟩ := key
  refine ⟨l, ?_, ?_, ?_⟩
  · rw [T.mem_pathV_iff ha hb]
    refine ⟨hl, s1, ?_⟩
    rcases hor with h | h | h <;> rw [h] <;> intro y hy <;>
      simp only [Finset.mem_inter, Finset.mem_union] at hy ⊢ <;> tauto
  · rw [T.mem_pathV_iff hb hc]
    refine ⟨hl, s2, ?_⟩
    rcases hor with h | h | h <;> rw [h] <;> intro y hy <;>
      simp only [Finset.mem_inter, Finset.mem_union] at hy ⊢ <;> tauto
  · rw [T.mem_pathV_iff ha hc]
    refine ⟨hl, s3, ?_⟩
    rcases hor with h | h | h <;> rw [h] <;> intro y hy <;>
      simp only [Finset.mem_inter, Finset.mem_union] at hy ⊢ <;> tauto

/-- `x` is a point of `A` nearest to `r`. -/
def IsNearest (r : ℕ) (A : Finset ℕ) (x : ℕ) : Prop :=
  x ∈ A ∧ ∀ a ∈ A, T.dist r x ≤ T.dist r a

theorem exists_isNearest (r : ℕ) {A : Finset ℕ} (hA : A.Nonempty) : ∃ x, T.IsNearest r A x := by
  obtain ⟨x, hx, hmin⟩ := A.exists_min_image (T.dist r) hA
  exact ⟨x, hx, hmin⟩

theorem exists_isNearest_fun (r : ℕ) {I : Finset ℕ} {A : ℕ → Finset ℕ}
    (hA : ∀ p ∈ I, (A p).Nonempty) : ∃ x : ℕ → ℕ, ∀ p ∈ I, T.IsNearest r (A p) (x p) := by
  have h : ∀ p, ∃ y, p ∈ I → T.IsNearest r (A p) y := by
    intro p
    by_cases hp : p ∈ I
    · obtain ⟨y, hy⟩ := T.exists_isNearest r (hA p hp)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose x hx using h
  exact ⟨x, hx⟩

/-- Projection onto a path-convex set: the point of `A` nearest to `r` lies on the path from `r`
to every point of `A`. -/
theorem mem_pathV_of_isNearest {r : ℕ} {A : Finset ℕ} {x a : ℕ} (hr : r ∈ T.V) (hAV : A ⊆ T.V)
    (hAc : ∀ u ∈ A, ∀ v ∈ A, T.pathV u v ⊆ A) (hx : T.IsNearest r A x) (ha : a ∈ A) :
    x ∈ T.pathV r a := by
  have hxV := hAV hx.1
  obtain ⟨m, hm1, hm2, hm3⟩ := T.exists_median hr hxV (hAV ha)
  have hmA : m ∈ A := hAc x hx.1 a ha hm2
  by_cases hmx : m = x
  · rw [← hmx]; exact hm3
  · have h1 := T.dist_lt_of_mem_pathV hr hxV hm1 hmx
    have h2 := hx.2 m hmA
    omega

/-- No edge on the path from `r` to a nearest point of `A` has both endpoints in `A`. -/
theorem not_both_of_isNearest {r : ℕ} {A : Finset ℕ} {x e : ℕ} (hr : r ∈ T.V) (hAV : A ⊆ T.V)
    (hx : T.IsNearest r A x) (he : e ∈ T.pathE r x) : ¬ (e ∈ A ∧ T.par e ∈ A) := by
  rintro ⟨heA, hpA⟩
  have hxV := hAV hx.1
  have he0 : e ≠ 0 := fun h => T.zero_not_mem_pathE hr hxV (h ▸ he)
  have heV := T.pathE_subset_V hr hxV he
  have hlt := T.par_lt e heV he0
  have key : ∀ w ∈ A, w ∈ T.pathV r x → w = x := by
    intro w hw hwp
    by_contra hne
    have h1 := T.dist_lt_of_mem_pathV hr hxV hwp hne
    have h2 := hx.2 w hw
    omega
  have h1 := key e heA (Finset.mem_insert_of_mem he)
  have h2 := key _ hpA (T.par_mem_pathV hr hxV he)
  omega

/-- If an edge on the path from `r` to `x` has both endpoints in a path-convex set `A`, then the
point of `A` nearest to `r` lies strictly between `r` and `x`. -/
theorem below_of_isNearest {r x : ℕ} {A : Finset ℕ} {x' e : ℕ} (hr : r ∈ T.V) (hx : x ∈ T.V)
    (hAV : A ⊆ T.V) (hAc : ∀ u ∈ A, ∀ v ∈ A, T.pathV u v ⊆ A) (hx' : T.IsNearest r A x')
    (he : e ∈ T.pathE r x) (heA : e ∈ A) (hpA : T.par e ∈ A) :
    x' ∈ T.pathV r x ∧ T.dist r x' < T.dist r x := by
  have he0 : e ≠ 0 := fun h => T.zero_not_mem_pathE hr hx (h ▸ he)
  have heV := T.pathE_subset_V hr hx he
  have hlt := T.par_lt e heV he0
  obtain ⟨w, hwA, hwp, hwx⟩ : ∃ w ∈ A, w ∈ T.pathV r x ∧ w ≠ x := by
    by_cases h : e = x
    · exact ⟨T.par e, hpA, T.par_mem_pathV hr hx he, by omega⟩
    · exact ⟨e, heA, Finset.mem_insert_of_mem he, h⟩
  have hwV := T.pathV_subset_V hr hx hwp
  have h1 := T.mem_pathV_of_isNearest hr hAV hAc hx' hwA
  refine ⟨T.pathV_subset_of_mem hr hx hwp h1, ?_⟩
  have h2 := T.dist_add_of_mem_pathV hr hwV h1
  have h3 := T.dist_lt_of_mem_pathV hr hx hwp hwx
  omega

/-! ### Path sequences and distances -/

theorem dist_pathSeq_succ {u v i : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V)
    (hi : i < T.dist u v) : T.dist (T.pathSeq u v i) (T.pathSeq u v (i + 1)) = 1 := by
  rcases T.pathSeq_step hu hv hi with ⟨-, h0, hpar⟩ | ⟨-, h0, hpar⟩
  · rw [hpar]
    show (T.pathE _ _).card = 1
    rw [T.pathE_par (T.pathSeq_mem_V hu hv hi.le) h0, Finset.card_singleton]
  · rw [hpar]
    show (T.pathE _ _).card = 1
    rw [pathE_comm, T.pathE_par (T.pathSeq_mem_V hu hv hi) h0, Finset.card_singleton]

theorem dist_pathSeq_le {u v i j : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V) (hij : i ≤ j)
    (hj : j ≤ T.dist u v) : T.dist (T.pathSeq u v i) (T.pathSeq u v j) ≤ j - i := by
  revert hj
  induction j, hij using Nat.le_induction with
  | base => intro _; rw [dist_self]; omega
  | succ j hij ih =>
    intro hj
    have h0 := T.dist_triangle (T.pathSeq u v i) (T.pathSeq u v j) (T.pathSeq u v (j + 1))
    have h1 := ih (by omega)
    have h2 := T.dist_pathSeq_succ hu hv (i := j) (by omega)
    omega

/-- `d(pathSeq i, pathSeq j) = j − i`. -/
theorem dist_pathSeq {u v i j : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V) (hij : i ≤ j)
    (hj : j ≤ T.dist u v) : T.dist (T.pathSeq u v i) (T.pathSeq u v j) = j - i := by
  have hm : T.dist (T.pathSeq u v 0) (T.pathSeq u v (T.dist u v)) = T.dist u v := by
    rw [T.pathSeq_zero]
    show T.dist u (T.pathSeq u v (T.pathE u v).card) = T.dist u v
    rw [T.pathSeq_card hu hv]
  have h1 := T.dist_triangle (T.pathSeq u v 0) (T.pathSeq u v i) (T.pathSeq u v (T.dist u v))
  have h2 := T.dist_triangle (T.pathSeq u v i) (T.pathSeq u v j) (T.pathSeq u v (T.dist u v))
  have h3 := T.dist_pathSeq_le hu hv (Nat.zero_le i) (hij.trans hj)
  have h4 := T.dist_pathSeq_le hu hv hij hj
  have h5 := T.dist_pathSeq_le hu hv hj le_rfl
  omega

theorem card_pathV {u v : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V) :
    (T.pathV u v).card = T.dist u v + 1 := by
  unfold pathV
  rw [Finset.card_insert_of_notMem]
  · rfl
  intro h
  have hl := Finset.mem_inter.1 (T.lca_mem_anc hu hv)
  rw [T.mem_pathE] at h
  exact (h.1 hl.1) hl.2

/-- Every vertex of the path from `u` to `v` is the sequence vertex at its distance from `u`. -/
theorem eq_pathSeq_dist {u v w : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V) (hw : w ∈ T.pathV u v) :
    T.dist u w ≤ T.dist u v ∧ T.pathSeq u v (T.dist u w) = w := by
  have himg : (Finset.range (T.dist u v + 1)).image (T.pathSeq u v) = T.pathV u v := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
      rw [Finset.mem_range] at hi
      exact T.pathSeq_mem_pathV hu hv (by unfold dist at hi; omega)
    · rw [T.card_pathV hu hv, Finset.card_image_of_injOn, Finset.card_range]
      intro i hi j hj hij
      simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      exact T.pathSeq_injOn hu hv (by unfold dist at hi; omega) (by unfold dist at hj; omega) hij
  rw [← himg] at hw
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hw
  rw [Finset.mem_range] at hi
  have h := T.dist_pathSeq hu hv (Nat.zero_le i) (by omega)
  rw [T.pathSeq_zero] at h
  rw [h]
  exact ⟨by omega, rfl⟩

/-- Betweenness along a path sequence. -/
theorem pathSeq_mem_pathV_pathSeq {u v i j k : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V) (hij : i ≤ j)
    (hjk : j ≤ k) (hk : k ≤ T.dist u v) :
    T.pathSeq u v j ∈ T.pathV (T.pathSeq u v i) (T.pathSeq u v k) := by
  apply T.mem_pathV_of_dist_add (T.pathSeq_mem_V hu hv (by unfold dist at hk; omega))
    (T.pathSeq_mem_V hu hv hk) (T.pathSeq_mem_V hu hv (by unfold dist at hk; omega))
  rw [T.dist_pathSeq hu hv hij (by omega), T.dist_pathSeq hu hv hjk hk,
    T.dist_pathSeq hu hv (hij.trans hjk) hk]
  omega

/-- The step edge `pathChild i` joins `pathSeq i` and `pathSeq (i + 1)`. -/
theorem pathChild_spec {u v i : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V) (hi : i < T.dist u v) :
    T.pathChild u v i ≠ 0 ∧
      ((T.pathChild u v i = T.pathSeq u v i ∧ T.par (T.pathChild u v i) = T.pathSeq u v (i + 1)) ∨
        (T.pathChild u v i = T.pathSeq u v (i + 1) ∧
          T.par (T.pathChild u v i) = T.pathSeq u v i)) := by
  rcases T.pathSeq_step hu hv hi with ⟨hia, h0, hpar⟩ | ⟨hia, h0, hpar⟩
  · have hc : T.pathChild u v i = T.pathSeq u v i := by
      unfold pathChild; rw [ite_eq_left hia]
    rw [hc]
    exact ⟨h0, Or.inl ⟨rfl, hpar.symm⟩⟩
  · have hc : T.pathChild u v i = T.pathSeq u v (i + 1) := by
      unfold pathChild; rw [ite_eq_right (by omega)]
    rw [hc]
    exact ⟨h0, Or.inr ⟨rfl, hpar.symm⟩⟩

/-! ### One block -/

/-- The hypotheses of OAI Lemma 14.4 for one block `B`: path-convex, with nonempty path-convex
active sets `A p ⊆ B` (`p ∈ I`) whose internal edges are exactly the edges of `B` carrying `p`. -/
structure IsBlockSys (edgeP : ℕ → Finset ℕ) (I B : Finset ℕ) (A : ℕ → Finset ℕ) : Prop where
  sub : B ⊆ T.V
  conv : ∀ u ∈ B, ∀ v ∈ B, T.pathV u v ⊆ B
  act : ∀ p ∈ I, A p ⊆ B
  ne : ∀ p ∈ I, (A p).Nonempty
  actConv : ∀ p ∈ I, ∀ u ∈ A p, ∀ v ∈ A p, T.pathV u v ⊆ A p
  edge : ∀ p ∈ I, ∀ c ∈ B, c ≠ 0 → T.par c ∈ B → (c ∈ A p ∧ T.par c ∈ A p ↔ p ∈ edgeP c)

/-- The conclusion of OAI Lemma 14.4 for one block, with root `r` and representatives `x`. -/
def Good (edgeP : ℕ → Finset ℕ) (A : ℕ → Finset ℕ) (r : ℕ) (x : ℕ → ℕ) (I' : Finset ℕ)
    (ord : ℕ → ℕ) : Prop :=
  ∀ p ∈ I', x p ∈ A p ∧ ∀ e ∈ T.pathE r (x p), p ∉ edgeP e ∧ ∀ q ∈ I', q ∈ edgeP e → ord q < ord p

/-- `below r x q p`: the representative `x q` lies strictly between the root `r` and `x p`. -/
def below (r : ℕ) (x : ℕ → ℕ) (q p : ℕ) : Prop :=
  x p ∈ T.V ∧ x q ∈ T.pathV r (x p) ∧ T.dist r (x q) < T.dist r (x p)

theorem below_irrefl (r : ℕ) (x : ℕ → ℕ) (p : ℕ) : ¬ T.below r x p p :=
  fun h => lt_irrefl _ h.2.2

theorem below_trans {r : ℕ} (hr : r ∈ T.V) (x : ℕ → ℕ) (p q s : ℕ) (h1 : T.below r x p q)
    (h2 : T.below r x q s) : T.below r x p s :=
  ⟨h2.1, T.pathV_subset_of_mem hr h2.1 h2.2.1 h1.2.1, h1.2.2.trans h2.2.2⟩

theorem injOn_of_chain {r : ℕ} {x : ℕ → ℕ} {s : Finset ℕ}
    (hchain : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → T.below r x p q ∨ T.below r x q p) :
    Set.InjOn (fun p => T.dist r (x p)) s := by
  intro p hp q hq h
  by_contra hne
  simp only at h
  rcases hchain p hp q hq hne with h' | h'
  · have := h'.2.2; omega
  · have := h'.2.2; omega

/-- With nearest representatives, the block conclusion holds as soon as `ord` decreases along
`below`. -/
theorem good_of_isNearest {edgeP : ℕ → Finset ℕ} {I B : Finset ℕ} {A : ℕ → Finset ℕ}
    (hS : T.IsBlockSys edgeP I B A) {r : ℕ} (hr : r ∈ B) {x : ℕ → ℕ}
    (hx : ∀ p ∈ I, T.IsNearest r (A p) (x p)) {I' : Finset ℕ} (hI' : I' ⊆ I) {ord : ℕ → ℕ}
    (hord : ∀ p ∈ I', ∀ q ∈ I', T.below r x q p → ord q < ord p) :
    T.Good edgeP A r x I' ord := by
  intro p hp
  have hpI := hI' hp
  have hxp := hx p hpI
  have hAV : A p ⊆ T.V := (hS.act p hpI).trans hS.sub
  have hrV := hS.sub hr
  have hxB := hS.act p hpI hxp.1
  have hxV := hS.sub hxB
  refine ⟨hxp.1, fun e he => ?_⟩
  have he0 : e ≠ 0 := fun h => T.zero_not_mem_pathE hrV hxV (h ▸ he)
  have hpath := hS.conv r hr (x p) hxB
  have heB : e ∈ B := hpath (Finset.mem_insert_of_mem he)
  have hpB : T.par e ∈ B := hpath (T.par_mem_pathV hrV hxV he)
  refine ⟨fun hpe => T.not_both_of_isNearest hrV hAV hxp he
    ((hS.edge p hpI e heB he0 hpB).2 hpe), fun q hq hqe => ?_⟩
  have hqI := hI' hq
  have hboth := (hS.edge q hqI e heB he0 hpB).2 hqe
  obtain ⟨h1, h2⟩ := T.below_of_isNearest hrV hxV ((hS.act q hqI).trans hS.sub)
    (hS.actConv q hqI) (hx q hqI) he hboth.1 hboth.2
  exact hord p hp q hq ⟨hxV, h1, h2⟩

/-- Rerooting one block (the reversed case of OAI Lemma 14.4). Let `t ⊆ I` be a chain for
`below`, and let `ord` decrease when the distance to the root increases. Rerooting at the deepest
representative and passing to a subfamily of at least a `1/(2J + 1)` fraction of `t` gives the
block conclusion for `ord`. -/
theorem reroot_block (J : ℕ) {edgeP : ℕ → Finset ℕ} (hJ : ∀ c, (edgeP c).card ≤ J)
    {I B : Finset ℕ} {A : ℕ → Finset ℕ} (hS : T.IsBlockSys edgeP I B A) {c : ℕ} (hc : c ∈ B)
    {x : ℕ → ℕ} (hx : ∀ p ∈ I, T.IsNearest c (A p) (x p)) {t : Finset ℕ} (ht : t ⊆ I)
    (htne : t.Nonempty) (hchain : ∀ p ∈ t, ∀ q ∈ t, p ≠ q → T.below c x p q ∨ T.below c x q p)
    {ord : ℕ → ℕ} (hord : ∀ p ∈ t, ∀ q ∈ t, T.dist c (x p) < T.dist c (x q) → ord q < ord p) :
    ∃ c' ∈ B, ∃ I' ⊆ t, ∃ y : ℕ → ℕ, t.card ≤ (2 * J + 1) * I'.card ∧
      T.Good edgeP A c' y I' ord := by
  have hcV := hS.sub hc
  obtain ⟨z, hzt, hzmax⟩ := t.exists_max_image (fun p => T.dist c (x p)) htne
  have hzI := ht hzt
  have hvB : x z ∈ B := hS.act z hzI (hx z hzI).1
  have hvV := hS.sub hvB
  -- every representative lies on the path from `c` to `x z`
  have hxS : ∀ p ∈ t, x p ∈ T.pathV c (x z) := by
    intro p hp
    by_cases hpz : p = z
    · rw [hpz]; exact T.mem_pathV_right hcV hvV
    · rcases hchain p hp z hzt hpz with h | h
      · exact h.2.1
      · have h1 := hzmax p hp
        have h2 := h.2.2
        omega
  -- the new representatives: nearest points to `x z`
  obtain ⟨y, hy⟩ := T.exists_isNearest_fun (x z) hS.ne
  have hfact : ∀ p ∈ t, x p ∈ A p ∧ y p ∈ A p ∧ y p ∈ T.pathV c (x z) ∧
      x p ∈ T.pathV c (y p) := by
    intro p hp
    have hpI := ht hp
    have hAV : A p ⊆ T.V := (hS.act p hpI).trans hS.sub
    have hxA := (hx p hpI).1
    have hyA := (hy p hpI).1
    have h1 : y p ∈ T.pathV (x z) (x p) :=
      T.mem_pathV_of_isNearest hvV hAV (hS.actConv p hpI) (hy p hpI) hxA
    have h2 : y p ∈ T.pathV c (x z) := by
      rw [T.pathV_comm c (x z)]
      refine T.pathV_subset_of_mem hvV hcV ?_ h1
      rw [T.pathV_comm (x z) c]
      exact hxS p hp
    exact ⟨hxA, hyA, h2, T.mem_pathV_of_isNearest hcV hAV (hS.actConv p hpI) (hx p hpI) hyA⟩
  -- the interval of `p` along the path is `[d(c, x p), d(c, y p)]`
  have hle : ∀ p ∈ t, T.dist c (x p) ≤ T.dist c (y p) := by
    intro p hp
    obtain ⟨hxA, hyA, hyS, hxy⟩ := hfact p hp
    have hyV := T.pathV_subset_V hcV hvV hyS
    have := T.dist_add_of_mem_pathV hcV hyV hxy
    omega
  -- at most `2J + 1` intervals contain a given point
  have hcover : ∀ pos : ℕ,
      (t.filter fun p => T.dist c (x p) ≤ pos ∧ pos ≤ T.dist c (y p)).card ≤ 2 * J + 1 := by
    intro pos
    have hsub : (t.filter fun p => T.dist c (x p) ≤ pos ∧ pos ≤ T.dist c (y p)) ⊆
        (edgeP (T.pathChild c (x z) (pos - 1)) ∪ edgeP (T.pathChild c (x z) pos)) ∪
          t.filter (fun p => T.dist c (x p) = pos) := by
      intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨hpt, hlo, hhi⟩ := hp
      have hpI := ht hpt
      obtain ⟨hxA, hyA, hyS, -⟩ := hfact p hpt
      obtain ⟨hgle, hxeq⟩ := T.eq_pathSeq_dist hcV hvV (hxS p hpt)
      obtain ⟨hρle, hyeq⟩ := T.eq_pathSeq_dist hcV hvV hyS
      have hmid : ∀ j, T.dist c (x p) ≤ j → j ≤ T.dist c (y p) →
          T.pathSeq c (x z) j ∈ A p := by
        intro j h1 h2
        have := T.pathSeq_mem_pathV_pathSeq hcV hvV h1 h2 hρle
        rw [hxeq, hyeq] at this
        exact hS.actConv p hpI _ hxA _ hyA this
      have hedge : ∀ j, T.dist c (x p) ≤ j → j + 1 ≤ T.dist c (y p) →
          p ∈ edgeP (T.pathChild c (x z) j) := by
        intro j h1 h2
        have hjm : j < T.dist c (x z) := by omega
        obtain ⟨h0, hends⟩ := T.pathChild_spec hcV hvV hjm
        have hA1 := hmid j h1 (by omega)
        have hA2 := hmid (j + 1) (by omega) h2
        have hB1 : T.pathSeq c (x z) j ∈ B :=
          hS.conv c hc (x z) hvB (T.pathSeq_mem_pathV hcV hvV hjm.le)
        have hB2 : T.pathSeq c (x z) (j + 1) ∈ B :=
          hS.conv c hc (x z) hvB (T.pathSeq_mem_pathV hcV hvV hjm)
        rcases hends with ⟨he1, he2⟩ | ⟨he1, he2⟩
        · rw [← he1] at hA1 hB1
          rw [← he2] at hA2 hB2
          exact (hS.edge p hpI _ hB1 h0 hB2).1 ⟨hA1, hA2⟩
        · rw [← he1] at hA2 hB2
          rw [← he2] at hA1 hB1
          exact (hS.edge p hpI _ hB2 h0 hB1).1 ⟨hA2, hA1⟩
      rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter]
      by_cases hlt : T.dist c (x p) < pos
      · left; left; exact hedge (pos - 1) (by omega) (by omega)
      · by_cases hlt' : pos < T.dist c (y p)
        · left; right; exact hedge pos (by omega) (by omega)
        · right; exact ⟨hpt, by omega⟩
    have hone : (t.filter fun p => T.dist c (x p) = pos).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      rw [Finset.mem_filter] at ha hb
      by_contra hab
      rcases hchain a ha.1 b hb.1 hab with h | h
      · have := h.2.2; omega
      · have := h.2.2; omega
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le
      (edgeP (T.pathChild c (x z) (pos - 1)) ∪ edgeP (T.pathChild c (x z) pos))
      (t.filter fun p => T.dist c (x p) = pos)
    have h3 := Finset.card_union_le (edgeP (T.pathChild c (x z) (pos - 1)))
      (edgeP (T.pathChild c (x z) pos))
    have h4 := hJ (T.pathChild c (x z) (pos - 1))
    have h5 := hJ (T.pathChild c (x z) pos)
    omega
  obtain ⟨I', hI't, hcard, hdisj⟩ := exists_disjoint_subfamily t (fun p => T.dist c (x p))
    (fun p => T.dist c (y p)) hle (2 * J + 1) hcover
  refine ⟨x z, hvB, I', hI't, y, hcard, ?_⟩
  refine T.good_of_isNearest hS hvB hy (hI't.trans ht) ?_
  intro p hp q hq hbelow
  have hpt := hI't hp
  have hqt := hI't hq
  obtain ⟨-, -, hySp, -⟩ := hfact p hpt
  obtain ⟨-, -, hySq, -⟩ := hfact q hqt
  have e1 := T.dist_add_of_mem_pathV hcV hvV hySp
  have e2 := T.dist_add_of_mem_pathV hcV hvV hySq
  rw [T.dist_comm (y p) (x z)] at e1
  rw [T.dist_comm (y q) (x z)] at e2
  have hb := hbelow.2.2
  have hρ : T.dist c (y p) < T.dist c (y q) := by omega
  have hpq : p ≠ q := by rintro rfl; omega
  have hd := hdisj p hp q hq hpq
  have hlp := hle p hpt
  have hlq := hle q hqt
  rcases hd with h | h
  · exact hord p hpt q hqt (by omega)
  · omega

theorem good_combine {edgeP : ℕ → Finset ℕ} {A₁ A₂ : ℕ → Finset ℕ} {c₁ c₂ : ℕ}
    {x₁ x₂ : ℕ → ℕ} {I' : Finset ℕ} {ord : ℕ → ℕ} (h1 : T.Good edgeP A₁ c₁ x₁ I' ord)
    (h2 : T.Good edgeP A₂ c₂ x₂ I' ord) :
    ∀ p ∈ I', x₁ p ∈ A₁ p ∧ x₂ p ∈ A₂ p ∧
      (∀ e ∈ T.pathE c₁ (x₁ p), p ∉ edgeP e ∧ ∀ q ∈ I', q ∈ edgeP e → ord q < ord p) ∧
      (∀ e ∈ T.pathE c₂ (x₂ p), p ∉ edgeP e ∧ ∀ q ∈ I', q ∈ edgeP e → ord q < ord p) :=
  fun p hp => ⟨(h1 p hp).1, (h2 p hp).1, (h1 p hp).2, (h2 p hp).2⟩

/-! ### The lemma -/

/-- OAI Lemma 14.4 (rerooting two blocks). Let `B₁, B₂` be path-convex blocks, and for each prime
`p ∈ I` let `A₁ p ⊆ B₁`, `A₂ p ⊆ B₂` be nonempty path-convex active sets whose internal edges are
exactly the block edges whose label `edgeP c` contains `p`; labels have at most `J` primes. If
`|I| > k⁸`, there are roots `c_j ∈ B_j`, a subfamily `I' ⊆ I` with `(2J + 1)|I'| ≥ k + 1`,
representatives `x_j p ∈ A_j p` and an order `ord` such that for every `p ∈ I'` and every edge `e`
on the path from `c_j` to `x_j p`, the label of `e` does not contain `p`, and every `q ∈ I'` in the
label of `e` satisfies `ord q < ord p`. -/
theorem reroot_two_blocks (J k : ℕ) (edgeP : ℕ → Finset ℕ) (hJ : ∀ c, (edgeP c).card ≤ J)
    (B₁ B₂ : Finset ℕ) (hB₁ : B₁ ⊆ T.V) (hB₂ : B₂ ⊆ T.V)
    (hB₁c : ∀ u ∈ B₁, ∀ v ∈ B₁, T.pathV u v ⊆ B₁) (hB₂c : ∀ u ∈ B₂, ∀ v ∈ B₂, T.pathV u v ⊆ B₂)
    (I : Finset ℕ) (A₁ A₂ : ℕ → Finset ℕ)
    (hA₁ : ∀ p ∈ I, A₁ p ⊆ B₁) (hA₂ : ∀ p ∈ I, A₂ p ⊆ B₂)
    (hA₁ne : ∀ p ∈ I, (A₁ p).Nonempty) (hA₂ne : ∀ p ∈ I, (A₂ p).Nonempty)
    (hA₁c : ∀ p ∈ I, ∀ u ∈ A₁ p, ∀ v ∈ A₁ p, T.pathV u v ⊆ A₁ p)
    (hA₂c : ∀ p ∈ I, ∀ u ∈ A₂ p, ∀ v ∈ A₂ p, T.pathV u v ⊆ A₂ p)
    (hE₁ : ∀ p ∈ I, ∀ c ∈ B₁, c ≠ 0 → T.par c ∈ B₁ → (c ∈ A₁ p ∧ T.par c ∈ A₁ p ↔ p ∈ edgeP c))
    (hE₂ : ∀ p ∈ I, ∀ c ∈ B₂, c ≠ 0 → T.par c ∈ B₂ → (c ∈ A₂ p ∧ T.par c ∈ A₂ p ↔ p ∈ edgeP c))
    (hI : k ^ 8 < I.card) :
    ∃ c₁ ∈ B₁, ∃ c₂ ∈ B₂, ∃ I' ⊆ I, ∃ x₁ x₂ ord : ℕ → ℕ, k + 1 ≤ (2 * J + 1) * I'.card ∧
      ∀ p ∈ I', x₁ p ∈ A₁ p ∧ x₂ p ∈ A₂ p ∧
        (∀ e ∈ T.pathE c₁ (x₁ p), p ∉ edgeP e ∧ ∀ q ∈ I', q ∈ edgeP e → ord q < ord p) ∧
        (∀ e ∈ T.pathE c₂ (x₂ p), p ∉ edgeP e ∧ ∀ q ∈ I', q ∈ edgeP e → ord q < ord p) := by
  have hS₁ : T.IsBlockSys edgeP I B₁ A₁ := ⟨hB₁, hB₁c, hA₁, hA₁ne, hA₁c, hE₁⟩
  have hS₂ : T.IsBlockSys edgeP I B₂ A₂ := ⟨hB₂, hB₂c, hA₂, hA₂ne, hA₂c, hE₂⟩
  have hIne : I.Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨p₀, hp₀⟩ := hIne
  obtain ⟨c₁, hc₁⟩ := hA₁ne p₀ hp₀
  obtain ⟨c₂, hc₂⟩ := hA₂ne p₀ hp₀
  have hc₁B := hA₁ p₀ hp₀ hc₁
  have hc₂B := hA₂ p₀ hp₀ hc₂
  have hc₁V := hB₁ hc₁B
  have hc₂V := hB₂ hc₂B
  obtain ⟨x₁, hx₁⟩ := T.exists_isNearest_fun c₁ hA₁ne
  obtain ⟨x₂, hx₂⟩ := T.exists_isNearest_fun c₂ hA₂ne
  have hk8 : k ^ 4 * k ^ 4 < I.card := by
    have : k ^ 4 * k ^ 4 = k ^ 8 := by ring
    omega
  rcases exists_chain_or_antichain I (T.below c₁ x₁) (T.below_irrefl c₁ x₁)
      (T.below_trans hc₁V x₁) (k ^ 4) (k ^ 4) hk8 with
    ⟨C₁, hC₁I, hC₁card, hC₁⟩ | ⟨t, htI, htcard, hanti⟩
  · -- a chain in the first block
    have hk4 : k ^ 2 * k ^ 2 < C₁.card := by
      have : k ^ 2 * k ^ 2 = k ^ 4 := by ring
      omega
    rcases exists_chain_or_antichain C₁ (T.below c₂ x₂) (T.below_irrefl c₂ x₂)
        (T.below_trans hc₂V x₂) (k ^ 2) (k ^ 2) hk4 with
      ⟨C₂, hC₂C₁, hC₂card, hC₂⟩ | ⟨t, htC₁, htcard, hanti⟩
    · -- chains in both blocks
      have hfinj := T.injOn_of_chain (fun p hp q hq hpq => hC₁ p (hC₂C₁ hp) q (hC₂C₁ hq) hpq)
      have hginj := T.injOn_of_chain hC₂
      have hk2 : k * k < C₂.card := by
        have : k * k = k ^ 2 := by ring
        omega
      rcases erdos_szekeres_pair C₂ (fun p => T.dist c₁ (x₁ p)) (fun p => T.dist c₂ (x₂ p))
          hfinj hginj k k hk2 with ⟨t, htC₂, htcard, hagree⟩ | ⟨t, htC₂, htcard, hrev⟩
      · -- the two orders agree
        have htI : t ⊆ I := htC₂.trans (hC₂C₁.trans hC₁I)
        refine ⟨c₁, hc₁B, c₂, hc₂B, t, htI, x₁, x₂, fun p => T.dist c₁ (x₁ p), ?_,
          T.good_combine (T.good_of_isNearest hS₁ hc₁B hx₁ htI fun p _ q _ h => h.2.2)
            (T.good_of_isNearest hS₂ hc₂B hx₂ htI fun p hp q hq h => ?_)⟩
        · rw [htcard]; exact Nat.le_mul_of_pos_left _ (by omega)
        · have hg := h.2.2
          by_contra hcon
          push Not at hcon
          rcases lt_or_eq_of_le hcon with hlt | heq
          · have := hagree p hp q hq hlt
            omega
          · have := hfinj (htC₂ hp) (htC₂ hq) heq
            subst this
            omega
      · -- the two orders are reversed: reroot the second block
        have htI : t ⊆ I := htC₂.trans (hC₂C₁.trans hC₁I)
        have htne : t.Nonempty := by rw [← Finset.card_pos]; omega
        obtain ⟨c₂', hc₂'B, I', hI't, y, hcard, hgood⟩ :=
          T.reroot_block J hJ hS₂ hc₂B hx₂ htI htne
            (fun p hp q hq hpq => hC₂ p (htC₂ hp) q (htC₂ hq) hpq)
            (ord := fun p => T.dist c₁ (x₁ p)) (fun p hp q hq hlt => by
              by_contra hcon
              push Not at hcon
              rcases lt_or_eq_of_le hcon with hlt' | heq
              · have := hrev p hp q hq hlt'
                omega
              · have := hfinj (htC₂ hp) (htC₂ hq) heq
                subst this
                omega)
        refine ⟨c₁, hc₁B, c₂', hc₂'B, I', hI't.trans htI, x₁, y, fun p => T.dist c₁ (x₁ p),
          ?_, T.good_combine (T.good_of_isNearest hS₁ hc₁B hx₁ (hI't.trans htI)
            fun p _ q _ h => h.2.2) hgood⟩
        rw [htcard] at hcard
        exact hcard
    · -- an antichain in the second block
      have htI : t ⊆ I := htC₁.trans hC₁I
      refine ⟨c₁, hc₁B, c₂, hc₂B, t, htI, x₁, x₂, fun p => T.dist c₁ (x₁ p), ?_,
        T.good_combine (T.good_of_isNearest hS₁ hc₁B hx₁ htI fun p _ q _ h => h.2.2)
          (T.good_of_isNearest hS₂ hc₂B hx₂ htI fun p hp q hq h => absurd h (hanti q hq p hp))⟩
      rw [htcard]
      have := Nat.le_self_pow (n := 2) (by norm_num) k
      calc k + 1 ≤ k ^ 2 + 1 := by omega
        _ ≤ (2 * J + 1) * (k ^ 2 + 1) := Nat.le_mul_of_pos_left _ (by omega)
  · -- an antichain in the first block
    refine ⟨c₁, hc₁B, c₂, hc₂B, t, htI, x₁, x₂, fun p => T.dist c₂ (x₂ p), ?_,
      T.good_combine
        (T.good_of_isNearest hS₁ hc₁B hx₁ htI fun p hp q hq h => absurd h (hanti q hq p hp))
        (T.good_of_isNearest hS₂ hc₂B hx₂ htI fun p _ q _ h => h.2.2)⟩
    rw [htcard]
    have := Nat.le_self_pow (n := 4) (by norm_num) k
    calc k + 1 ≤ k ^ 4 + 1 := by omega
      _ ≤ (2 * J + 1) * (k ^ 4 + 1) := Nat.le_mul_of_pos_left _ (by omega)

end RTree

end

end GelfondSarnak.Morphic
