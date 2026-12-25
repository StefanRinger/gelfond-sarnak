import GelfondSarnak.Barge.Address
import Mathlib.Data.Finset.Sort

/-!
# Refinement of a tile substitution by cut points

A cut system `K` chooses finitely many cut points in every prototile, containing both ends, such
that `β · (cut point)` is a cut point of the subtile containing it (`CutSys.inv`). The *pieces*
between consecutive cut points form the prototiles of the refined substitution `K.refine`: a piece
is substituted by the pieces of the substituted tile lying in `β · piece`. The map `K.pmap` cuts
every tile of a tiling into its pieces; it commutes with translation and substitution, and is a
bijection `Ω_S ≅ Ω_{K.refine}` with inverse `K.umap` (first pieces).

This is the first half of the quotient construction of Barge, arXiv:1403.7826, §3; the second half
(identification of pieces) is `LQuot.lean`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Barge

open GelfondSarnak.Pisot

noncomputable section

namespace TSubst

variable {S : TSubst}

/-- A system of cut points. -/
structure CutSys (S : TSubst) where
  C : S.A → Finset ℝ
  zero_mem : ∀ a, (0 : ℝ) ∈ C a
  len_mem : ∀ a, S.len a ∈ C a
  bounds : ∀ a, ∀ x ∈ C a, 0 ≤ x ∧ x ≤ S.len a
  inv : ∀ (a : S.A), ∀ x ∈ C a, ∀ σ ∈ S.subTiles ⟨a, 0⟩, σ.pos ≤ S.infl * x →
    S.infl * x ≤ S.right σ → S.infl * x - σ.pos ∈ C σ.type

namespace CutSys

variable (K : CutSys S)

/-- A piece: a tile type and a cut point other than the right end (its start). -/
def Pc : Type := {p : S.A × ℝ // p.2 ∈ K.C p.1 ∧ p.2 < S.len p.1}

instance : Finite K.Pc := by
  have : {p : S.A × ℝ | p.2 ∈ K.C p.1 ∧ p.2 < S.len p.1}.Finite := by
    refine (Set.finite_iUnion (fun a : S.A =>
      (Set.finite_singleton a).prod (K.C a).finite_toSet)).subset ?_
    rintro ⟨a, x⟩ ⟨hx, -⟩
    exact Set.mem_iUnion.2 ⟨a, Set.mk_mem_prod rfl hx⟩
  exact this.to_subtype

instance : Fintype K.Pc := Fintype.ofFinite _

instance : DecidableEq K.Pc := Classical.decEq _

theorem exists_gt (p : K.Pc) : ((K.C p.1.1).filter (fun x => p.1.2 < x)).Nonempty :=
  ⟨S.len p.1.1, Finset.mem_filter.2 ⟨K.len_mem _, p.2.2⟩⟩

/-- The end of a piece: the next cut point. -/
def nxt (p : K.Pc) : ℝ := ((K.C p.1.1).filter (fun x => p.1.2 < x)).min' (K.exists_gt p)

/-- The length of a piece. -/
def plen (p : K.Pc) : ℝ := K.nxt p - p.1.2

/-- The first piece of a tile type. -/
def first (a : S.A) : K.Pc := ⟨(a, 0), K.zero_mem a, S.len_pos a⟩

theorem mem_pcs_aux (b : S.A) :
    ∀ x ∈ ((K.C b).filter (fun x => x < S.len b)).sort (· ≤ ·), x ∈ K.C b ∧ x < S.len b := by
  intro x hx
  simpa using (Finset.mem_sort _).1 hx

/-- The pieces of type `b`, by increasing start. -/
def pcs (b : S.A) : List K.Pc :=
  (((K.C b).filter (fun x => x < S.len b)).sort (· ≤ ·)).pmap
    (fun x hx => (⟨(b, x), hx⟩ : K.Pc)) (K.mem_pcs_aux b)

/-- All pieces of the substituted tile `Ψ ⟨a, 0⟩`, in order, with their positions. -/
def allP (a : S.A) : List (K.Pc × ℝ) :=
  (S.subTiles ⟨a, 0⟩).flatMap (fun σ => (K.pcs σ.type).map (fun q => (q, σ.pos + q.1.2)))

/-- The refined substitution of a piece: the pieces of `Ψ ⟨a, 0⟩` in `β · piece`. -/
def rsub (p : K.Pc) : List K.Pc :=
  ((K.allP p.1.1).filter
    (fun qu => decide (S.infl * p.1.2 ≤ qu.2 ∧ qu.2 < S.infl * K.nxt p))).map Prod.fst

theorem lt_nxt (p : K.Pc) : p.1.2 < K.nxt p := by
  have := Finset.min'_mem _ (K.exists_gt p)
  exact (Finset.mem_filter.1 this).2

theorem nxt_mem (p : K.Pc) : K.nxt p ∈ K.C p.1.1 := by
  exact (Finset.mem_filter.1 (Finset.min'_mem _ (K.exists_gt p))).1

private theorem rf_nxt_le_of (p : K.Pc) {x : ℝ} (hx : x ∈ K.C p.1.1) (h : p.1.2 < x) :
    K.nxt p ≤ x :=
  Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hx, h⟩)

theorem no_cut_between (p : K.Pc) {x : ℝ} (hx : x ∈ K.C p.1.1) : ¬ (p.1.2 < x ∧ x < K.nxt p) := by
  rintro ⟨h1, h2⟩
  have := K.rf_nxt_le_of p hx h1
  linarith

theorem plen_pos (p : K.Pc) : 0 < K.plen p := by
  unfold plen
  linarith [K.lt_nxt p]

private theorem rf_nxt_le (p : K.Pc) : K.nxt p ≤ S.len p.1.1 :=
  K.rf_nxt_le_of p (K.len_mem _) p.2.2

private theorem rf_c_nonneg (p : K.Pc) : 0 ≤ p.1.2 := (K.bounds _ _ p.2.1).1

private theorem rf_piece_exists (a : S.A) {y : ℝ} (h0 : 0 ≤ y) (h1 : y < S.len a) :
    ∃ p : K.Pc, p.1.1 = a ∧ p.1.2 ≤ y ∧ y < K.nxt p := by
  set T := (K.C a).filter (fun x => x ≤ y) with hT
  have hne : T.Nonempty := ⟨0, Finset.mem_filter.2 ⟨K.zero_mem a, h0⟩⟩
  have hcm := Finset.mem_filter.1 (Finset.max'_mem T hne)
  set p : K.Pc := ⟨(a, T.max' hne), hcm.1, lt_of_le_of_lt hcm.2 h1⟩ with hp
  refine ⟨p, rfl, hcm.2, ?_⟩
  by_contra hle
  have hle' : K.nxt p ≤ y := not_lt.1 hle
  have h2 : K.nxt p ∈ T := Finset.mem_filter.2 ⟨K.nxt_mem p, hle'⟩
  have h3 := T.le_max' _ h2
  exact absurd (K.lt_nxt p) (not_lt.2 h3)

private theorem rf_piece_unique {p p' : K.Pc} (h : p.1.1 = p'.1.1) {y : ℝ}
    (hp : p.1.2 ≤ y ∧ y < K.nxt p) (hp' : p'.1.2 ≤ y ∧ y < K.nxt p') : p = p' := by
  have hc : p.1.2 = p'.1.2 := by
    rcases lt_trichotomy p.1.2 p'.1.2 with hlt | heq | hgt
    · exact absurd ⟨hlt, lt_of_le_of_lt hp'.1 hp.2⟩
        (K.no_cut_between p (by rw [h]; exact p'.2.1))
    · exact heq
    · exact absurd ⟨hgt, lt_of_le_of_lt hp.1 hp'.2⟩
        (K.no_cut_between p' (by rw [← h]; exact p.2.1))
  exact Subtype.ext (Prod.ext h hc)

/-! ### Consecutive lists of pieces -/

/-- A list of pieces with positions, placed consecutively from `s` to `e`. -/
private def rf_Ch : List (K.Pc × ℝ) → ℝ → ℝ → Prop
  | [], s, e => s = e
  | qu :: L, s, e => qu.2 = s ∧ rf_Ch L (s + K.plen qu.1) e

private theorem rf_Ch_nil {s e : ℝ} : K.rf_Ch [] s e ↔ s = e := Iff.rfl

private theorem rf_Ch_cons {qu : K.Pc × ℝ} {L : List (K.Pc × ℝ)} {s e : ℝ} :
    K.rf_Ch (qu :: L) s e ↔ qu.2 = s ∧ K.rf_Ch L (s + K.plen qu.1) e := Iff.rfl

private theorem rf_Ch_append {L₁ L₂ : List (K.Pc × ℝ)} {s m e : ℝ} (h₁ : K.rf_Ch L₁ s m)
    (h₂ : K.rf_Ch L₂ m e) : K.rf_Ch (L₁ ++ L₂) s e := by
  induction L₁ generalizing s with
  | nil =>
    rw [rf_Ch_nil] at h₁
    subst h₁
    exact h₂
  | cons qu L ih =>
    rw [rf_Ch_cons] at h₁
    exact K.rf_Ch_cons.2 ⟨h₁.1, ih h₁.2⟩

private theorem rf_Ch_bounds {L : List (K.Pc × ℝ)} {s e : ℝ} (h : K.rf_Ch L s e) :
    s ≤ e ∧ ∀ qu ∈ L, s ≤ qu.2 ∧ qu.2 < e := by
  induction L generalizing s with
  | nil =>
    rw [rf_Ch_nil] at h
    exact ⟨le_of_eq h, fun qu hqu => by simp at hqu⟩
  | cons qu L ih =>
    obtain ⟨h1, h2⟩ := K.rf_Ch_cons.1 h
    obtain ⟨ih1, ih2⟩ := ih h2
    have hp := K.plen_pos qu.1
    refine ⟨by linarith, fun qu' hqu' => ?_⟩
    rcases List.mem_cons.1 hqu' with h' | hm
    · rw [h', h1]
      exact ⟨le_rfl, by linarith⟩
    · have := ih2 qu' hm
      exact ⟨by linarith, this.2⟩

private theorem rf_Ch_start {L : List (K.Pc × ℝ)} {s e : ℝ} (h : K.rf_Ch L s e) :
    s = e ∨ ∃ q, (q, s) ∈ L := by
  cases L with
  | nil => exact Or.inl h
  | cons qu L =>
    refine Or.inr ⟨qu.1, ?_⟩
    rw [← (K.rf_Ch_cons.1 h).1]
    exact List.mem_cons_self

private theorem rf_Ch_sum {L : List (K.Pc × ℝ)} {s e : ℝ} (h : K.rf_Ch L s e) :
    (L.map (fun qu => K.plen qu.1)).sum = e - s := by
  induction L generalizing s with
  | nil =>
    rw [rf_Ch_nil] at h
    simp [h]
  | cons qu L ih =>
    obtain ⟨-, h2⟩ := K.rf_Ch_cons.1 h
    rw [List.map_cons, List.sum_cons, ih h2]
    ring

private theorem rf_Ch_get {L : List (K.Pc × ℝ)} {s e : ℝ} (h : K.rf_Ch L s e) (k : ℕ)
    (hk : k < L.length) : L[k].2 = s + ((L.take k).map (fun qu => K.plen qu.1)).sum := by
  induction L generalizing s k with
  | nil => simp at hk
  | cons qu L ih =>
    obtain ⟨h1, h2⟩ := K.rf_Ch_cons.1 h
    cases k with
    | zero => simp [h1]
    | succ k =>
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.map_cons, List.sum_cons]
      rw [ih h2 k (by simpa using hk)]
      ring

private theorem rf_Ch_filter {L : List (K.Pc × ℝ)} {s e x y : ℝ} (h : K.rf_Ch L s e)
    (hxy : x ≤ y) (hx : x = e ∨ ∃ q, (q, x) ∈ L) (hy : y = e ∨ ∃ q, (q, y) ∈ L) :
    K.rf_Ch (L.filter (fun qu => decide (x ≤ qu.2 ∧ qu.2 < y))) x y := by
  induction L generalizing s x with
  | nil =>
    rw [rf_Ch_nil] at h
    have hx' : x = e := by simpa using hx
    have hy' : y = e := by simpa using hy
    rw [List.filter_nil, rf_Ch_nil, hx', hy']
  | cons q0 L ih =>
    obtain ⟨h1, h2⟩ := K.rf_Ch_cons.1 h
    obtain ⟨hb1, hb2⟩ := K.rf_Ch_bounds h2
    have hp := K.plen_pos q0.1
    have hbd : ∀ z, (z = e ∨ ∃ q, (q, z) ∈ q0 :: L) → z ≠ s → (z = e ∨ ∃ q, (q, z) ∈ L) := by
      rintro z (hz | ⟨q, hq⟩) hzs
      · exact Or.inl hz
      · rcases List.mem_cons.1 hq with hq | hq
        · exact absurd (by rw [← h1, ← hq]) hzs
        · exact Or.inr ⟨q, hq⟩
    have hge : ∀ z, (z = e ∨ ∃ q, (q, z) ∈ L) → s + K.plen q0.1 ≤ z := by
      rintro z (hz | ⟨q, hq⟩)
      · rw [hz]
        exact hb1
      · exact (hb2 _ hq).1
    rw [List.filter_cons]
    by_cases hxs : x = s
    · by_cases hys : y = s
      · have hfalse : ¬ (x ≤ q0.2 ∧ q0.2 < y) := fun h' => by linarith [h'.2]
        rw [ite_eq_right (by simpa using hfalse)]
        have hnil : L.filter (fun qu => decide (x ≤ qu.2 ∧ qu.2 < y)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro qu' hqu'
          have := (hb2 qu' hqu').1
          simp only [decide_eq_true_eq, not_and, not_lt]
          intro _
          linarith
        rw [hnil, rf_Ch_nil, hxs, hys]
      · have hys' : s < y := lt_of_le_of_ne (hxs ▸ hxy) (Ne.symm hys)
        rw [ite_eq_left (by
          simp only [decide_eq_true_eq]
          exact ⟨by rw [h1, hxs], by rw [h1]; exact hys'⟩)]
        refine K.rf_Ch_cons.2 ⟨by rw [h1, hxs], ?_⟩
        have hyL := hbd y hy hys
        have hcongr : L.filter (fun r => decide (x ≤ r.2 ∧ r.2 < y)) =
            L.filter (fun r => decide (s + K.plen q0.1 ≤ r.2 ∧ r.2 < y)) := by
          apply List.filter_congr
          intro r hr
          have := (hb2 r hr).1
          simp only [decide_eq_decide]
          constructor
          · rintro ⟨_, h'⟩
            exact ⟨this, h'⟩
          · rintro ⟨_, h'⟩
            exact ⟨by linarith, h'⟩
        rw [hcongr, hxs]
        exact ih h2 (hge y hyL) (K.rf_Ch_start h2) hyL
    · have hxL := hbd x hx hxs
      have hxge := hge x hxL
      have hfalse : ¬ (x ≤ q0.2 ∧ q0.2 < y) := fun h' => by linarith [h'.1]
      rw [ite_eq_right (by simpa using hfalse)]
      have hys : y ≠ s := by
        intro hys
        linarith
      exact ih h2 hxy hxL (hbd y hy hys)

/-! ### The pieces of the substituted tile -/

private theorem rf_mem_pcs {b : S.A} {q : K.Pc} : q ∈ K.pcs b ↔ q.1.1 = b := by
  unfold pcs
  refine List.mem_pmap.trans ?_
  constructor
  · rintro ⟨x, hx, rfl⟩
    rfl
  · intro h
    refine ⟨q.1.2, ?_, ?_⟩
    · rw [Finset.mem_sort, Finset.mem_filter]
      exact ⟨by rw [← h]; exact q.2.1, by rw [← h]; exact q.2.2⟩
    · apply Subtype.ext
      exact Prod.ext h.symm rfl

private theorem rf_headD_zero (l : List ℝ) (hl : l.Pairwise (· < ·)) (h0 : (0 : ℝ) ∈ l)
    (hnn : ∀ x ∈ l, 0 ≤ x) (d : ℝ) : l.headD d = 0 := by
  cases l with
  | nil => simp at h0
  | cons c l =>
    show c = 0
    rcases List.mem_cons.1 h0 with h | h
    · exact h.symm
    · have := (List.pairwise_cons.1 hl).1 0 h
      have := hnn c (by simp)
      linarith

private theorem rf_Ch_pcs (b : S.A) (w : ℝ) :
    K.rf_Ch ((K.pcs b).map (fun q => (q, w + q.1.2))) w (w + S.len b) := by
  have key : ∀ (l : List ℝ) (hl : ∀ x ∈ l, x ∈ K.C b ∧ x < S.len b), l.Pairwise (· < ·) →
      (∀ x ∈ K.C b, x < S.len b → ∀ y ∈ l, y ≤ x → x ∈ l) →
      K.rf_Ch ((l.pmap (fun x hx => (⟨(b, x), hx⟩ : K.Pc)) hl).map (fun q => (q, w + q.1.2)))
        (w + l.headD (S.len b)) (w + S.len b) := by
    intro l
    induction l with
    | nil =>
      intro _ _ _
      exact rfl
    | cons c l ih =>
      intro hl hs hup
      refine K.rf_Ch_cons.2 ⟨rfl, ?_⟩
      have hs' := List.pairwise_cons.1 hs
      have hc := hl c (by simp)
      have hnext : K.nxt ⟨(b, c), hc⟩ = l.headD (S.len b) := by
        have h1 := K.lt_nxt ⟨(b, c), hc⟩
        have h2 := K.nxt_mem ⟨(b, c), hc⟩
        have h3 := K.rf_nxt_le ⟨(b, c), hc⟩
        simp only at h1 h2 h3
        cases l with
        | nil =>
          show K.nxt ⟨(b, c), hc⟩ = S.len b
          by_contra hne
          have hlt : K.nxt ⟨(b, c), hc⟩ < S.len b := lt_of_le_of_ne h3 hne
          have := hup _ h2 hlt c (by simp) h1.le
          simp only [List.mem_singleton] at this
          linarith
        | cons c' l' =>
          show K.nxt ⟨(b, c), hc⟩ = c'
          have hc' := hl c' (by simp)
          have hcc' : c < c' := hs'.1 c' (by simp)
          have hle : K.nxt ⟨(b, c), hc⟩ ≤ c' := K.rf_nxt_le_of _ hc'.1 hcc'
          have hmem := hup _ h2 (lt_of_le_of_lt hle hc'.2) c (by simp) h1.le
          rcases List.mem_cons.1 hmem with h | h
          · linarith
          · rcases List.mem_cons.1 h with h | h
            · exact h
            · have := (List.pairwise_cons.1 hs'.2).1 _ h
              linarith
      have e : w + (c :: l).headD (S.len b) + K.plen ⟨(b, c), hc⟩ = w + l.headD (S.len b) := by
        show w + c + (K.nxt ⟨(b, c), hc⟩ - c) = _
        rw [hnext]
        ring
      show K.rf_Ch _ (w + (c :: l).headD (S.len b) + K.plen ⟨(b, c), hc⟩) (w + S.len b)
      rw [e]
      refine ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hs'.2 ?_
      intro x hx hxl y hy hyx
      rcases List.mem_cons.1 (hup x hx hxl y (List.mem_cons_of_mem _ hy) hyx) with h | h
      · have := hs'.1 y hy
        linarith
      · exact h
  have hsort := Finset.sortedLT_sort ((K.C b).filter (fun x => x < S.len b))
  have h := key _ (K.mem_pcs_aux b) hsort.pairwise (by
    intro x hx hxl _ _ _
    rw [Finset.mem_sort, Finset.mem_filter]
    exact ⟨hx, hxl⟩)
  have hhead : (((K.C b).filter (fun x => x < S.len b)).sort (· ≤ ·)).headD (S.len b) = 0 := by
    apply rf_headD_zero _ hsort.pairwise
    · rw [Finset.mem_sort, Finset.mem_filter]
      exact ⟨K.zero_mem b, S.len_pos b⟩
    · intro x hx
      rw [Finset.mem_sort, Finset.mem_filter] at hx
      exact (K.bounds b x hx.1).1
  rw [hhead, add_zero] at h
  exact h

private theorem rf_Ch_flat (l : List S.A) (s : ℝ) :
    K.rf_Ch ((l.mapIdx (fun k b => (⟨b, s + ((l.take k).map S.len).sum⟩ : Tile S.A))).flatMap
      (fun σ => (K.pcs σ.type).map (fun q => (q, σ.pos + q.1.2)))) s
      (s + (l.map S.len).sum) := by
  induction l generalizing s with
  | nil =>
    show s = s + 0
    ring
  | cons b l ih =>
    rw [List.mapIdx_cons, List.flatMap_cons]
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.take_zero, List.map_nil,
      List.sum_nil, add_zero, ← add_assoc]
    exact K.rf_Ch_append (K.rf_Ch_pcs b s) (ih (s + S.len b))

private theorem rf_subTiles_zero (a : S.A) :
    S.subTiles ⟨a, 0⟩ =
      (S.sub a).mapIdx (fun k b => (⟨b, 0 + (((S.sub a).take k).map S.len).sum⟩ : Tile S.A)) := by
  unfold subTiles
  simp only [mul_zero]
  rfl

private theorem rf_Ch_allP (a : S.A) : K.rf_Ch (K.allP a) 0 (S.infl * S.len a) := by
  unfold allP
  rw [rf_subTiles_zero]
  have e : S.infl * S.len a = 0 + ((S.sub a).map S.len).sum := by rw [zero_add, S.len_sub]
  rw [e]
  exact K.rf_Ch_flat (S.sub a) 0

private theorem rf_mem_allP {a : S.A} {qu : K.Pc × ℝ} :
    qu ∈ K.allP a ↔ ∃ σ ∈ S.subTiles ⟨a, 0⟩, qu.1.1.1 = σ.type ∧ qu.2 = σ.pos + qu.1.1.2 := by
  unfold allP
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨σ, hσ, hq⟩
    obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hq
    exact ⟨σ, hσ, K.rf_mem_pcs.1 hq', rfl⟩
  · rintro ⟨σ, hσ, h1, h2⟩
    exact ⟨σ, hσ, List.mem_map.2 ⟨qu.1, K.rf_mem_pcs.2 h1, Prod.ext rfl h2.symm⟩⟩

private theorem rf_bd (a : S.A) {x : ℝ} (hx : x ∈ K.C a) :
    S.infl * x = S.infl * S.len a ∨ ∃ q, (q, S.infl * x) ∈ K.allP a := by
  rcases eq_or_lt_of_le (K.bounds a x hx).2 with h | h
  · left
    rw [h]
  · right
    have hi := S.infl_pos
    have h0 := (K.bounds a x hx).1
    obtain ⟨σ, ⟨hσ, h1, h2⟩, -⟩ := S.existsUnique_subTile ⟨a, 0⟩ (S.infl * x)
      ⟨by simp only [mul_zero]; exact mul_nonneg hi.le h0,
        by simp only [right, zero_add]; exact mul_lt_mul_of_pos_left h hi⟩
    have hc := K.inv a x hx σ hσ h1 h2.le
    have hlt : S.infl * x - σ.pos < S.len σ.type := by
      simp only [right] at h2
      linarith
    refine ⟨⟨(σ.type, S.infl * x - σ.pos), hc, hlt⟩, ?_⟩
    rw [rf_mem_allP]
    exact ⟨σ, hσ, rfl, by simp only; ring⟩

/-- The kept pieces of `rsub p`, with their positions. -/
private def rf_F (p : K.Pc) : List (K.Pc × ℝ) :=
  (K.allP p.1.1).filter (fun qu => decide (S.infl * p.1.2 ≤ qu.2 ∧ qu.2 < S.infl * K.nxt p))

private theorem rf_rsub_eq (p : K.Pc) : K.rsub p = (K.rf_F p).map Prod.fst := rfl

private theorem rf_mem_F {p : K.Pc} {qu : K.Pc × ℝ} :
    qu ∈ K.rf_F p ↔ qu ∈ K.allP p.1.1 ∧ S.infl * p.1.2 ≤ qu.2 ∧ qu.2 < S.infl * K.nxt p := by
  unfold rf_F
  rw [List.mem_filter, decide_eq_true_eq]

private theorem rf_Ch_F (p : K.Pc) : K.rf_Ch (K.rf_F p) (S.infl * p.1.2) (S.infl * K.nxt p) := by
  have hi := S.infl_pos
  exact K.rf_Ch_filter (K.rf_Ch_allP p.1.1)
    (mul_le_mul_of_nonneg_left (K.lt_nxt p).le hi.le) (K.rf_bd _ p.2.1) (K.rf_bd _ (K.nxt_mem p))

theorem rsub_ne_nil (p : K.Pc) : K.rsub p ≠ [] := by
  intro h
  have h' : K.rf_F p = [] := List.map_eq_nil_iff.1 h
  have hC := K.rf_Ch_F p
  rw [h', rf_Ch_nil] at hC
  have hi := S.infl_pos
  have := mul_lt_mul_of_pos_left (K.lt_nxt p) hi
  linarith

theorem rsub_len (p : K.Pc) : S.infl * K.plen p = ((K.rsub p).map K.plen).sum := by
  rw [rf_rsub_eq, List.map_map,
    show K.plen ∘ Prod.fst = fun qu : K.Pc × ℝ => K.plen qu.1 from rfl,
    K.rf_Ch_sum (K.rf_Ch_F p), plen]
  ring

/-- The refined substitution. -/
def refine : TSubst where
  A := K.Pc
  fA := inferInstance
  dA := inferInstance
  nA := ⟨K.first (Classical.arbitrary S.A)⟩
  len := K.plen
  len_pos := K.plen_pos
  sub := K.rsub
  sub_ne_nil := K.rsub_ne_nil
  infl := S.infl
  one_lt_infl := S.one_lt_infl
  len_sub := K.rsub_len

@[simp] theorem refine_infl : K.refine.infl = S.infl := rfl

@[simp] theorem refine_len (p : K.Pc) : K.refine.len p = K.plen p := rfl

private theorem rf_off (p : K.Pc) (k : ℕ) :
    K.refine.off p k = (((K.rf_F p).take k).map (fun qu => K.plen qu.1)).sum := by
  show (((K.rsub p).take k).map K.plen).sum = _
  rw [rf_rsub_eq, ← List.map_take, List.map_map]
  rfl

private theorem rf_get_sub (p : K.Pc) (k : ℕ) (hk : k < (K.refine.sub p).length)
    (hk' : k < (K.rf_F p).length) : (K.refine.sub p)[k] = ((K.rf_F p)[k]).1 := by
  have key : ∀ (l : List K.Pc), l = (K.rf_F p).map Prod.fst → ∀ (hk : k < l.length),
      l[k] = ((K.rf_F p)[k]).1 := by
    rintro l rfl hk
    exact List.getElem_map _
  exact key _ (K.rf_rsub_eq p) hk

private theorem rf_mem_subTiles (p : K.Pc) (w : ℝ) (π : Tile K.refine.A) :
    π ∈ K.refine.subTiles ⟨p, w⟩ ↔
      ∃ qu ∈ K.rf_F p, π = ⟨qu.1, S.infl * w + qu.2 - S.infl * p.1.2⟩ := by
  rw [mem_subTiles]
  have hCh := K.rf_Ch_F p
  have hlen : (K.refine.sub p).length = (K.rf_F p).length := by
    show (K.rsub p).length = _
    rw [rf_rsub_eq, List.length_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hk' : k < (K.rf_F p).length := by
      rw [← hlen]
      exact hk
    refine ⟨(K.rf_F p)[k], List.getElem_mem hk', ?_⟩
    refine Tile.ext ?_ ?_
    · exact K.rf_get_sub p k hk hk'
    · show S.infl * w + K.refine.off p k = _
      rw [K.rf_off, K.rf_Ch_get hCh k hk']
      ring
  · rintro ⟨qu, hqu, rfl⟩
    obtain ⟨k, hk', rfl⟩ := List.mem_iff_getElem.1 hqu
    have hk : k < (K.refine.sub p).length := by
      rw [hlen]
      exact hk'
    refine ⟨k, hk, ?_⟩
    refine Tile.ext ?_ ?_
    · exact (K.rf_get_sub p k hk hk').symm
    · show _ = S.infl * w + K.refine.off p k
      rw [K.rf_off, K.rf_Ch_get hCh k hk']
      ring

/-- Cutting tiles into pieces: the piece `(a, c)` at `u` belongs to `pmap X` iff the tile
`⟨a, u − c⟩` belongs to `X`. -/
def pmap (X : Set (Tile S.A)) : Set (Tile K.refine.A) :=
  {π | (⟨π.type.1.1, π.pos - π.type.1.2⟩ : Tile S.A) ∈ X}

/-- The inverse of `pmap`: the tiles whose first pieces belong to `Y`. -/
def umap (Y : Set (Tile K.refine.A)) : Set (Tile S.A) :=
  {τ | (⟨K.first τ.type, τ.pos⟩ : Tile K.refine.A) ∈ Y}

theorem mem_pmap {X : Set (Tile S.A)} {π : Tile K.refine.A} :
    π ∈ K.pmap X ↔ (⟨π.type.1.1, π.pos - π.type.1.2⟩ : Tile S.A) ∈ X := Iff.rfl

theorem pmap_mono {X Y : Set (Tile S.A)} (h : X ⊆ Y) : K.pmap X ⊆ K.pmap Y := fun _ hπ => h hπ

theorem umap_pmap (X : Set (Tile S.A)) : K.umap (K.pmap X) = X := by
  ext τ
  show (⟨τ.type, τ.pos - 0⟩ : Tile S.A) ∈ X ↔ τ ∈ X
  rw [sub_zero]

theorem pmap_shift (t : ℝ) (X : Set (Tile S.A)) :
    K.pmap (S.shift t X) = K.refine.shift t (K.pmap X) := by
  ext π
  show (⟨π.type.1.1, π.pos - π.type.1.2 + t⟩ : Tile S.A) ∈ X ↔
    (⟨π.type.1.1, π.pos + t - π.type.1.2⟩ : Tile S.A) ∈ X
  rw [sub_add_eq_add_sub]

/-- The refinement commutes with substitution. -/
theorem pmap_Ψ (X : Set (Tile S.A)) : K.pmap (S.Ψ X) = K.refine.Ψ (K.pmap X) := by
  have hi := S.infl_pos
  ext π
  constructor
  · intro h
    rw [K.mem_pmap, S.mem_Ψ] at h
    obtain ⟨τ, hτ, hσ'⟩ := h
    obtain ⟨k, hk, e⟩ := S.mem_subTiles.1 hσ'
    rw [Tile.ext_iff] at e
    simp only at e
    obtain ⟨e1, e2⟩ := e
    have hσ : (⟨(S.sub τ.type)[k], S.off τ.type k⟩ : Tile S.A) ∈ S.subTiles ⟨τ.type, 0⟩ :=
      S.mem_subTiles.2 ⟨k, hk, by simp⟩
    have hb := S.subTile_bounds hσ
    simp only [right, mul_zero, zero_add] at hb
    have hd0 := K.rf_c_nonneg π.type
    have hd1 : π.type.1.2 < S.len (S.sub τ.type)[k] := by
      rw [← e1]
      exact π.type.2.2
    have hoff := S.off_nonneg τ.type k
    have hu0 : 0 ≤ (S.off τ.type k + π.type.1.2) / S.infl := div_nonneg (by linarith) hi.le
    have hu1 : (S.off τ.type k + π.type.1.2) / S.infl < S.len τ.type := by
      rw [div_lt_iff₀ hi]
      linarith
    obtain ⟨p, hpa, hp1, hp2⟩ := K.rf_piece_exists τ.type hu0 hu1
    rw [le_div_iff₀ hi] at hp1
    rw [div_lt_iff₀ hi] at hp2
    refine ⟨⟨p, τ.pos + p.1.2⟩, ?_, ?_⟩
    · show (⟨p.1.1, τ.pos + p.1.2 - p.1.2⟩ : Tile S.A) ∈ X
      rw [add_sub_cancel_right, hpa]
      exact hτ
    · rw [K.rf_mem_subTiles]
      refine ⟨(π.type, S.off τ.type k + π.type.1.2), ?_, ?_⟩
      · rw [K.rf_mem_F, K.rf_mem_allP]
        refine ⟨⟨_, by rw [hpa]; exact hσ, e1, rfl⟩, ?_, ?_⟩
        · show S.infl * p.1.2 ≤ S.off τ.type k + π.type.1.2
          linarith
        · show S.off τ.type k + π.type.1.2 < S.infl * K.nxt p
          linarith
      · refine Tile.ext rfl ?_
        show π.pos = S.infl * (τ.pos + p.1.2) + (S.off τ.type k + π.type.1.2) - S.infl * p.1.2
        linarith
  · rintro ⟨ρ, hρ, hπ⟩
    obtain ⟨qu, hqu, e⟩ := (K.rf_mem_subTiles ρ.type ρ.pos π).1 hπ
    obtain ⟨hqa, -, -⟩ := K.rf_mem_F.1 hqu
    obtain ⟨σ, hσ, hq1, hq2⟩ := K.rf_mem_allP.1 hqa
    subst e
    rw [K.mem_pmap, S.mem_Ψ]
    refine ⟨_, hρ, ?_⟩
    obtain ⟨k, hk, e⟩ := S.mem_subTiles.1 hσ
    rw [S.mem_subTiles]
    refine ⟨k, hk, ?_⟩
    rw [Tile.ext_iff] at e ⊢
    simp only at e ⊢
    refine ⟨by rw [hq1, e.1], ?_⟩
    rw [hq2, e.2]
    ring

theorem pmap_Ψ_iterate (n : ℕ) (X : Set (Tile S.A)) :
    K.pmap ((S.Ψ^[n]) X) = (K.refine.Ψ^[n]) (K.pmap X) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', K.pmap_Ψ, ih]

theorem isTiling_pmap {X : Set (Tile S.A)} (hX : S.IsTiling X) : K.refine.IsTiling (K.pmap X) := by
  intro x
  obtain ⟨τ, ⟨hτ, h1, h2⟩, hu⟩ := hX x
  have h2' : x - τ.pos < S.len τ.type := by
    simp only [right] at h2
    linarith
  obtain ⟨p, hpa, hp1, hp2⟩ := K.rf_piece_exists τ.type (by linarith) h2'
  refine ⟨⟨p, τ.pos + p.1.2⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · show (⟨p.1.1, τ.pos + p.1.2 - p.1.2⟩ : Tile S.A) ∈ X
    rw [add_sub_cancel_right, hpa]
    exact hτ
  · show τ.pos + p.1.2 ≤ x
    linarith
  · show x < τ.pos + p.1.2 + (K.nxt p - p.1.2)
    linarith
  · rintro π ⟨hπ, h3, h4⟩
    rw [K.mem_pmap] at hπ
    have h4' : x < π.pos + (K.nxt π.type - π.type.1.2) := h4
    have hnl := K.rf_nxt_le π.type
    have hc0 := K.rf_c_nonneg π.type
    have heq := hu _ ⟨hπ, by show π.pos - π.type.1.2 ≤ x; linarith,
      by show x < π.pos - π.type.1.2 + S.len π.type.1.1; linarith⟩
    rw [Tile.ext_iff] at heq
    simp only at heq
    obtain ⟨e1, e2⟩ := heq
    have hpp : π.type = p := K.rf_piece_unique (y := x - τ.pos) (by rw [e1, hpa])
      ⟨by linarith, by linarith⟩ ⟨hp1, hp2⟩
    have hc : π.type.1.2 = p.1.2 := by rw [hpp]
    exact Tile.ext hpp (by show π.pos = τ.pos + p.1.2; linarith)

private theorem rf_cut_step {Z : Set (Tile S.A)} {W : Set (Tile K.refine.A)} {s e : ℝ}
    (hs : ∀ π ∈ K.pmap Z, ¬ (π.pos < s ∧ s < K.refine.right π))
    (hW : ∀ π ∈ K.pmap Z, s ≤ π.pos → π.pos < e → π ∈ W) :
    (∀ π ∈ K.pmap (S.Ψ Z), ¬ (π.pos < S.infl * s ∧ S.infl * s < K.refine.right π)) ∧
    (∀ π ∈ K.pmap (S.Ψ Z), S.infl * s ≤ π.pos → π.pos < S.infl * e → π ∈ K.refine.Ψ W) := by
  have hi := S.infl_pos
  rw [K.pmap_Ψ]
  constructor
  · rintro π' ⟨π, hπ, hπ'⟩ ⟨h1, h2⟩
    have hb := K.refine.subTile_bounds hπ'
    rw [refine_infl] at hb
    apply hs π hπ
    constructor
    · have : S.infl * π.pos < S.infl * s := lt_of_le_of_lt hb.1 h1
      exact lt_of_mul_lt_mul_left this hi.le
    · have : S.infl * s < S.infl * K.refine.right π := lt_of_lt_of_le h2 hb.2
      exact lt_of_mul_lt_mul_left this hi.le
  · rintro π' ⟨π, hπ, hπ'⟩ h1 h2
    have hb := K.refine.subTile_bounds hπ'
    rw [refine_infl] at hb
    have hr : π'.pos < K.refine.right π' := by
      have := K.plen_pos π'.type
      show π'.pos < π'.pos + K.plen π'.type
      linarith
    refine ⟨π, hW π hπ ?_ ?_, hπ'⟩
    · by_contra hlt
      refine hs π hπ ⟨not_le.1 hlt, ?_⟩
      have : S.infl * s < S.infl * K.refine.right π := by linarith [hb.2]
      exact lt_of_mul_lt_mul_left this hi.le
    · have : S.infl * π.pos < S.infl * e := by linarith [hb.1]
      exact lt_of_mul_lt_mul_left this hi.le

private theorem rf_cut_iter (p : K.Pc) (w : ℝ) (m : ℕ) :
    (∀ π ∈ K.pmap ((S.Ψ^[m]) {⟨p.1.1, w - p.1.2⟩}),
        ¬ (π.pos < S.infl ^ m * w ∧ S.infl ^ m * w < K.refine.right π)) ∧
    (∀ π ∈ K.pmap ((S.Ψ^[m]) {⟨p.1.1, w - p.1.2⟩}), S.infl ^ m * w ≤ π.pos →
        π.pos < S.infl ^ m * (w + K.plen p) → π ∈ (K.refine.Ψ^[m]) {⟨p, w⟩}) := by
  induction m with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
    constructor
    · rintro π hπ ⟨h1, h2⟩
      rw [K.mem_pmap, Set.mem_singleton_iff, Tile.ext_iff] at hπ
      simp only at hπ
      obtain ⟨e1, e2⟩ := hπ
      have h2' : w < π.pos + (K.nxt π.type - π.type.1.2) := h2
      apply K.no_cut_between π.type (x := p.1.2) (by rw [e1]; exact p.2.1)
      constructor <;> linarith
    · rintro π hπ h1 h2
      rw [K.mem_pmap, Set.mem_singleton_iff, Tile.ext_iff] at hπ
      simp only at hπ
      obtain ⟨e1, e2⟩ := hπ
      have h2' : π.pos < w + (K.nxt p - p.1.2) := h2
      have hpp : π.type = p := K.rf_piece_unique (y := π.type.1.2) e1 ⟨le_rfl, K.lt_nxt _⟩
        ⟨by linarith, by linarith⟩
      have hc : π.type.1.2 = p.1.2 := by rw [hpp]
      rw [Set.mem_singleton_iff]
      exact Tile.ext hpp (by show π.pos = w; linarith)
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have := K.rf_cut_step ih1 ih2
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ', mul_assoc,
      mul_assoc]
    exact this

/-- Primitivity of the refinement: a high supertile of any piece contains all pieces of a full
tile of any type. -/
private theorem rf_full (hP : S.Primitive) : ∃ M : ℕ, 0 < M ∧
    ∀ (ρ : Tile K.refine.A) (a : S.A), ∃ v : ℝ, K.pmap {⟨a, v⟩} ⊆ (K.refine.Ψ^[M]) {ρ} := by
  obtain ⟨p₀, hp₀, hprim⟩ := primitive_ge hP
  obtain ⟨L, hL0, hL⟩ := exists_len_le (S := S)
  have : Nonempty K.Pc := ⟨K.first (Classical.arbitrary S.A)⟩
  obtain ⟨p₁, hp₁⟩ := Finite.exists_min K.plen
  have hδ0 := K.plen_pos p₁
  obtain ⟨m₁, hm₁⟩ := pow_unbounded_of_one_lt (2 * L / K.plen p₁) S.one_lt_infl
  refine ⟨p₀ + m₁, by omega, ?_⟩
  rintro ⟨p, w⟩ a
  have hi := S.infl_pos
  have hc0 := K.rf_c_nonneg p
  have hpl := K.plen_pos p
  have hnl := K.rf_nxt_le p
  have hplen : K.plen p = K.nxt p - p.1.2 := rfl
  have hq1 : 0 < S.infl ^ m₁ := pow_pos hi m₁
  have hq0 : 0 < S.infl ^ p₀ := pow_pos hi p₀
  have hbig : 2 * L < S.infl ^ m₁ * K.plen p := by
    have h1 : 2 * L < S.infl ^ m₁ * K.plen p₁ := by rwa [div_lt_iff₀ hδ0] at hm₁
    have h2 : S.infl ^ m₁ * K.plen p₁ ≤ S.infl ^ m₁ * K.plen p :=
      mul_le_mul_of_nonneg_left (hp₁ p) hq1.le
    linarith
  have hmid : S.infl ^ m₁ * (w + K.plen p / 2) = S.infl ^ m₁ * w + S.infl ^ m₁ * K.plen p / 2 := by
    ring
  have hend : S.infl ^ m₁ * (w + K.plen p) = S.infl ^ m₁ * w + S.infl ^ m₁ * K.plen p := by ring
  obtain ⟨τ₁, ⟨hτ₁, h1, h2⟩, -⟩ := S.existsUnique_iterate_single m₁ ⟨p.1.1, w - p.1.2⟩
    (S.infl ^ m₁ * (w + K.plen p / 2))
    ⟨by
      show S.infl ^ m₁ * (w - p.1.2) ≤ _
      exact mul_le_mul_of_nonneg_left (by linarith) hq1.le,
     by
      show _ < S.infl ^ m₁ * (w - p.1.2 + S.len p.1.1)
      exact mul_lt_mul_of_pos_left (by linarith) hq1⟩
  have hτL := hL τ₁.type
  have h2' : S.infl ^ m₁ * (w + K.plen p / 2) < τ₁.pos + S.len τ₁.type := h2
  have hA : S.infl ^ m₁ * w ≤ τ₁.pos := by linarith
  have hB : S.right τ₁ ≤ S.infl ^ m₁ * (w + K.plen p) := by
    show τ₁.pos + S.len τ₁.type ≤ _
    linarith
  have ha : a ∈ Tile.type '' ((S.Ψ^[p₀]) {τ₁}) := by
    rw [S.types_iterate_single]
    exact hprim p₀ le_rfl τ₁.type a
  obtain ⟨τ'', hτ'', rfl⟩ := ha
  have hb'' := S.iterate_single_bounds p₀ τ₁ hτ''
  have hτ''M : τ'' ∈ (S.Ψ^[p₀ + m₁]) {(⟨p.1.1, w - p.1.2⟩ : Tile S.A)} := by
    rw [Ψ_iterate_add]
    exact Ψ_iterate_mono p₀ (Set.singleton_subset_iff.mpr hτ₁) hτ''
  refine ⟨τ''.pos, fun π hπ => ?_⟩
  rw [K.mem_pmap, Set.mem_singleton_iff, Tile.ext_iff] at hπ
  simp only at hπ
  obtain ⟨e1, e2⟩ := hπ
  have hπM : π ∈ K.pmap ((S.Ψ^[p₀ + m₁]) {(⟨p.1.1, w - p.1.2⟩ : Tile S.A)}) := by
    rw [K.mem_pmap]
    convert hτ''M using 1
    exact Tile.ext e1 e2
  have hcπ := K.rf_c_nonneg π.type
  have hcl := π.type.2.2
  rw [e1] at hcl
  refine (K.rf_cut_iter p w (p₀ + m₁)).2 π hπM ?_ ?_
  · rw [pow_add]
    calc S.infl ^ p₀ * S.infl ^ m₁ * w = S.infl ^ p₀ * (S.infl ^ m₁ * w) := by ring
      _ ≤ S.infl ^ p₀ * τ₁.pos := mul_le_mul_of_nonneg_left hA hq0.le
      _ ≤ τ''.pos := hb''.1
      _ ≤ π.pos := by linarith
  · rw [pow_add]
    calc π.pos < τ''.pos + S.len τ''.type := by linarith
      _ = S.right τ'' := rfl
      _ ≤ S.infl ^ p₀ * S.right τ₁ := hb''.2
      _ ≤ S.infl ^ p₀ * (S.infl ^ m₁ * (w + K.plen p)) := mul_le_mul_of_nonneg_left hB hq0.le
      _ = S.infl ^ p₀ * S.infl ^ m₁ * (w + K.plen p) := by ring

theorem pmap_mem_Ω (hP : S.Primitive) {X : Set (Tile S.A)} (hX : X ∈ S.Ω) :
    K.pmap X ∈ K.refine.Ω := by
  refine ⟨K.isTiling_pmap hX.1, fun R => ?_⟩
  obtain ⟨a, v₀, n, hw⟩ := hX.2 R
  obtain ⟨M, -, hM⟩ := K.rf_full hP
  obtain ⟨v, hv⟩ := hM ⟨K.first a, 0⟩ a
  refine ⟨K.first a, -((v - v₀) / S.infl ^ M), n + M, ?_⟩
  have h1 : K.refine.window R (K.pmap X) ⊆ K.pmap (S.window R X) := by
    rintro π ⟨hπ, h1, h2⟩
    have h2' : -R < π.pos + (K.nxt π.type - π.type.1.2) := h2
    have hc := K.rf_c_nonneg π.type
    have hnl := K.rf_nxt_le π.type
    refine ⟨hπ, ?_, ?_⟩
    · show π.pos - π.type.1.2 < R
      linarith
    · show -R < π.pos - π.type.1.2 + S.len π.type.1.1
      linarith
  have h2 : K.pmap {(⟨a, v₀⟩ : Tile S.A)} ⊆
      (K.refine.Ψ^[M]) {⟨K.first a, -((v - v₀) / S.infl ^ M)⟩} := by
    have e1 : ({(⟨a, v₀⟩ : Tile S.A)} : Set (Tile S.A)) = S.shift (v - v₀) {⟨a, v⟩} := by
      rw [shift_singleton, sub_sub_cancel]
    have e2 : K.refine.shift ((v - v₀) / S.infl ^ M) {⟨K.first a, 0⟩} =
        ({⟨K.first a, -((v - v₀) / S.infl ^ M)⟩} : Set (Tile K.refine.A)) := by
      refine (shift_singleton (S := K.refine) _ (K.first a) 0).trans ?_
      rw [zero_sub]
    rw [e1, ← e2, K.pmap_shift, Ψ_iterate_shift, refine_infl,
      mul_div_cancel₀ _ (pow_pos S.infl_pos M).ne']
    intro π hπ
    exact hv hπ
  calc K.refine.window R (K.pmap X) ⊆ K.pmap (S.window R X) := h1
    _ ⊆ K.pmap ((S.Ψ^[n]) {⟨a, v₀⟩}) := K.pmap_mono hw
    _ = (K.refine.Ψ^[n]) (K.pmap {⟨a, v₀⟩}) := K.pmap_Ψ_iterate n _
    _ ⊆ (K.refine.Ψ^[n]) ((K.refine.Ψ^[M]) {⟨K.first a, -((v - v₀) / S.infl ^ M)⟩}) :=
        Ψ_iterate_mono n h2
    _ = (K.refine.Ψ^[n + M]) {⟨K.first a, -((v - v₀) / S.infl ^ M)⟩} :=
        (K.refine.Ψ_iterate_add n M _).symm

private theorem rf_singleton_subset (p : K.Pc) (w : ℝ) :
    ({⟨p, w⟩} : Set (Tile K.refine.A)) ⊆ K.pmap {⟨p.1.1, w - p.1.2⟩} := by
  intro π hπ
  rw [Set.mem_singleton_iff] at hπ
  subst hπ
  exact Set.mem_singleton _

private theorem rf_allowed {Y : Set (Tile K.refine.A)} (hY : Y ∈ K.refine.Ω) (R : ℝ) :
    ∃ (a : S.A) (v : ℝ) (n : ℕ), K.refine.window R Y ⊆ K.pmap ((S.Ψ^[n]) {⟨a, v⟩}) := by
  obtain ⟨p, w, n, h⟩ := hY.2 R
  refine ⟨p.1.1, w - p.1.2, n, h.trans ?_⟩
  rw [K.pmap_Ψ_iterate]
  exact Ψ_iterate_mono n (K.rf_singleton_subset p w)

/-- In a tiling of the refined tiling space, pieces come in complete groups. -/
private theorem rf_group {Y : Set (Tile K.refine.A)} (hY : Y ∈ K.refine.Ω)
    {π π' : Tile K.refine.A} (hπ : π ∈ Y) (h1 : π'.type.1.1 = π.type.1.1)
    (h2 : π'.pos - π'.type.1.2 = π.pos - π.type.1.2) : π' ∈ Y := by
  obtain ⟨a, v, n, hw⟩ := K.rf_allowed hY (|π.pos| + |π'.pos| + 1)
  have hpl := K.plen_pos π.type
  have hπw : π ∈ K.refine.window (|π.pos| + |π'.pos| + 1) Y := by
    refine ⟨hπ, ?_, ?_⟩
    · linarith [le_abs_self π.pos, abs_nonneg π'.pos]
    · show _ < π.pos + K.plen π.type
      linarith [neg_abs_le π.pos, abs_nonneg π'.pos]
  have hσZ : (⟨π.type.1.1, π.pos - π.type.1.2⟩ : Tile S.A) ∈ (S.Ψ^[n]) {⟨a, v⟩} := hw hπw
  obtain ⟨π'', ⟨hπ''Y, h3, h4⟩, -⟩ := hY.1 π'.pos
  have h4' : π'.pos < π''.pos + (K.nxt π''.type - π''.type.1.2) := h4
  have hπ''w : π'' ∈ K.refine.window (|π.pos| + |π'.pos| + 1) Y := by
    refine ⟨hπ''Y, ?_, ?_⟩
    · linarith [le_abs_self π'.pos, abs_nonneg π.pos]
    · show _ < π''.pos + (K.nxt π''.type - π''.type.1.2)
      linarith [neg_abs_le π'.pos, abs_nonneg π.pos]
  have hσ''Z : (⟨π''.type.1.1, π''.pos - π''.type.1.2⟩ : Tile S.A) ∈ (S.Ψ^[n]) {⟨a, v⟩} :=
    hw hπ''w
  have hb := S.iterate_single_bounds n _ hσZ
  have hc' := K.rf_c_nonneg π'.type
  have hcl' := π'.type.2.2
  have hc'' := K.rf_c_nonneg π''.type
  have hnl'' := K.rf_nxt_le π''.type
  have hmem1 : (⟨π.type.1.1, π.pos - π.type.1.2⟩ : Tile S.A).pos ≤ π'.pos ∧
      π'.pos < S.right ⟨π.type.1.1, π.pos - π.type.1.2⟩ := by
    simp only [right]
    rw [← h1, ← h2]
    constructor <;> linarith
  have hmem2 : (⟨π''.type.1.1, π''.pos - π''.type.1.2⟩ : Tile S.A).pos ≤ π'.pos ∧
      π'.pos < S.right ⟨π''.type.1.1, π''.pos - π''.type.1.2⟩ := by
    simp only [right]
    constructor <;> linarith
  have hu := S.existsUnique_iterate_single n ⟨a, v⟩ π'.pos
    ⟨by linarith [hb.1, hmem1.1], by linarith [hb.2, hmem1.2]⟩
  have heq := hu.unique ⟨hσ''Z, hmem2⟩ ⟨hσZ, hmem1⟩
  rw [Tile.ext_iff] at heq
  simp only at heq
  obtain ⟨e1, e2⟩ := heq
  have hpp : π''.type = π'.type := K.rf_piece_unique (y := π'.type.1.2) (by rw [e1, h1])
    ⟨by linarith, by linarith⟩ ⟨le_rfl, K.lt_nxt _⟩
  have hc : π''.type.1.2 = π'.type.1.2 := by rw [hpp]
  have : π'' = π' := Tile.ext hpp (by linarith)
  rw [← this]
  exact hπ''Y

theorem pmap_umap {Y : Set (Tile K.refine.A)} (hY : Y ∈ K.refine.Ω) : K.pmap (K.umap Y) = Y := by
  ext π
  show (⟨K.first π.type.1.1, π.pos - π.type.1.2⟩ : Tile K.refine.A) ∈ Y ↔ π ∈ Y
  constructor
  · intro h
    exact K.rf_group hY h rfl (by show π.pos - π.type.1.2 = π.pos - π.type.1.2 - 0; rw [sub_zero])
  · intro h
    exact K.rf_group hY h rfl (by show π.pos - π.type.1.2 - 0 = π.pos - π.type.1.2; rw [sub_zero])

theorem umap_mem_Ω {Y : Set (Tile K.refine.A)} (hY : Y ∈ K.refine.Ω) : K.umap Y ∈ S.Ω := by
  refine ⟨fun x => ?_, fun R => ?_⟩
  · obtain ⟨π, ⟨hπ, h1, h2⟩, hu⟩ := hY.1 x
    have h2' : x < π.pos + (K.nxt π.type - π.type.1.2) := h2
    have hc := K.rf_c_nonneg π.type
    have hnl := K.rf_nxt_le π.type
    refine ⟨⟨π.type.1.1, π.pos - π.type.1.2⟩, ⟨?_, ?_, ?_⟩, ?_⟩
    · show (⟨K.first π.type.1.1, π.pos - π.type.1.2⟩ : Tile K.refine.A) ∈ Y
      exact K.rf_group hY hπ rfl (by show π.pos - π.type.1.2 - 0 = _; rw [sub_zero])
    · show π.pos - π.type.1.2 ≤ x
      linarith
    · show x < π.pos - π.type.1.2 + S.len π.type.1.1
      linarith
    · rintro τ ⟨hτ, h3, h4⟩
      have hτ' : (⟨K.first τ.type, τ.pos⟩ : Tile K.refine.A) ∈ Y := hτ
      have h4' : x - τ.pos < S.len τ.type := by
        simp only [right] at h4
        linarith
      obtain ⟨p, hpa, hp1, hp2⟩ := K.rf_piece_exists τ.type (by linarith) h4'
      have hpY : (⟨p, τ.pos + p.1.2⟩ : Tile K.refine.A) ∈ Y :=
        K.rf_group hY hτ' hpa (by show τ.pos + p.1.2 - p.1.2 = τ.pos - 0; ring)
      have := hu _ ⟨hpY, by show τ.pos + p.1.2 ≤ x; linarith,
        by show x < τ.pos + p.1.2 + (K.nxt p - p.1.2); linarith⟩
      rw [← this]
      exact Tile.ext hpa.symm (by show τ.pos = τ.pos + p.1.2 - p.1.2; ring)
  · obtain ⟨L, hL0, hL⟩ := exists_len_le (S := S)
    obtain ⟨a, v, n, hw⟩ := K.rf_allowed hY (R + L)
    refine ⟨a, v, n, ?_⟩
    rintro τ ⟨hτ, h1, h2⟩
    have hτ' : (⟨K.first τ.type, τ.pos⟩ : Tile K.refine.A) ∈ Y := hτ
    have hpl := K.plen_pos (K.first τ.type)
    have hτL := hL τ.type
    have hmem : (⟨K.first τ.type, τ.pos⟩ : Tile K.refine.A) ∈ K.refine.window (R + L) Y := by
      refine ⟨hτ', ?_, ?_⟩
      · show τ.pos < R + L
        linarith
      · show -(R + L) < τ.pos + K.plen (K.first τ.type)
        simp only [right] at h2
        linarith
    have := hw hmem
    have e : (⟨(K.first τ.type).1.1, τ.pos - (K.first τ.type).1.2⟩ : Tile S.A) = τ := by
      show (⟨τ.type, τ.pos - 0⟩ : Tile S.A) = τ
      rw [sub_zero]
    rw [← e]
    exact this

theorem primitive_refine (hP : S.Primitive) : K.refine.Primitive := by
  obtain ⟨M, hM0, hM⟩ := K.rf_full hP
  refine ⟨M, hM0, fun q q' => ?_⟩
  obtain ⟨v, hv⟩ := hM ⟨q, 0⟩ q'.1.1
  have hmem : (⟨q', v + q'.1.2⟩ : Tile K.refine.A) ∈ (K.refine.Ψ^[M]) {⟨q, 0⟩} := by
    apply hv
    show (⟨q'.1.1, v + q'.1.2 - q'.1.2⟩ : Tile S.A) ∈ ({(⟨q'.1.1, v⟩ : Tile S.A)} : Set (Tile S.A))
    rw [add_sub_cancel_right]
    exact Set.mem_singleton _
  have : q' ∈ Tile.type '' ((K.refine.Ψ^[M]) {⟨q, 0⟩}) := ⟨_, hmem, rfl⟩
  rw [K.refine.types_iterate_single] at this
  exact this

theorem isPisotOver_refine {β : ℝ} [Fact (IsIntegral ℤ β)] (hS : S.IsPisotOver β)
    (hC : ∀ a, ∀ x ∈ K.C a, x ∈ ZB β) : K.refine.IsPisotOver β := by
  exact ⟨hS.infl_eq, hS.pisot, hS.nonint, fun p => sub_mem (hC _ _ (K.nxt_mem p)) (hC _ _ p.2.1),
    K.primitive_refine hS.prim⟩

end CutSys

end TSubst

end

end GelfondSarnak.Barge
