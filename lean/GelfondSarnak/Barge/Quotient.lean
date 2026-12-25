import GelfondSarnak.Barge.Relation

/-!
# The quotient substitution `φ_s` (Barge, arXiv:1403.7826, Theorem 3.9, mirrored)

Under initial stability and `¬ Star`, the pieces of the prototiles modulo `R̄` form the quotient
substitution `SQ` (refinement `cutSys.refine` followed by the identification `pieceEqv`), with the
factor map `αQ`. Stable equivalence is trivial on `Ω_SQ` (`SQ_trivial`), rank one fails for `SQ`
if it fails for `S` (`not_rank1_SQ`), and the letter maps of `SQ` are controlled by `FP`/`LP`
(`iec_SQ`, `tinj_SQ`). With Lemma `dec prototiles` of arXiv:1403.7826 (`exists_ne_sEq`) this gives
the final contradiction `false_of_quotient`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Barge

open GelfondSarnak.Pisot Filter Topology

noncomputable section

namespace TSubst

variable {S : TSubst} {β : ℝ} [Fact (IsIntegral ℤ β)]
variable (hS : S.IsPisotOver β) (hD : S.DIS) (hst : ¬ S.Star)

/-- The quotient substitution. -/
def SQ : TSubst := (S.pieceEqv hS hD hst).lquot

/-- The factor map. -/
def αQ (X : Set (Tile S.A)) : Set (Tile (S.SQ hS hD hst).A) :=
  (S.pieceEqv hS hD hst).lmap ((S.cutSys hS hD hst).pmap X)

/-- The piece containing a point. -/
theorem qt_pc_exists (K : CutSys S) (b : S.A) {y : ℝ} (h0 : 0 ≤ y) (h1 : y < S.len b) :
    ∃ q : K.Pc, q.1.1 = b ∧ q.1.2 ≤ y ∧ y < K.nxt q := by
  have hne : ((K.C b).filter (· ≤ y)).Nonempty := ⟨0, Finset.mem_filter.2 ⟨K.zero_mem b, h0⟩⟩
  have hcm : ((K.C b).filter (· ≤ y)).max' hne ∈ (K.C b).filter (· ≤ y) := Finset.max'_mem _ _
  rw [Finset.mem_filter] at hcm
  refine ⟨⟨(b, ((K.C b).filter (· ≤ y)).max' hne), hcm.1, lt_of_le_of_lt hcm.2 h1⟩, rfl, hcm.2, ?_⟩
  by_contra hle
  rw [not_lt] at hle
  set q : K.Pc := ⟨(b, ((K.C b).filter (· ≤ y)).max' hne), hcm.1, lt_of_le_of_lt hcm.2 h1⟩
  have h2 := K.lt_nxt q
  have h3 := K.nxt_mem q
  have : K.nxt q ≤ ((K.C b).filter (· ≤ y)).max' hne :=
    Finset.le_max' _ _ (Finset.mem_filter.2 ⟨h3, hle⟩)
  exact absurd h2 (not_lt.2 this)

/-- Uniqueness of the piece containing a point. -/
theorem qt_pc_unique (K : CutSys S) {q q' : K.Pc} (hb : q.1.1 = q'.1.1) {y : ℝ}
    (h1 : q.1.2 ≤ y) (h2 : y < K.nxt q) (h1' : q'.1.2 ≤ y) (h2' : y < K.nxt q') : q = q' := by
  have e : q.1.2 = q'.1.2 := by
    rcases lt_trichotomy q.1.2 q'.1.2 with h | h | h
    · exfalso
      exact K.no_cut_between q (x := q'.1.2) (by rw [hb]; exact q'.2.1) ⟨h, by linarith⟩
    · exact h
    · exfalso
      exact K.no_cut_between q' (x := q.1.2) (by rw [← hb]; exact q.2.1) ⟨h, by linarith⟩
  exact Subtype.ext (Prod.ext hb e)


/-- The first piece of the first subtile. -/
theorem qt_firstL_first (K : CutSys S) (r : S.A) :
    firstL (S := K.refine) (K.first r) = K.first (firstL (S := S) r) := by
  have hm : (⟨K.first r, 0⟩ : Tile K.refine.A) ∈ K.pmap {(⟨r, 0⟩ : Tile S.A)} := by
    show (⟨r, 0 - 0⟩ : Tile S.A) ∈ ({(⟨r, 0⟩ : Tile S.A)} : Set (Tile S.A))
    rw [sub_zero]
    rfl
  have h1 := first_subTile (S := K.refine) (⟨K.first r, 0⟩ : Tile K.refine.A)
  have h2 : (⟨firstL (S := K.refine) (K.first r), K.refine.infl * 0⟩ : Tile K.refine.A) ∈
      K.pmap (S.Ψ {(⟨r, 0⟩ : Tile S.A)}) := by
    rw [K.pmap_Ψ]
    exact ⟨_, hm, h1⟩
  rw [mul_zero] at h2
  obtain ⟨τ, hτ, hσ⟩ := h2
  rw [Set.mem_singleton_iff] at hτ
  subst hτ
  have hb := (S.subTile_bounds hσ).1
  have hc := K.bounds (firstL (S := K.refine) (K.first r)).1.1 _
    (firstL (S := K.refine) (K.first r)).2.1
  simp only [mul_zero, zero_sub] at hb
  have hz : (firstL (S := K.refine) (K.first r)).1.2 = 0 := by linarith
  have hf := first_subTile (⟨r, 0⟩ : Tile S.A)
  have hl1 := S.len_pos (firstL (S := K.refine) (K.first r)).1.1
  have hl2 := S.len_pos (firstL (S := S) r)
  have hl3 := S.len_pos r
  have hi := S.infl_pos
  have heq := (S.existsUnique_subTile ⟨r, 0⟩ 0 ⟨by simp, by
      show 0 < S.infl * (0 + S.len r)
      rw [zero_add]; positivity⟩).unique
    ⟨hσ, by simp [hz], by
      show 0 < 0 - (firstL (S := K.refine) (K.first r)).1.2 +
        S.len (firstL (S := K.refine) (K.first r)).1.1
      rw [hz]; linarith⟩
    ⟨hf, by simp, by
      show 0 < S.infl * 0 + S.len (firstL (S := S) r)
      rw [mul_zero]; linarith⟩
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg Tile.type heq
  · exact hz

/-- The last piece of the last subtile of a terminal piece. -/
theorem qt_lastL_last (K : CutSys S) (q : K.Pc) (hq : K.nxt q = S.len q.1.1) :
    (lastL (S := K.refine) q).1.1 = lastL (S := S) q.1.1 ∧
      K.nxt (lastL (S := K.refine) q) = S.len (lastL (S := S) q.1.1) := by
  have hm : (⟨q, q.1.2⟩ : Tile K.refine.A) ∈ K.pmap {(⟨q.1.1, 0⟩ : Tile S.A)} := by
    show (⟨q.1.1, q.1.2 - q.1.2⟩ : Tile S.A) ∈ ({(⟨q.1.1, 0⟩ : Tile S.A)} : Set (Tile S.A))
    rw [sub_self]
    rfl
  have h1 := last_subTile (S := K.refine) (⟨q, q.1.2⟩ : Tile K.refine.A)
  have h2 : (⟨lastL (S := K.refine) q, K.refine.infl * K.refine.right ⟨q, q.1.2⟩ -
      K.refine.len (lastL (S := K.refine) q)⟩ : Tile K.refine.A) ∈
      K.pmap (S.Ψ {(⟨q.1.1, 0⟩ : Tile S.A)}) := by
    rw [K.pmap_Ψ]
    exact ⟨_, hm, h1⟩
  have hr : K.refine.right ⟨q, q.1.2⟩ = S.len q.1.1 := by
    show q.1.2 + (K.nxt q - q.1.2) = _
    rw [hq]; ring
  rw [hr] at h2
  obtain ⟨τ, hτ, hσ⟩ := h2
  rw [Set.mem_singleton_iff] at hτ
  subst hτ
  set q' := lastL (S := K.refine) q with hq'
  have hσ' : (⟨q'.1.1, S.infl * S.len q.1.1 - K.nxt q'⟩ : Tile S.A) ∈
      S.subTiles ⟨q.1.1, 0⟩ := by
    convert hσ using 2
    show _ = S.infl * S.len q.1.1 - (K.nxt q' - q'.1.2) - q'.1.2
    ring
  have hb := (S.subTile_bounds hσ').2
  have hn := (K.bounds q'.1.1 _ (K.nxt_mem q')).2
  have hlq : S.right (⟨q.1.1, 0⟩ : Tile S.A) = S.len q.1.1 := by simp [right]
  rw [hlq] at hb
  have hb' : S.infl * S.len q.1.1 - K.nxt q' + S.len q'.1.1 ≤ S.infl * S.len q.1.1 := hb
  have hnx : K.nxt q' = S.len q'.1.1 := by linarith
  have hlast := last_subTile (⟨q.1.1, 0⟩ : Tile S.A)
  rw [hlq] at hlast
  have hl1 := S.len_pos q'.1.1
  have hl2 := S.len_pos (lastL (S := S) q.1.1)
  set m := min (S.len q'.1.1) (S.len (lastL (S := S) q.1.1)) with hmdef
  have hm1 : m ≤ S.len q'.1.1 := min_le_left _ _
  have hm2 : m ≤ S.len (lastL (S := S) q.1.1) := min_le_right _ _
  have hm0 : 0 < m := lt_min hl1 hl2
  have hsb := (S.subTile_bounds hσ').1
  simp only [mul_zero] at hsb
  have heq := (S.existsUnique_subTile ⟨q.1.1, 0⟩ (S.infl * S.len q.1.1 - m) ⟨by
      show S.infl * 0 ≤ _
      rw [mul_zero]; rw [hnx] at hsb; linarith, by
      rw [hlq]; linarith⟩).unique
    ⟨hσ', by show _ ≤ _; rw [hnx]; linarith, by
      show _ < S.infl * S.len q.1.1 - K.nxt q' + S.len q'.1.1
      rw [hnx]; linarith⟩
    ⟨hlast, by show _ ≤ _; linarith, by
      show _ < S.infl * S.len q.1.1 - S.len (lastL (S := S) q.1.1) +
        S.len (lastL (S := S) q.1.1)
      linarith⟩
  have ht : q'.1.1 = lastL (S := S) q.1.1 := congrArg Tile.type heq
  exact ⟨ht, by rw [hnx, ht]⟩

include hS hD hst


theorem αQ_Ψ (X : Set (Tile S.A)) :
    S.αQ hS hD hst (S.Ψ X) = (S.SQ hS hD hst).Ψ (S.αQ hS hD hst X) := by
  unfold αQ SQ
  rw [CutSys.pmap_Ψ, LEqv.lmap_Ψ]

theorem αQ_shift (t : ℝ) (X : Set (Tile S.A)) :
    S.αQ hS hD hst (S.shift t X) = (S.SQ hS hD hst).shift t (S.αQ hS hD hst X) := by
  unfold αQ SQ
  rw [CutSys.pmap_shift, LEqv.lmap_shift]

theorem isPisotOver_SQ : (S.SQ hS hD hst).IsPisotOver β := by
  unfold SQ
  exact LEqv.isPisotOver_lquot _ (CutSys.isPisotOver_refine _ hS
    (fun a x hx => S.cuts_mem_ZB hS ((S.mem_cutSys hS hD hst).1 hx)))

theorem αQ_mem_Ω {X : Set (Tile S.A)} (hX : X ∈ S.Ω) : S.αQ hS hD hst X ∈ (S.SQ hS hD hst).Ω := by
  unfold αQ SQ
  exact LEqv.lmap_mem_Ω _ (CutSys.pmap_mem_Ω _ hS.prim hX)

theorem αQ_surj {Y : Set (Tile (S.SQ hS hD hst).A)} (hY : Y ∈ (S.SQ hS hD hst).Ω) :
    ∃ X ∈ S.Ω, S.αQ hS hD hst X = Y := by
  obtain ⟨X', hX', rfl⟩ := LEqv.lmap_surj _ (CutSys.primitive_refine _ hS.prim) hY
  refine ⟨(S.cutSys hS hD hst).umap X', CutSys.umap_mem_Ω _ hX', ?_⟩
  unfold αQ
  rw [CutSys.pmap_umap _ hX']



theorem qt_rr_step {a b : S.A} {x y : ℝ} (h : S.RR β (a, x) (b, y))
    (p : (S.cutSys hS hD hst).Pc) (hpa : p.1.1 = a) (hp1 : p.1.2 < x)
    (hp2 : x < (S.cutSys hS hD hst).nxt p) :
    ∃ q : (S.cutSys hS hD hst).Pc, q.1.1 = b ∧ q.1.2 < y ∧ y < (S.cutSys hS hD hst).nxt q ∧
      x - p.1.2 = y - q.1.2 := by
  have hyR : S.InRange (b, y) := h.2.1
  have hxnc : x ∉ S.cuts β a := fun hx =>
    (S.cutSys hS hD hst).no_cut_between p (x := x) (by rw [S.mem_cutSys hS hD hst, hpa]; exact hx) ⟨hp1, hp2⟩
  have hync : y ∉ S.cuts β b := fun hy =>
    hxnc (S.cuts_rb hS hy (Relation.EqvGen.rel _ _ (S.rr_symm h)))
  have hy1 : y < S.len b :=
    lt_of_le_of_ne hyR.2 (fun e => hync (e ▸ S.len_mem_cuts hS b))
  obtain ⟨q, hqb, hq1, hq2⟩ := qt_pc_exists (S.cutSys hS hD hst) b hyR.1 hy1
  have hqc : q.1.2 ∈ S.cuts β b := by
    rw [← hqb, ← S.mem_cutSys hS hD hst]; exact q.2.1
  have hq1' : q.1.2 < y := lt_of_le_of_ne hq1 (fun e => hync (e ▸ hqc))
  have hpc : p.1.2 ∈ S.cuts β a := by
    rw [← hpa, ← S.mem_cutSys hS hD hst]; exact p.2.1
  have hpb := (S.cutSys hS hD hst).bounds p.1.1 p.1.2 p.2.1
  have hqb' := (S.cutSys hS hD hst).bounds q.1.1 q.1.2 q.2.1
  rw [hpa] at hpb
  rw [hqb] at hqb'
  refine ⟨q, hqb, hq1', hq2, ?_⟩
  rcases lt_trichotomy (x - p.1.2) (y - q.1.2) with hlt | heq | hgt
  · exfalso
    have hr := S.rr_slide hS h (t := x - p.1.2) (by
        show 0 ≤ x - (x - p.1.2) ∧ x - (x - p.1.2) ≤ S.len a
        constructor <;> linarith [hpb.1, hpb.2])
      (by
        show 0 ≤ y - (x - p.1.2) ∧ y - (x - p.1.2) ≤ S.len b
        constructor <;> linarith [hqb'.1, hyR.2])
    have e1 : x - (x - p.1.2) = p.1.2 := by ring
    simp only [e1] at hr
    have hc := S.cuts_rb hS hpc (Relation.EqvGen.rel _ _ hr)
    rw [← S.mem_cutSys hS hD hst, ← hqb] at hc
    exact (S.cutSys hS hD hst).no_cut_between q hc ⟨by linarith, by linarith⟩
  · exact heq
  · exfalso
    have hr := S.rr_slide hS h (t := y - q.1.2) (by
        show 0 ≤ x - (y - q.1.2) ∧ x - (y - q.1.2) ≤ S.len a
        constructor <;> linarith [hpb.1, (S.rr_symm h).2.1.2, h.1.2])
      (by
        show 0 ≤ y - (y - q.1.2) ∧ y - (y - q.1.2) ≤ S.len b
        constructor <;> linarith [hqb'.1, hqb'.2])
    have e1 : y - (y - q.1.2) = q.1.2 := by ring
    simp only [e1] at hr
    have hc := S.cuts_rb hS hqc (Relation.EqvGen.rel _ _ (S.rr_symm hr))
    rw [← S.mem_cutSys hS hD hst, ← hpa] at hc
    exact (S.cutSys hS hD hst).no_cut_between p hc ⟨by linarith, by linarith⟩

theorem qt_rb_piece {P Q : S.A × ℝ} (h : S.RB β P Q) :
    (∀ p : (S.cutSys hS hD hst).Pc, p.1.1 = P.1 → p.1.2 < P.2 →
      P.2 < (S.cutSys hS hD hst).nxt p → ∃ q : (S.cutSys hS hD hst).Pc, q.1.1 = Q.1 ∧
        q.1.2 < Q.2 ∧ Q.2 < (S.cutSys hS hD hst).nxt q ∧ P.2 - p.1.2 = Q.2 - q.1.2) ∧
    (∀ q : (S.cutSys hS hD hst).Pc, q.1.1 = Q.1 → q.1.2 < Q.2 →
      Q.2 < (S.cutSys hS hD hst).nxt q → ∃ p : (S.cutSys hS hD hst).Pc, p.1.1 = P.1 ∧
        p.1.2 < P.2 ∧ P.2 < (S.cutSys hS hD hst).nxt p ∧ Q.2 - q.1.2 = P.2 - p.1.2) := by
  induction h with
  | rel P Q hPQ =>
    exact ⟨fun p h1 h2 h3 => S.qt_rr_step hS hD hst hPQ p h1 h2 h3,
      fun q h1 h2 h3 => S.qt_rr_step hS hD hst (S.rr_symm hPQ) q h1 h2 h3⟩
  | refl P => exact ⟨fun p h1 h2 h3 => ⟨p, h1, h2, h3, rfl⟩, fun p h1 h2 h3 => ⟨p, h1, h2, h3, rfl⟩⟩
  | symm P Q _ ih => exact ⟨ih.2, ih.1⟩
  | trans P Q R _ _ ih1 ih2 =>
    refine ⟨fun p h1 h2 h3 => ?_, fun r h1 h2 h3 => ?_⟩
    · obtain ⟨q, hq1, hq2, hq3, e1⟩ := ih1.1 p h1 h2 h3
      obtain ⟨r, hr1, hr2, hr3, e2⟩ := ih2.1 q hq1 hq2 hq3
      exact ⟨r, hr1, hr2, hr3, e1.trans e2⟩
    · obtain ⟨q, hq1, hq2, hq3, e1⟩ := ih2.2 r h1 h2 h3
      obtain ⟨p, hp1, hp2, hp3, e2⟩ := ih1.2 q hq1 hq2 hq3
      exact ⟨p, hp1, hp2, hp3, e1.trans e2⟩

theorem qt_pcRel_of_rb {a b : S.A} {x y : ℝ} (h : S.RB β (a, x) (b, y))
    (p q : (S.cutSys hS hD hst).Pc) (hpa : p.1.1 = a) (hp1 : p.1.2 < x)
    (hp2 : x < (S.cutSys hS hD hst).nxt p) (hqb : q.1.1 = b) (hq1 : q.1.2 < y)
    (hq2 : y < (S.cutSys hS hD hst).nxt q) : S.pcRel hS hD hst p q := by
  obtain ⟨q', hq'b, hq'1, hq'2, he⟩ := (S.qt_rb_piece hS hD hst h).1 p hpa hp1 hp2
  have : q' = q := qt_pc_unique _ (hq'b.trans hqb.symm) hq'1.le hq'2 hq1.le hq2
  subst this
  refine ⟨x - p.1.2, by linarith, ?_, ?_, ?_⟩
  · unfold CutSys.plen; linarith
  · unfold CutSys.plen; simp only at he; linarith
  · have e1 : p.1.2 + (x - p.1.2) = x := by ring
    have e2 : q'.1.2 + (x - p.1.2) = y := by simp only at he; linarith
    rw [e1, e2, hpa, hq'b]
    exact h


theorem qt_mem_αQ {X : Set (Tile S.A)} {π : Tile (S.SQ hS hD hst).A} :
    π ∈ S.αQ hS hD hst X ↔ ∃ p : (S.cutSys hS hD hst).Pc,
      Quotient.mk (S.pieceEqv hS hD hst).r p = π.type ∧
        (⟨p.1.1, π.pos - p.1.2⟩ : Tile S.A) ∈ X := by
  refine (LEqv.mem_lmap (E := S.pieceEqv hS hD hst) (X := (S.cutSys hS hD hst).pmap X)
    (π := π)).trans ?_
  constructor
  · rintro ⟨τ, hτ, h1, h2⟩
    exact ⟨τ.type, h1, by rw [← h2]; exact hτ⟩
  · rintro ⟨p, h1, h2⟩
    exact ⟨⟨p, π.pos⟩, h2, h1, rfl⟩

theorem qt_αQ_Ψ_iterate (n : ℕ) (X : Set (Tile S.A)) :
    S.αQ hS hD hst ((S.Ψ^[n]) X) = ((S.SQ hS hD hst).Ψ^[n]) (S.αQ hS hD hst X) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', S.αQ_Ψ hS hD hst, ih]

theorem qt_isTiling_αQ {X : Set (Tile S.A)} (hX : S.IsTiling X) :
    (S.SQ hS hD hst).IsTiling (S.αQ hS hD hst X) :=
  LEqv.isTiling_lmap _ (CutSys.isTiling_pmap _ hX)

theorem qt_mk_eq {p q : (S.cutSys hS hD hst).Pc} :
    Quotient.mk (S.pieceEqv hS hD hst).r p = Quotient.mk (S.pieceEqv hS hD hst).r q ↔
      S.pcRel hS hD hst p q :=
  Quotient.eq

/-- Stably equivalent tilings have the same image. -/
theorem αQ_eq_of_sEq {X Y : Set (Tile S.A)} (hX : X ∈ S.Ω) (hY : Y ∈ S.Ω) (h : S.SEq β X Y) :
    S.αQ hS hD hst X = S.αQ hS hD hst Y := by
  suffices key : ∀ X Y : Set (Tile S.A), X ∈ S.Ω → Y ∈ S.Ω → S.SEq β X Y →
      S.αQ hS hD hst X ⊆ S.αQ hS hD hst Y from
    (key X Y hX hY h).antisymm (key Y X hY hX (S.sEq_symm hS h))
  intro X Y hX hY h π hπ
  obtain ⟨p, hp, hpX⟩ := (S.qt_mem_αQ hS hD hst).1 hπ
  have hpl := (S.cutSys hS hD hst).plen_pos p
  have hpb := (S.cutSys hS hD hst).bounds p.1.1 p.1.2 p.2.1
  have hnb := (S.cutSys hS hD hst).bounds p.1.1 _ ((S.cutSys hS hD hst).nxt_mem p)
  have hpn : (S.cutSys hS hD hst).plen p = (S.cutSys hS hD hst).nxt p - p.1.2 := rfl
  obtain ⟨σ, ⟨hσ, hσ1, hσ2⟩, -⟩ := hY.1 (π.pos + (S.cutSys hS hD hst).plen p / 2)
  have hσl : S.right σ = σ.pos + S.len σ.type := rfl
  have hRR : S.RR β (p.1.1, p.1.2 + (S.cutSys hS hD hst).plen p / 2)
      (σ.type, π.pos + (S.cutSys hS hD hst).plen p / 2 - σ.pos) := by
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      S.shift (π.pos + (S.cutSys hS hD hst).plen p / 2) X, S.shift_mem_Ω _ hX,
      S.shift (π.pos + (S.cutSys hS hD hst).plen p / 2) Y, S.shift_mem_Ω _ hY,
      S.sEq_shift hS h _, ?_, ?_⟩
    · show (⟨p.1.1, -(p.1.2 + (S.cutSys hS hD hst).plen p / 2) +
        (π.pos + (S.cutSys hS hD hst).plen p / 2)⟩ : Tile S.A) ∈ X
      convert hpX using 2
      ring
    · show (⟨σ.type, -(π.pos + (S.cutSys hS hD hst).plen p / 2 - σ.pos) +
        (π.pos + (S.cutSys hS hD hst).plen p / 2)⟩ : Tile S.A) ∈ Y
      convert hσ using 2
      ring
  obtain ⟨q, hqb, hq1, hq2, hoff⟩ := (S.qt_rb_piece hS hD hst (Relation.EqvGen.rel _ _ hRR)).1 p
    rfl (by simp only; linarith) (by simp only; linarith)
  have hpq : S.pcRel hS hD hst p q :=
    S.qt_pcRel_of_rb hS hD hst (Relation.EqvGen.rel _ _ hRR) p q rfl (by linarith)
      (by linarith) hqb hq1 hq2
  apply (S.qt_mem_αQ hS hD hst).2
  refine ⟨q, ?_, ?_⟩
  · rw [← hp]
    exact ((S.qt_mk_eq hS hD hst).2 hpq).symm
  · simp only at hoff hqb
    convert hσ using 1
    exact Tile.ext hqb (by simp only; linarith)

/-- Dense coincidence of the images implies dense coincidence (Lemma epsilon). -/
theorem dCoin_of_αQ {X Y : Set (Tile S.A)} (hX : X ∈ S.Ω) (hY : Y ∈ S.Ω)
    (h : (S.SQ hS hD hst).DCoin (S.αQ hS hD hst X) (S.αQ hS hD hst Y)) : S.DCoin X Y := by
  obtain ⟨ε₀, hε₀, heps⟩ := S.exists_eps hS hD
  intro s _ ε hε
  obtain ⟨t, -, ht, hc⟩ := h s (Set.mem_univ s) (ε / 2) (half_pos hε)
  obtain ⟨n, hn⟩ := hc
  have hX' : (S.Ψ^[n]) (S.shift t X) ∈ S.Ω := S.Ψ_iterate_mem_Ω (S.shift_mem_Ω t hX) n
  have hY' : (S.Ψ^[n]) (S.shift t Y) ∈ S.Ω := S.Ψ_iterate_mem_Ω (S.shift_mem_Ω t hY) n
  have hB : (S.SQ hS hD hst).B0 (S.αQ hS hD hst ((S.Ψ^[n]) (S.shift t X))) =
      (S.SQ hS hD hst).B0 (S.αQ hS hD hst ((S.Ψ^[n]) (S.shift t Y))) := by
    rw [S.qt_αQ_Ψ_iterate hS hD hst, S.αQ_shift hS hD hst, S.qt_αQ_Ψ_iterate hS hD hst,
      S.αQ_shift hS hD hst]
    exact hn
  obtain ⟨π, ⟨hπ, hπ1, hπ2⟩, -⟩ := S.qt_isTiling_αQ hS hD hst hX'.1 0
  have hπY : π ∈ S.αQ hS hD hst ((S.Ψ^[n]) (S.shift t Y)) := by
    have : π ∈ (S.SQ hS hD hst).B0 (S.αQ hS hD hst ((S.Ψ^[n]) (S.shift t X))) :=
      ⟨hπ, hπ1, hπ2.le⟩
    rw [hB] at this
    exact this.1
  obtain ⟨p, hp, hpX⟩ := (S.qt_mem_αQ hS hD hst).1 hπ
  obtain ⟨q, hq, hqY⟩ := (S.qt_mem_αQ hS hD hst).1 hπY
  have hpq : S.pcRel hS hD hst p q := (S.qt_mk_eq hS hD hst).1 (hp.trans hq.symm)
  obtain ⟨hlen, hrb⟩ := S.gluing hS hD hst hpq
  have hlenπ : (S.SQ hS hD hst).right π = π.pos + (S.cutSys hS hD hst).plen p := by
    show π.pos + (S.SQ hS hD hst).len π.type = _
    rw [← hp]
    rfl
  have hipos : 0 < S.infl ^ n := pow_pos S.infl_pos n
  have hpb := (S.cutSys hS hD hst).bounds p.1.1 p.1.2 p.2.1
  have hnb := (S.cutSys hS hD hst).bounds p.1.1 _ ((S.cutSys hS hD hst).nxt_mem p)
  have hpn : (S.cutSys hS hD hst).plen p = (S.cutSys hS hD hst).nxt p - p.1.2 := rfl
  have hqb := (S.cutSys hS hD hst).bounds q.1.1 q.1.2 q.2.1
  set e := min ((S.SQ hS hD hst).right π) (ε / 4 * S.infl ^ n) / 2 with he
  have he0 : 0 < e := by
    have : 0 < ε / 4 * S.infl ^ n := by positivity
    rw [he]
    have := lt_min hπ2 this
    linarith
  have he1 : e < (S.SQ hS hD hst).right π := by
    have := min_le_left ((S.SQ hS hD hst).right π) (ε / 4 * S.infl ^ n)
    rw [he]; linarith
  have he2 : e ≤ ε / 8 * S.infl ^ n := by
    have := min_le_right ((S.SQ hS hD hst).right π) (ε / 4 * S.infl ^ n)
    rw [he]; linarith
  have ho0 : 0 < e - π.pos := by linarith
  have ho1 : e - π.pos < (S.cutSys hS hD hst).plen p := by linarith
  have hR := hrb (e - π.pos) ho0 ho1
  have hInR : S.InRange (p.1.1, p.1.2 + (e - π.pos)) :=
    ⟨by simp only; linarith, by simp only; linarith⟩
  have hmX : (⟨(p.1.1, p.1.2 + (e - π.pos)).1, -(p.1.1, p.1.2 + (e - π.pos)).2⟩ : Tile S.A) ∈
      S.shift e ((S.Ψ^[n]) (S.shift t X)) := by
    show (⟨p.1.1, -(p.1.2 + (e - π.pos)) + e⟩ : Tile S.A) ∈ (S.Ψ^[n]) (S.shift t X)
    convert hpX using 2
    ring
  have hmY : (⟨(q.1.1, q.1.2 + (e - π.pos)).1, -(q.1.1, q.1.2 + (e - π.pos)).2⟩ : Tile S.A) ∈
      S.shift e ((S.Ψ^[n]) (S.shift t Y)) := by
    show (⟨q.1.1, -(q.1.2 + (e - π.pos)) + e⟩ : Tile S.A) ∈ (S.Ψ^[n]) (S.shift t Y)
    convert hqY using 2
    ring
  have hdc := heps _ _ hR hInR _ (S.shift_mem_Ω e hX') _ (S.shift_mem_Ω e hY') hmX hmY
  set r₀ := min ε₀ (ε / 4 * S.infl ^ n) / 2 with hr₀
  have hr₀0 : 0 < r₀ := by
    have : 0 < ε / 4 * S.infl ^ n := by positivity
    rw [hr₀]
    have := lt_min hε₀ this
    linarith
  have hr₀1 : r₀ < ε₀ := by
    have := min_le_left ε₀ (ε / 4 * S.infl ^ n)
    rw [hr₀]; linarith
  have hr₀2 : 2 * r₀ ≤ ε / 4 * S.infl ^ n := by
    have := min_le_right ε₀ (ε / 4 * S.infl ^ n)
    rw [hr₀]; linarith
  obtain ⟨r, hr, hrr, hcr⟩ := hdc r₀ ⟨hr₀0, hr₀1⟩ r₀ hr₀0
  have hc1 := (coinPt_shift e r).1 hcr
  rw [show r + e = S.infl ^ n * ((r + e) / S.infl ^ n) by field_simp,
    coinPt_Ψ_iterate, coinPt_shift] at hc1
  refine ⟨(r + e) / S.infl ^ n + t, Set.mem_univ _, ?_, hc1⟩
  have hr2 : r < 2 * r₀ := by
    have := (abs_lt.1 hrr).2
    linarith
  have hre : (r + e) / S.infl ^ n < ε / 2 := by
    rw [div_lt_iff₀ hipos]
    nlinarith [hr.1]
  have hre0 : 0 < (r + e) / S.infl ^ n := div_pos (by linarith [hr.1]) hipos
  rw [abs_lt] at ht ⊢
  constructor <;> linarith [ht.1, ht.2]

theorem qt_cut_mem_ZB (p : (S.cutSys hS hD hst).Pc) : p.1.2 ∈ ZB β :=
  S.cuts_mem_ZB hS ((S.mem_cutSys hS hD hst).1 p.2.1)

/-- The closure of the internal coordinates of the pieces of a class. -/
theorem qt_closure {X : Set (Tile S.A)} (hX : X ∈ S.Ω) {x : ℝ} {ω : Intl β}
    (hx : S.IsAddr β X x ω) (k : (S.SQ hS hD hst).A) :
    closure ((fun u => intl β (u - x) - ω) ''
        {u | (⟨k, u⟩ : Tile (S.SQ hS hD hst).A) ∈ S.αQ hS hD hst X}) =
      closure (⋃ p ∈ {p : (S.cutSys hS hD hst).Pc | Quotient.mk (S.pieceEqv hS hD hst).r p = k},
        (fun w => w + intl β p.1.2) '' S.win β p.1.1) := by
  apply Set.Subset.antisymm
  · apply closure_mono
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨p, hp, hpX⟩ := (S.qt_mem_αQ hS hD hst).1 hu
    have h1 := hx _ hpX
    simp only [Set.mem_iUnion]
    refine ⟨p, hp, _, h1.2, ?_⟩
    have hc := S.qt_cut_mem_ZB hS hD hst p
    have e : u - x = (u - p.1.2 - x) + p.1.2 := by ring
    simp only at h1 ⊢
    rw [e, intl_add h1.1 hc]
    abel
  · apply closure_minimal _ isClosed_closure
    simp only [Set.iUnion_subset_iff]
    intro p hp
    rw [← closure_addr hS hX hx p.1.1]
    refine (image_closure_subset_closure_image (continuous_add_const _)).trans (closure_mono ?_)
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    have h1 := (hx _ hv).1
    have hc := S.qt_cut_mem_ZB hS hD hst p
    refine ⟨v + p.1.2, (S.qt_mem_αQ hS hD hst).2 ⟨p, hp, ?_⟩, ?_⟩
    · simp only [add_sub_cancel_right]
      exact hv
    · simp only at h1 ⊢
      have e : v + p.1.2 - x = (v - x) + p.1.2 := by ring
      rw [e, intl_add h1 hc]
      abel

theorem qt_win_eq {X : Set (Tile S.A)} (hX : X ∈ S.Ω) {x : ℝ} {ω ω' : Intl β}
    (hx : S.IsAddr β X x ω) (hx' : (S.SQ hS hD hst).IsAddr β (S.αQ hS hD hst X) x ω')
    (k : (S.SQ hS hD hst).A) :
    (S.SQ hS hD hst).win β k = (fun w => w + (ω - ω')) ''
      closure (⋃ p ∈ {p : (S.cutSys hS hD hst).Pc | Quotient.mk (S.pieceEqv hS hD hst).r p = k},
        (fun w => w + intl β p.1.2) '' S.win β p.1.1) := by
  rw [← closure_addr (S.isPisotOver_SQ hS hD hst) (S.αQ_mem_Ω hS hD hst hX) hx' k,
    ← S.qt_closure hS hD hst hX hx k]
  have e : (fun w => w + (ω - ω')) = ⇑(Homeomorph.addRight (ω - ω')) := rfl
  rw [e, Homeomorph.image_closure, Set.image_image]
  congr 1
  apply Set.image_congr
  intro u _
  simp only [Homeomorph.coe_addRight]
  abel

theorem qt_D {X Y : Set (Tile S.A)} (hX : X ∈ S.Ω) (hY : Y ∈ S.Ω) {x y : ℝ}
    {ω ω' η η' : Intl β} (h1 : S.IsAddr β X x ω)
    (h2 : (S.SQ hS hD hst).IsAddr β (S.αQ hS hD hst X) x ω') (h3 : S.IsAddr β Y y η)
    (h4 : (S.SQ hS hD hst).IsAddr β (S.αQ hS hD hst Y) y η') : ω - ω' = η - η' := by
  have hSQ := S.isPisotOver_SQ hS hD hst
  have eX := S.qt_win_eq hS hD hst hX h1 h2 (S.SQ hS hD hst).seedA
  have eY := S.qt_win_eq hS hD hst hY h3 h4 (S.SQ hS hD hst).seedA
  have hδ : ∀ w ∈ (S.SQ hS hD hst).win β (S.SQ hS hD hst).seedA,
      ∃ w' ∈ (S.SQ hS hD hst).win β (S.SQ hS hD hst).seedA,
        ‖w + ((η - η') - (ω - ω')) - w'‖ ≤ 0 := by
    intro w hw
    refine ⟨w + ((η - η') - (ω - ω')), ?_, by simp⟩
    rw [eX] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    rw [eY]
    refine ⟨v, hv, ?_⟩
    show v + (η - η') = v + (ω - ω') + ((η - η') - (ω - ω'))
    abel
  have := norm_le_of_add_mem_thickening hSQ (isCompact_win hSQ _) ⟨0, zero_mem_win_seed⟩ hδ
  have h0 := norm_le_zero_iff.1 this
  exact (sub_eq_zero.1 h0).symm

theorem qt_base {X : Set (Tile S.A)} (hX : X ∈ S.Ω) {x x' : ℝ} {ω ω' : Intl β}
    (h1 : S.IsAddr β X x ω) (h2 : (S.SQ hS hD hst).IsAddr β (S.αQ hS hD hst X) x' ω') :
    x' - x ∈ ZB β := by
  obtain ⟨τ, ⟨hτ, -, -⟩, -⟩ := hX.1 0
  have hm : (⟨Quotient.mk (S.pieceEqv hS hD hst).r ((S.cutSys hS hD hst).first τ.type), τ.pos⟩ :
      Tile (S.SQ hS hD hst).A) ∈ S.αQ hS hD hst X := by
    refine (S.qt_mem_αQ hS hD hst).2 ⟨(S.cutSys hS hD hst).first τ.type, rfl, ?_⟩
    show (⟨τ.type, τ.pos - 0⟩ : Tile S.A) ∈ X
    rw [sub_zero]
    exact hτ
  have e : x' - x = (τ.pos - x) - (τ.pos - x') := by ring
  rw [e]
  exact sub_mem (h1 τ hτ).1 (h2 _ hm).1

/-- Addresses are transported by `αQ` (up to a constant shift of the internal coordinate). -/
theorem sameAddr_αQ_iff {X Y : Set (Tile S.A)} (hX : X ∈ S.Ω) (hY : Y ∈ S.Ω) :
    (S.SQ hS hD hst).SameAddr β (S.αQ hS hD hst X) (S.αQ hS hD hst Y) ↔ S.SameAddr β X Y := by
  have hSQ := S.isPisotOver_SQ hS hD hst
  constructor
  · rintro ⟨x', ω', h1, h2⟩
    obtain ⟨x, ω, hx⟩ := exists_isAddr hS hX
    obtain ⟨y, η, hy⟩ := exists_isAddr hS hY
    have hx' := isAddr_rebase hx (S.qt_base hS hD hst hX hx h1)
    have hy' := isAddr_rebase hy (S.qt_base hS hD hst hY hy h2)
    rw [add_sub_cancel] at hx' hy'
    have e := S.qt_D hS hD hst hX hY hx' h1 hy' h2
    rw [sub_left_inj] at e
    exact ⟨x', _, hx', e ▸ hy'⟩
  · rintro ⟨x, ω, h1, h2⟩
    obtain ⟨x₁, ω₁, hx⟩ := exists_isAddr hSQ (S.αQ_mem_Ω hS hD hst hX)
    obtain ⟨y₁, η₁, hy⟩ := exists_isAddr hSQ (S.αQ_mem_Ω hS hD hst hY)
    have hx' := isAddr_rebase hx (neg_mem (S.qt_base hS hD hst hX h1 hx))
    have hy' := isAddr_rebase hy (neg_mem (S.qt_base hS hD hst hY h2 hy))
    rw [neg_sub, add_sub_cancel] at hx' hy'
    have e := S.qt_D hS hD hst hX hY h1 hx' h2 hy'
    rw [sub_right_inj] at e
    exact ⟨x, _, hx', e ▸ hy'⟩

/-- Barge, arXiv:1403.7826, Theorem 3.9: stable equivalence is trivial on the quotient. -/
theorem SQ_trivial : ∀ X ∈ (S.SQ hS hD hst).Ω, ∀ Y ∈ (S.SQ hS hD hst).Ω,
    (S.SQ hS hD hst).SEq β X Y → X = Y := by
  intro X hX Y hY hXY
  obtain ⟨X', hX', rfl⟩ := S.αQ_surj hS hD hst hX
  obtain ⟨Y', hY', rfl⟩ := S.αQ_surj hS hD hst hY
  exact S.αQ_eq_of_sEq hS hD hst hX' hY'
    ⟨(S.sameAddr_αQ_iff hS hD hst hX' hY').1 hXY.1, S.dCoin_of_αQ hS hD hst hX' hY' hXY.2⟩

theorem not_rank1_SQ (h : ¬ S.Rank1 β) : ¬ (S.SQ hS hD hst).Rank1 β := by
  intro hR
  apply h
  intro X hX Y hY hXY
  exact S.dCoin_of_αQ hS hD hst hX hY (hR _ (S.αQ_mem_Ω hS hD hst hX) _
    (S.αQ_mem_Ω hS hD hst hY) ((S.sameAddr_αQ_iff hS hD hst hX hY).2 hXY))

theorem qt_fp_pcRel {a b : S.A} (h : S.FP β a b) :
    S.pcRel hS hD hst ((S.cutSys hS hD hst).first a) ((S.cutSys hS hD hst).first b) := by
  obtain ⟨δ, hδ, hr⟩ := h
  have h1 := (S.cutSys hS hD hst).plen_pos ((S.cutSys hS hD hst).first a)
  have h2 := (S.cutSys hS hD hst).plen_pos ((S.cutSys hS hD hst).first b)
  set s := min δ (min ((S.cutSys hS hD hst).plen ((S.cutSys hS hD hst).first a))
    ((S.cutSys hS hD hst).plen ((S.cutSys hS hD hst).first b))) / 2 with hs
  have hs0 : 0 < s := by
    have := lt_min hδ (lt_min h1 h2)
    rw [hs]; linarith
  have m1 := min_le_left δ (min ((S.cutSys hS hD hst).plen ((S.cutSys hS hD hst).first a))
    ((S.cutSys hS hD hst).plen ((S.cutSys hS hD hst).first b)))
  have m2 := min_le_right δ (min ((S.cutSys hS hD hst).plen ((S.cutSys hS hD hst).first a))
    ((S.cutSys hS hD hst).plen ((S.cutSys hS hD hst).first b)))
  have m3 := min_le_left ((S.cutSys hS hD hst).plen ((S.cutSys hS hD hst).first a))
    ((S.cutSys hS hD hst).plen ((S.cutSys hS hD hst).first b))
  have m4 := min_le_right ((S.cutSys hS hD hst).plen ((S.cutSys hS hD hst).first a))
    ((S.cutSys hS hD hst).plen ((S.cutSys hS hD hst).first b))
  refine ⟨s, hs0, by rw [hs]; linarith, by rw [hs]; linarith, ?_⟩
  show S.RB β (a, 0 + s) (b, 0 + s)
  rw [zero_add]
  exact hr s hs0 (by rw [hs]; linarith)

theorem qt_lp_pcRel {a b : S.A} (h : S.LP β a b) (p q : (S.cutSys hS hD hst).Pc)
    (hpa : p.1.1 = a) (hpn : (S.cutSys hS hD hst).nxt p = S.len a) (hqb : q.1.1 = b)
    (hqn : (S.cutSys hS hD hst).nxt q = S.len b) : S.pcRel hS hD hst p q := by
  obtain ⟨δ, hδ, hr⟩ := h
  have h1 := (S.cutSys hS hD hst).plen_pos p
  have h2 := (S.cutSys hS hD hst).plen_pos q
  have e1 : (S.cutSys hS hD hst).plen p = (S.cutSys hS hD hst).nxt p - p.1.2 := rfl
  have e2 : (S.cutSys hS hD hst).plen q = (S.cutSys hS hD hst).nxt q - q.1.2 := rfl
  set s := min δ (min ((S.cutSys hS hD hst).plen p) ((S.cutSys hS hD hst).plen q)) / 2 with hs
  have hs0 : 0 < s := by
    have := lt_min hδ (lt_min h1 h2)
    rw [hs]; linarith
  have m1 := min_le_left δ (min ((S.cutSys hS hD hst).plen p) ((S.cutSys hS hD hst).plen q))
  have m2 := min_le_right δ (min ((S.cutSys hS hD hst).plen p) ((S.cutSys hS hD hst).plen q))
  have m3 := min_le_left ((S.cutSys hS hD hst).plen p) ((S.cutSys hS hD hst).plen q)
  have m4 := min_le_right ((S.cutSys hS hD hst).plen p) ((S.cutSys hS hD hst).plen q)
  exact S.qt_pcRel_of_rb hS hD hst (hr s hs0 (by rw [hs]; linarith)) p q hpa
    (by rw [hs]; linarith) (by linarith) hqb (by rw [hs]; linarith) (by linarith)

/-- The initial letter map of the quotient is eventually constant if the initial pieces become
related. -/
theorem iec_SQ (h : ∃ n : ℕ, ∀ a b : S.A,
    S.FP β ((firstL (S := S))^[n] a) ((firstL (S := S))^[n] b)) : (S.SQ hS hD hst).IEC := by
  obtain ⟨n, hn⟩ := h
  have step : ∀ r : S.A, firstL (S := S.SQ hS hD hst)
      (Quotient.mk (S.pieceEqv hS hD hst).r ((S.cutSys hS hD hst).first r)) =
      Quotient.mk (S.pieceEqv hS hD hst).r ((S.cutSys hS hD hst).first (firstL (S := S) r)) := by
    intro r
    rw [← qt_firstL_first]
    exact LEqv.firstL_lquot _ _
  have key : ∀ (m : ℕ) (r : S.A), (firstL (S := S.SQ hS hD hst))^[m]
      (Quotient.mk (S.pieceEqv hS hD hst).r ((S.cutSys hS hD hst).first r)) =
      Quotient.mk (S.pieceEqv hS hD hst).r
        ((S.cutSys hS hD hst).first ((firstL (S := S))^[m] r)) := by
    intro m
    induction m with
    | zero => intro r; rfl
    | succ m ih =>
      intro r
      rw [Function.iterate_succ_apply (firstL (S := S))]
      exact (Function.iterate_succ_apply (firstL (S := S.SQ hS hD hst)) m _).trans
        ((congrArg ((firstL (S := S.SQ hS hD hst))^[m]) (step r)).trans (ih _))
  refine ⟨n, Quotient.mk (S.pieceEqv hS hD hst).r
    ((S.cutSys hS hD hst).first ((firstL (S := S))^[n] (Classical.arbitrary S.A))), fun k => ?_⟩
  obtain ⟨p, rfl⟩ := Quotient.exists_rep k
  obtain ⟨r, hr⟩ := S.exists_pcRel_first hS hD hst p
  have e : (⟦p⟧ : (S.SQ hS hD hst).A) =
      Quotient.mk (S.pieceEqv hS hD hst).r ((S.cutSys hS hD hst).first r) :=
    (S.qt_mk_eq hS hD hst).2 hr
  rw [e, key]
  exact (S.qt_mk_eq hS hD hst).2 (S.qt_fp_pcRel hS hD hst (hn r _))

/-- The terminal letter map of the quotient is injective if a power of `t` fixes the terminal
pieces up to `R̄`. -/
theorem tinj_SQ (h : ∃ n : ℕ, 0 < n ∧ ∀ a : S.A, S.LP β ((lastL (S := S))^[n] a) a) :
    (S.SQ hS hD hst).TInj := by
  obtain ⟨n, hn, hl⟩ := h
  have step : ∀ q : (S.cutSys hS hD hst).Pc, (S.cutSys hS hD hst).nxt q = S.len q.1.1 →
      ∃ q' : (S.cutSys hS hD hst).Pc, q'.1.1 = lastL (S := S) q.1.1 ∧
        (S.cutSys hS hD hst).nxt q' = S.len q'.1.1 ∧
        lastL (S := S.SQ hS hD hst) (Quotient.mk (S.pieceEqv hS hD hst).r q) =
          Quotient.mk (S.pieceEqv hS hD hst).r q' := by
    intro q hq
    obtain ⟨h1, h2⟩ := qt_lastL_last (S.cutSys hS hD hst) q hq
    exact ⟨lastL (S := (S.cutSys hS hD hst).refine) q, h1, by rw [h2, h1],
      LEqv.lastL_lquot _ _⟩
  have key : ∀ (m : ℕ) (q : (S.cutSys hS hD hst).Pc),
      (S.cutSys hS hD hst).nxt q = S.len q.1.1 →
      ∃ q' : (S.cutSys hS hD hst).Pc, q'.1.1 = (lastL (S := S))^[m] q.1.1 ∧
        (S.cutSys hS hD hst).nxt q' = S.len q'.1.1 ∧
        (lastL (S := S.SQ hS hD hst))^[m] (Quotient.mk (S.pieceEqv hS hD hst).r q) =
          Quotient.mk (S.pieceEqv hS hD hst).r q' := by
    intro m
    induction m with
    | zero => intro q hq; exact ⟨q, rfl, hq, rfl⟩
    | succ m ih =>
      intro q hq
      obtain ⟨q1, e1, n1, h1⟩ := step q hq
      obtain ⟨q2, e2, n2, h2⟩ := ih q1 n1
      refine ⟨q2, by rw [e2, e1, Function.iterate_succ_apply], n2, ?_⟩
      exact (Function.iterate_succ_apply (lastL (S := S.SQ hS hD hst)) m _).trans
        ((congrArg ((lastL (S := S.SQ hS hD hst))^[m]) h1).trans h2)
  have hfix : ∀ k : (S.SQ hS hD hst).A, (lastL (S := S.SQ hS hD hst))^[n] k = k := by
    intro k
    obtain ⟨p, rfl⟩ := Quotient.exists_rep k
    obtain ⟨t, q, hqt, hqn, hpq⟩ := S.exists_pcRel_last hS hD hst p
    have e : (⟦p⟧ : (S.SQ hS hD hst).A) = Quotient.mk (S.pieceEqv hS hD hst).r q :=
      (S.qt_mk_eq hS hD hst).2 hpq
    rw [e]
    obtain ⟨q', e', n', h'⟩ := key n q (by rw [hqt]; exact hqn)
    rw [h']
    exact (S.qt_mk_eq hS hD hst).2 (S.qt_lp_pcRel hS hD hst (hl q.1.1) q' q e' (by rw [n', e']) rfl
      (by rw [hqt]; exact hqn))
  intro k₁ k₂ hk
  have : (lastL (S := S.SQ hS hD hst))^[n] k₁ = (lastL (S := S.SQ hS hD hst))^[n] k₂ := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hk]
  rwa [hfix, hfix] at this

/-- The final contradiction (Barge, arXiv:1403.7826, Theorem 3.12, mirrored; Barge, Theorem 18). -/
theorem false_of_quotient (hr : ¬ S.Rank1 β)
    (hi : ∃ n : ℕ, ∀ a b : S.A, S.FP β ((firstL (S := S))^[n] a) ((firstL (S := S))^[n] b))
    (ht : ∃ n : ℕ, 0 < n ∧ ∀ a : S.A, S.LP β ((lastL (S := S))^[n] a) a) : False := by
  obtain ⟨X, hX, Y, hY, hne, hXY⟩ := (S.SQ hS hD hst).exists_ne_sEq (S.isPisotOver_SQ hS hD hst)
    (S.iec_SQ hS hD hst hi) (S.tinj_SQ hS hD hst ht) (S.not_rank1_SQ hS hD hst hr)
  exact hne (S.SQ_trivial hS hD hst X hX Y hY hXY)

end TSubst

end

end GelfondSarnak.Barge
