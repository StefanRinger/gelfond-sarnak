import GelfondSarnak.PisotNumeration.CRankStatement
import GelfondSarnak.Pisot.FrameExists
import GelfondSarnak.Pisot.Finiteness
import GelfondSarnak.Pisot.CommonUpper

/-!
# Rank objects of the legal language (Section `c:ranks`)

Paper, Appendix `pisot.tex`, Section `c:ranks`: the combinatorics of the ordered rank objects
`crankObjs β m a i` (`CRankStatement.lean`).

* `crank_rank` (c:rank-value): the object of rank `u` (from any cap) has
  `u = b + ∑_i d_i G_i` ("At a first differing position `i`, every smaller digit returns to cap
  one and accounts for exactly `G_i` completions");
* `crank_split`: the relative rank of the continuation after a high word ("also for the relative
  rank of continuations from an arbitrary cap");
* `crank_agree`: if the cylinder of an object from the cap `a₁` lies in `[0, a₂)`, `a₂ ≤ a₁`, then
  it is the object of the same rank from `a₂` (proof of `c:rank-reading`: "the cylinder of that
  lower word and every preceding cylinder are wholly inside `[0,a)` [...] Their terminal caps are
  the same");
* `crank_lead_zero`, `crank_obj_pad`: leading zeros preserve ranks and scores;
* `crank_G_ge`: `G_i ≥ i + 1`, so the rank object `crankObjOf β m v` exists.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

/-! ### Concatenated blocks -/

section Blocks

variable {α : Type} (f : ℕ → List α)

theorem crank_fm_len_succ (j : ℕ) :
    ((List.range (j + 1)).flatMap f).length =
      ((List.range j).flatMap f).length + (f j).length := by
  rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton]

theorem crank_fm_len_mono {j N : ℕ} (h : j ≤ N) :
    ((List.range j).flatMap f).length ≤ ((List.range N).flatMap f).length := by
  induction N with
  | zero => rw [Nat.le_zero.1 h]
  | succ N ih =>
    rcases Nat.lt_or_ge j (N + 1) with h' | h'
    · rw [crank_fm_len_succ]; exact (ih (by omega)).trans (Nat.le_add_right _ _)
    · rw [show j = N + 1 by omega]

theorem crank_fm_get_of {N j u : ℕ} (hj : j < N) (hu : u < (f j).length) :
    ((List.range N).flatMap f)[((List.range j).flatMap f).length + u]? = (f j)[u]? := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_or_ge j N with h' | h'
    · have hlt : ((List.range j).flatMap f).length + u < ((List.range N).flatMap f).length := by
        have := crank_fm_len_mono f (show j + 1 ≤ N by omega)
        rw [crank_fm_len_succ] at this; omega
      rw [List.getElem?_append_left hlt, ih h']
    · have hjN : j = N := by omega
      subst hjN
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

theorem crank_fm_get_inv {N u : ℕ} {o : α} (h : ((List.range N).flatMap f)[u]? = some o) :
    ∃ j < N, ∃ u' < (f j).length,
      u = ((List.range j).flatMap f).length + u' ∧ (f j)[u']? = some o := by
  induction N with
  | zero => simp at h
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton] at h
    rcases Nat.lt_or_ge u ((List.range N).flatMap f).length with h' | h'
    · rw [List.getElem?_append_left h'] at h
      obtain ⟨j, hj, u', hu', rfl, h2⟩ := ih h
      exact ⟨j, by omega, u', hu', rfl, h2⟩
    · rw [List.getElem?_append_right h'] at h
      refine ⟨N, by omega, u - ((List.range N).flatMap f).length, ?_, by omega, h⟩
      by_contra hc
      push Not at hc
      rw [List.getElem?_eq_none hc] at h
      exact absurd h (by simp)

end Blocks

/-! ### The object lists -/

variable {β : ℝ} {m : ℝ → ℕ}

/-- The block of objects with the first digit `j`. -/
def crankBlk (β : ℝ) (m : ℝ → ℕ) (a : ℝ) (i j : ℕ) : List CRankObj :=
  (crankObjs β m (capStep β a j) i).map fun o => (j :: o.1, o.2)

theorem crankObjs_zero (a : ℝ) :
    crankObjs β m a 0 = (List.range (m a)).map fun b => ([], a, b) := rfl

theorem crankObjs_succ (a : ℝ) (i : ℕ) :
    crankObjs β m a (i + 1) = (List.range ⌈β * a⌉₊).flatMap (crankBlk β m a i) := rfl

theorem crank_capStep_one {a : ℝ} {j j' : ℕ} (hj : (j : ℝ) < β * a) (hj' : j' < j) :
    capStep β a j' = 1 := by
  unfold capStep
  apply min_eq_left
  have : (j' : ℝ) + 1 ≤ j := by exact_mod_cast hj'
  linarith

/-- The objects before the block `j < βa` number `j·G_i`. -/
theorem crank_offset {a : ℝ} {i j : ℕ} (hj : (j : ℝ) < β * a) :
    ((List.range j).flatMap (crankBlk β m a i)).length = j * crankG β m i := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj' : (j : ℝ) < β * a := by push_cast at hj; linarith
    rw [crank_fm_len_succ, ih hj', crankBlk, List.length_map,
      crank_capStep_one hj (Nat.lt_succ_self j)]
    unfold crankG
    ring

theorem crank_blk_get {a : ℝ} {i j u' : ℕ} {o : CRankObj}
    (h : (crankBlk β m a i j)[u']? = some o) :
    ∃ o', (crankObjs β m (capStep β a j) i)[u']? = some o' ∧ o = (j :: o'.1, o'.2) := by
  rw [crankBlk, List.getElem?_map] at h
  obtain ⟨o', ho', rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨o', ho', rfl⟩

/-- Every object is a legal word of the right length with its terminal cap and a copy. -/
theorem crank_mem : ∀ (i : ℕ) (a : ℝ) (o : CRankObj), o ∈ crankObjs β m a i →
    o.1.length = i ∧ LegalFrom β a o.1 ∧ o.2.1 = capAfter β a o.1 ∧ o.2.2 < m o.2.1
  | 0, a, o, h => by
    rw [crankObjs_zero, List.mem_map] at h
    obtain ⟨b, hb, rfl⟩ := h
    exact ⟨rfl, trivial, rfl, List.mem_range.1 hb⟩
  | i + 1, a, o, h => by
    rw [crankObjs_succ, List.mem_flatMap] at h
    obtain ⟨j, hj, ho⟩ := h
    rw [crankBlk, List.mem_map] at ho
    obtain ⟨o', ho', rfl⟩ := ho
    obtain ⟨h1, h2, h3, h4⟩ := crank_mem i _ o' ho'
    exact ⟨by simp [h1], ⟨Nat.lt_ceil.1 (List.mem_range.1 hj), h2⟩, h3, h4⟩

/-- `∑_k d_k G_{n−1−k}` for a high-first word. -/
def crankRankW (β : ℝ) (m : ℝ → ℕ) : List ℕ → ℕ
  | [] => 0
  | j :: w => j * crankG β m w.length + crankRankW β m w

/-- Paper: c:rank-value. The object of rank `u` (from any cap) has
`u = b + ∑_i d_i G_i`. -/
theorem crank_rank : ∀ (i : ℕ) (a : ℝ) (u : ℕ) (o : CRankObj),
    (crankObjs β m a i)[u]? = some o → u = o.2.2 + crankRankW β m o.1
  | 0, a, u, o, h => by
    rw [crankObjs_zero, List.getElem?_map] at h
    rcases Nat.lt_or_ge u (m a) with hu | hu
    · rw [List.getElem?_range hu] at h
      simp only [Option.map_some, Option.some.injEq] at h
      rw [← h]; simp [crankRankW]
    · rw [List.getElem?_eq_none (by simpa using hu)] at h
      simp at h
  | i + 1, a, u, o, h => by
    rw [crankObjs_succ] at h
    obtain ⟨j, hj, u', -, rfl, h2⟩ := crank_fm_get_inv _ h
    obtain ⟨o', ho', rfl⟩ := crank_blk_get h2
    have hlen := (crank_mem i _ o' (List.mem_of_getElem? ho')).1
    rw [crank_offset (Nat.lt_ceil.1 hj), crank_rank i _ u' o' ho']
    simp only [crankRankW, hlen]
    ring

/-- `∑_k d_k G_{|w|−1−k+l}`: the rank contribution of a high word above `l` places. -/
def crankHR (β : ℝ) (m : ℝ → ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | j :: w, l => j * crankG β m (w.length + l) + crankHR β m w l

/-- Paper: c:ranks ("also for the relative rank of continuations from an arbitrary cap"): the
lowest `l` places of the object of rank `u` form the object of the relative rank
`u − ∑_{i ≥ l} d_i G_i` from the cap reached after the high word. -/
theorem crank_split : ∀ (n l : ℕ) (a : ℝ) (u : ℕ) (o : CRankObj),
    (crankObjs β m a (n + l))[u]? = some o →
    ∃ u', (crankObjs β m (capAfter β a (o.1.take n)) l)[u']? = some (o.1.drop n, o.2) ∧
      u = crankHR β m (o.1.take n) l + u'
  | 0, l, a, u, o, h => ⟨u, by simpa [capAfter_nil] using h, by simp [crankHR]⟩
  | n + 1, l, a, u, o, h => by
    rw [show n + 1 + l = (n + l) + 1 by omega, crankObjs_succ] at h
    obtain ⟨j, hj, u'', -, rfl, h2⟩ := crank_fm_get_inv _ h
    obtain ⟨o', ho', rfl⟩ := crank_blk_get h2
    obtain ⟨u', h3, h4⟩ := crank_split n l _ u'' o' ho'
    have hlen := (crank_mem _ _ o' (List.mem_of_getElem? ho')).1
    refine ⟨u', ?_, ?_⟩
    · simpa [List.take_succ_cons, List.drop_succ_cons, capAfter_cons] using h3
    · rw [crank_offset (Nat.lt_ceil.1 hj), h4]
      simp only [List.take_succ_cons, crankHR, List.length_take, hlen,
        show min n (n + l) = n by omega]
      ring

/-- Paper: c:rank-reading (proof). If the cylinder `[val, val + β^{−l}a')` of the object of
rank `u` from the cap `a₁` lies in `[0, a₂)`, `0 < a₂ ≤ a₁ ≤ 1`, then it is also the object of
rank `u` from `a₂` (same word, terminal cap and copy). -/
theorem crank_agree (hβ : 1 < β) : ∀ (l : ℕ) (a₁ a₂ : ℝ) (u : ℕ) (o : CRankObj), 0 < a₂ →
    a₂ ≤ a₁ → a₁ ≤ 1 → (crankObjs β m a₁ l)[u]? = some o →
    hornerR β o.1 + o.2.1 ≤ β ^ l * a₂ → (crankObjs β m a₂ l)[u]? = some o
  | 0, a₁, a₂, u, o, _, h12, _, h, hc => by
    have hmem := crank_mem 0 a₁ o (List.mem_of_getElem? h)
    have ho1 : o.1 = [] := List.eq_nil_of_length_eq_zero hmem.1
    rw [hmem.2.2.1, ho1, hornerR_nil, capAfter_nil, pow_zero, one_mul, zero_add] at hc
    have : a₁ = a₂ := le_antisymm hc h12
    rw [← this]; exact h
  | l + 1, a₁, a₂, u, o, h0, h12, h1, h, hc => by
    have hβ0 : 0 < β := by linarith
    rw [crankObjs_succ] at h
    obtain ⟨j, hj, u', -, rfl, h2⟩ := crank_fm_get_inv _ h
    obtain ⟨o', ho', rfl⟩ := crank_blk_get h2
    have hj1 : (j : ℝ) < β * a₁ := Nat.lt_ceil.1 hj
    obtain ⟨hlen, hleg, hcap, -⟩ := crank_mem l _ o' (List.mem_of_getElem? ho')
    have hcs := capStep_mem hj1
    have hC := capAfter_mem o'.1 _ hcs.1 hcs.2 hleg
    have hcyl := hornerR_add_capAfter_le hβ0.le o'.1 _ hleg
    simp only at hc
    rw [hornerR_cons, hlen] at hc
    rw [hlen] at hcyl
    rw [← hcap] at hC hcyl
    have hH := hornerR_nonneg hβ0.le o'.1
    have hpl : 0 < β ^ l := pow_pos hβ0 l
    have hj2 : (j : ℝ) < β * a₂ := by
      have h3 : (j : ℝ) * β ^ l < β ^ l * (β * a₂) := by
        rw [pow_succ] at hc; nlinarith [hC.1]
      nlinarith
    have hstep : capStep β a₂ j ≤ capStep β a₁ j :=
      min_le_min le_rfl (by nlinarith)
    have hcond : hornerR β o'.1 + o'.2.1 ≤ β ^ l * capStep β a₂ j := by
      unfold capStep
      rw [mul_min_of_nonneg _ _ hpl.le]
      refine le_min ?_ ?_
      · have : β ^ l * capStep β a₁ j ≤ β ^ l * 1 :=
          mul_le_mul_of_nonneg_left hcs.2 hpl.le
        linarith
      · rw [pow_succ] at hc; nlinarith
    have IH := crank_agree hβ l (capStep β a₁ j) (capStep β a₂ j) u' o'
      (capStep_mem hj2).1 hstep hcs.2 ho' hcond
    rw [crankObjs_succ]
    have hj2' : j < ⌈β * a₂⌉₊ := Nat.lt_ceil.2 hj2
    have hlt : u' < (crankBlk β m a₂ l j).length := by
      rw [crankBlk, List.length_map]
      obtain ⟨hh, -⟩ := List.getElem?_eq_some_iff.1 IH
      exact hh
    rw [crank_offset hj1, ← crank_offset (m := m) (i := l) hj2, crank_fm_get_of _ hj2' hlt,
      crankBlk, List.getElem?_map, IH]
    rfl

theorem crank_capStep_one_zero (hβ : 1 < β) : capStep β 1 0 = 1 := by
  unfold capStep; simp only [mul_one, Nat.cast_zero, sub_zero]; exact min_eq_left hβ.le

/-- Leading zeros preserve ranks. -/
theorem crank_lead_zero (hβ : 1 < β) {i v : ℕ} (hv : v < crankG β m i) :
    (crankObjs β m 1 (i + 1))[v]? =
      ((crankObjs β m 1 i)[v]?).map fun o => (0 :: o.1, o.2) := by
  rw [crankObjs_succ]
  have h0 : 0 < ⌈β * 1⌉₊ := Nat.lt_ceil.2 (by simp; linarith)
  have hlt : v < (crankBlk β m 1 i 0).length := by
    rw [crankBlk, List.length_map, crank_capStep_one_zero hβ]; exact hv
  have := crank_fm_get_of (crankBlk β m 1 i) h0 hlt
  simp only [List.range_zero, List.flatMap_nil, List.length_nil, zero_add] at this
  rw [this, crankBlk, List.getElem?_map, crank_capStep_one_zero hβ]

/-- Every reachable cap has objects of every length. -/
theorem crank_len_pos (hβ : 1 < β) (hm : ∀ a ∈ caps β, 0 < m a) :
    ∀ (i : ℕ) (a : ℝ), a ∈ caps β → 0 < (crankObjs β m a i).length
  | 0, a, ha => by simp [crankObjs_zero]; exact hm a ha
  | i + 1, a, ha => by
    have ha' := caps_mem ha
    have h0 : (0 : ℝ) < β * a := by nlinarith
    have h1 : 1 ≤ ⌈β * a⌉₊ := Nat.one_le_iff_ne_zero.2 (by
      intro h; rw [Nat.ceil_eq_zero] at h; linarith)
    rw [crankObjs_succ]
    refine lt_of_lt_of_le ?_ (crank_fm_len_mono _ h1)
    rw [crank_fm_len_succ, crankBlk, List.length_map]
    have hc : capStep β a 0 ∈ caps β :=
      capAfter_mem_caps ha (u := [0]) ⟨by simpa using h0, trivial⟩
    have := crank_len_pos hβ hm i _ hc
    simp only [List.range_zero, List.flatMap_nil, List.length_nil, zero_add]
    exact this

/-- `G_i ≥ i + 1`. -/
theorem crank_G_ge (hβ : 1 < β) (hm : ∀ a ∈ caps β, 0 < m a) : ∀ i : ℕ, i + 1 ≤ crankG β m i
  | 0 => by
    have := crank_len_pos hβ hm 0 1 (one_mem_caps β)
    unfold crankG; omega
  | i + 1 => by
    have ih := crank_G_ge hβ hm i
    have h2 : 2 ≤ ⌈β * 1⌉₊ := by
      have : 1 < ⌈β * 1⌉₊ := Nat.lt_ceil.2 (by simpa using hβ)
      omega
    unfold crankG
    rw [crankObjs_succ]
    refine le_trans ?_ (crank_fm_len_mono _ h2)
    rw [crank_fm_len_succ, crank_fm_len_succ, crankBlk, crankBlk, List.length_map, List.length_map,
      crank_capStep_one_zero hβ]
    have hc : capStep β 1 1 ∈ caps β :=
      capAfter_mem_caps (one_mem_caps β) (u := [1]) ⟨by simpa using hβ, trivial⟩
    have := crank_len_pos hβ hm i _ hc
    unfold crankG at ih
    simp only [List.range_zero, List.flatMap_nil, List.length_nil, zero_add]
    omega

/-- The rank object of `v` is the object of rank `v` of length `v + 1`. -/
theorem crank_objOf_get (hβ : 1 < β) (hm : ∀ a ∈ caps β, 0 < m a) (v : ℕ) :
    (crankObjs β m 1 (v + 1))[v]? = some (crankObjOf β m v) := by
  have h := crank_G_ge hβ hm (v + 1)
  unfold crankG at h
  rw [crankObjOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  rfl

/-- Leading zeros do not change the score: at every length `L ≥ v + 1` the object of rank `v`
has the score of the rank object of `v`. -/
theorem crank_obj_pad (hβ : 1 < β) (hm : ∀ a ∈ caps β, 0 < m a) (bstar : ℝ → ℕ → ℤ) (v : ℕ) :
    ∀ L : ℕ, v + 1 ≤ L → ∃ o, (crankObjs β m 1 L)[v]? = some o ∧
      crankObjScore bstar o = crankObjScore bstar (crankObjOf β m v) := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base => exact ⟨_, crank_objOf_get hβ hm v, rfl⟩
  | succ L hL ih =>
    obtain ⟨o, ho, hs⟩ := ih
    have hv : v < crankG β m L := by have := crank_G_ge hβ hm L; omega
    refine ⟨(0 :: o.1, o.2), by rw [crank_lead_zero hβ hv, ho]; rfl, ?_⟩
    rw [← hs]
    simp [crankObjScore]

end GelfondSarnak.PisotNumeration
