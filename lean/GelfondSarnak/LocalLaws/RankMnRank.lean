import GelfondSarnak.LocalLaws.RankMnCaps

/-!
# Multinacci rank counts and rank objects

Paper: Corollary `c:multinacci` (proof), Section `c:ranks`, standard convention. With the cap
analysis of `RankMnCaps.lean`:

* `mn_objs_succ`: the rank objects of length `i + 1` from `a_t` are those of length `i` from
  `a_0` with the digit `0` in front, followed (if `t + 1 < k`) by those from `a_{t+1}` with the
  digit `1` in front;
* `MnRoot.crankG_eq`: `G_i = mnG k i`;
* `MnRoot.objs_index`, `MnRoot.objs_elem`: the legal word `w` from the state `t` is the object of
  index `mnRankW k w` (and conversely);
* `MnRoot.repr`: unique representation `v = ∑_{i∈e} G_i` by sets `e` with no `k` consecutive
  elements;
* `MnRoot.rankObj`: the rank object of `v` is its representation word, and `z_G(v) = |e|`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset GelfondSarnak.Pisot GelfondSarnak.PisotNumeration

/-! ### Words of exponent sets -/

theorem mnWord_succ (e : Finset ℕ) (L : ℕ) :
    mnWord e (L + 1) = (if L ∈ e then 1 else 0) :: mnWord e L := by
  simp [mnWord, List.range_succ]

theorem mnWord_length (e : Finset ℕ) (L : ℕ) : (mnWord e L).length = L := by
  simp [mnWord]

theorem mnWord_congr {e e' : Finset ℕ} {L : ℕ} (h : ∀ i < L, (i ∈ e ↔ i ∈ e')) :
    mnWord e L = mnWord e' L := by
  unfold mnWord
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_reverse, List.mem_range] at hi
  simp only [h i hi]

theorem mnRankW_mnWord (k : ℕ) (e : Finset ℕ) (L : ℕ) :
    mnRankW k (mnWord e L) = ∑ i ∈ range L, if i ∈ e then mnG k i else 0 := by
  induction L with
  | zero => simp [mnWord, mnRankW]
  | succ L ih =>
    rw [mnWord_succ, mnRankW, mnWord_length, ih, Finset.sum_range_succ]
    split_ifs <;> simp [add_comm]

theorem mnWord_sum (e : Finset ℕ) (L : ℕ) :
    (mnWord e L).sum = ∑ i ∈ range L, if i ∈ e then 1 else 0 := by
  induction L with
  | zero => simp [mnWord]
  | succ L ih =>
    rw [mnWord_succ, List.sum_cons, ih, Finset.sum_range_succ, add_comm]

theorem mnSet_subset (w : List ℕ) : mnSet w ⊆ range w.length := by
  induction w with
  | nil => simp [mnSet]
  | cons d w ih =>
    unfold mnSet
    split_ifs
    · intro i hi
      rw [Finset.mem_insert] at hi
      rw [List.length_cons, Finset.mem_range]
      rcases hi with hi | hi
      · omega
      · have := Finset.mem_range.1 (ih hi)
        omega
    · intro i hi
      have := Finset.mem_range.1 (ih hi)
      rw [List.length_cons, Finset.mem_range]
      omega

theorem mnSet_mnWord (e : Finset ℕ) (L : ℕ) : mnSet (mnWord e L) = e ∩ range L := by
  induction L with
  | zero => simp [mnWord, mnSet]
  | succ L ih =>
    rw [mnWord_succ, mnSet, mnWord_length, ih]
    ext i
    by_cases hL : L ∈ e
    · simp only [hL, if_true, Finset.mem_insert, Finset.mem_inter, Finset.mem_range]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨hL, by omega⟩
        · exact ⟨h1, by omega⟩
      · rintro ⟨h1, h2⟩
        by_cases hi : i = L
        · exact Or.inl hi
        · exact Or.inr ⟨h1, by omega⟩
    · simp only [hL, if_false, Finset.mem_inter, Finset.mem_range, zero_ne_one]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by omega⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        by_contra hc
        have : i = L := by omega
        exact hL (this ▸ h1)

theorem mnWord_mnSet (w : List ℕ) (hw : ∀ x ∈ w, x ≤ 1) : mnWord (mnSet w) w.length = w := by
  induction w with
  | nil => simp [mnWord]
  | cons d w ih =>
    have hd : d ≤ 1 := hw d List.mem_cons_self
    have hw' : ∀ x ∈ w, x ≤ 1 := fun x hx => hw x (List.mem_cons_of_mem d hx)
    have hnot : w.length ∉ mnSet w := fun h => by
      have := Finset.mem_range.1 (mnSet_subset w h)
      omega
    rw [List.length_cons, mnWord_succ]
    have hcongr : mnWord (mnSet (d :: w)) w.length = mnWord (mnSet w) w.length := by
      refine mnWord_congr fun i hi => ?_
      rw [mnSet]
      split_ifs
      · rw [Finset.mem_insert]
        constructor
        · rintro (h | h)
          · omega
          · exact h
        · exact fun h => Or.inr h
      · exact Iff.rfl
    rw [hcongr, ih hw']
    congr 1
    by_cases hd1 : d = 1
    · rw [mnSet, if_pos hd1, if_pos (Finset.mem_insert_self _ _), hd1]
    · rw [mnSet, if_neg hd1, if_neg hnot]
      omega

/-! ### Windows of `k` exponents -/

theorem mnRunOK_mnWord_of_win (k : ℕ) (e : Finset ℕ) (L : ℕ) :
    ∀ t : ℕ, t < k → MnWin k e L t → mnRunOK k t (mnWord e L) := by
  induction L with
  | zero => intro t _ _; simp [mnWord, mnRunOK]
  | succ L ih =>
    intro t ht hwin
    rw [mnWord_succ]
    by_cases hL : L ∈ e
    · simp only [hL, if_true, mnRunOK]
      have ht1 : t + 1 < k := by
        by_contra hc
        obtain ⟨j, hj, hj1, hj2⟩ := hwin L (by omega)
        have : j = 0 := by omega
        subst this
        exact hj2 (by simpa using hL)
      refine ⟨ht1, ih (t + 1) ht1 fun i hi => ?_⟩
      obtain ⟨j, hj, hj1, hj2⟩ := hwin i (by omega)
      refine ⟨j, hj, ?_, hj2⟩
      by_contra hc
      have : i + j = L := by omega
      exact hj2 (this ▸ hL)
    · simp only [hL, if_false, mnRunOK]
      refine ih 0 (by omega) fun i hi => ?_
      obtain ⟨j, hj, hj1, hj2⟩ := hwin i (by omega)
      exact ⟨j, hj, by omega, hj2⟩

theorem mnWin_of_mnRunOK (k : ℕ) (e : Finset ℕ) (L : ℕ) :
    ∀ t : ℕ, t < k → mnRunOK k t (mnWord e L) → MnWin k e L t := by
  induction L with
  | zero => intro t ht _ i hi; omega
  | succ L ih =>
    intro t ht hrun
    rw [mnWord_succ] at hrun
    by_cases hL : L ∈ e
    · simp only [hL, if_true, mnRunOK] at hrun
      have hw := ih (t + 1) hrun.1 hrun.2
      intro i hi
      obtain ⟨j, hj, hj1, hj2⟩ := hw i (by omega)
      exact ⟨j, hj, by omega, hj2⟩
    · simp only [hL, if_false, mnRunOK] at hrun
      have hw := ih 0 (by omega) hrun
      intro i hi
      by_cases h1 : i + k ≤ L
      · obtain ⟨j, hj, hj1, hj2⟩ := hw i (by omega)
        exact ⟨j, hj, by omega, hj2⟩
      · refine ⟨L - i, by omega, by omega, ?_⟩
        rw [show i + (L - i) = L by omega]
        exact hL

theorem mnWin_of_noRun {k : ℕ} {e : Finset ℕ} (he : MnNoRun k e) (L : ℕ) : MnWin k e L 0 := by
  intro i hi
  obtain ⟨j, hj, hj2⟩ := he i
  exact ⟨j, hj, by omega, hj2⟩

theorem mnNoRun_of_win {k : ℕ} (hk : 1 ≤ k) {e : Finset ℕ} {L : ℕ} (hw : MnWin k e L 0)
    (he : e ⊆ range L) : MnNoRun k e := by
  intro i
  by_cases h1 : i + k ≤ L
  · obtain ⟨j, hj, _, hj2⟩ := hw i (by omega)
    exact ⟨j, hj, hj2⟩
  · refine ⟨k - 1, by omega, fun hm => ?_⟩
    have := Finset.mem_range.1 (he hm)
    omega

/-! ### The rank objects -/

namespace MnRoot

variable {k : ℕ} {β : ℝ} (h : MnRoot k β)
include h

theorem objs_zero (t : ℕ) : mnObjs β t 0 = [([], mnCap β t, 0)] := by
  simp [mnObjs, crankObjs]

theorem objs_succ {t : ℕ} (ht : t < k) (i : ℕ) :
    mnObjs β t (i + 1) = (mnObjs β 0 i).map (fun o => (0 :: o.1, o.2)) ++
      (if t + 1 < k then (mnObjs β (t + 1) i).map (fun o => (1 :: o.1, o.2)) else []) := by
  unfold mnObjs
  rw [crankObjs, crankDigits, h.ceil_cap ht]
  split_ifs with h1
  · rw [show List.range 2 = [0, 1] from rfl]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [h.capStep_zero ht, h.capStep_one]
  · rw [show List.range 1 = [0] from rfl]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [h.capStep_zero ht]

theorem len_succ {t : ℕ} (ht : t < k) (i : ℕ) :
    (mnObjs β t (i + 1)).length = (mnObjs β 0 i).length +
      (if t + 1 < k then (mnObjs β (t + 1) i).length else 0) := by
  rw [h.objs_succ ht, List.length_append, List.length_map]
  split_ifs <;> simp

theorem len_small (i : ℕ) : ∀ t : ℕ, t + i < k → (mnObjs β t i).length = 2 ^ i := by
  induction i with
  | zero => intro t _; simp [h.objs_zero]
  | succ i ih =>
    intro t ht
    rw [h.len_succ (by omega), if_pos (by omega), ih 0 (by omega), ih (t + 1) (by omega)]
    ring

theorem len_large (d : ℕ) : ∀ t i : ℕ, t + d + 1 = k → k ≤ t + i →
    (mnObjs β t i).length = ∑ j ∈ range (d + 1), (mnObjs β 0 (i - 1 - j)).length := by
  induction d with
  | zero =>
    intro t i htd hti
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rw [h.len_succ (by omega), if_neg (by omega)]
    simp
  | succ d ih =>
    intro t i htd hti
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rw [h.len_succ (by omega), if_pos (by omega), ih (t + 1) i' (by omega) (by omega),
      Finset.sum_range_succ' _ (d + 1)]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      congr 2
      omega

/-- Paper: c:multinacci. `N_0(i) = G_i`. -/
theorem len_eq_mnG (i : ℕ) : (mnObjs β 0 i).length = mnG k i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases hi : i < k
    · rw [h.len_small i 0 (by omega), mnG, dif_pos hi]
    · have hk := h.two_le
      rw [h.len_large (k - 1) 0 i (by omega) (by omega), mnG, dif_neg hi,
        Fin.sum_univ_eq_sum_range (fun j => mnG k (i - (j + 1))) k,
        show k - 1 + 1 = k by omega]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [ih (i - 1 - j) (by omega)]
      congr 1
      omega

/-- Paper: c:multinacci. The rank counts of Section `c:ranks` (standard convention) are the
multinacci numbers. -/
theorem crankG_eq (i : ℕ) : crankG β (fun _ => 1) i = mnG k i := by
  unfold crankG
  rw [← mnCap_zero β]
  exact h.len_eq_mnG i

theorem len_pos (i : ℕ) : ∀ t : ℕ, t < k → 1 ≤ (mnObjs β t i).length := by
  induction i with
  | zero => intro t _; simp [h.objs_zero]
  | succ i ih =>
    intro t ht
    rw [h.len_succ ht]
    have := ih 0 (by omega)
    omega

theorem mnG_succ_ge (i : ℕ) : mnG k i + 1 ≤ mnG k (i + 1) := by
  have hk := h.two_le
  have h1 := h.len_succ (t := 0) (by omega) i
  rw [if_pos (by omega), zero_add] at h1
  have h2 := h.len_pos i 1 (by omega)
  rw [h.len_eq_mnG, h.len_eq_mnG] at h1
  omega

theorem mnG_ge (i : ℕ) : i + 1 ≤ mnG k i := by
  induction i with
  | zero => rw [← h.len_eq_mnG]; exact h.len_pos 0 0 (by have := h.two_le; omega)
  | succ i ih => have := h.mnG_succ_ge i; omega

/-- The legal word `w` from the state `t` is the rank object of index `mnRankW k w`. -/
theorem objs_index (L : ℕ) : ∀ (t : ℕ) (w : List ℕ), t < k → w.length = L → mnRunOK k t w →
    ∃ c : ℝ, (mnObjs β t L)[mnRankW k w]? = some (w, c, 0) := by
  induction L with
  | zero =>
    intro t w _ hw _
    rw [List.length_eq_zero_iff] at hw
    subst hw
    exact ⟨mnCap β t, by simp [h.objs_zero, mnRankW]⟩
  | succ L ih =>
    intro t w ht hw hrun
    cases w with
    | nil => simp at hw
    | cons d w =>
      rw [List.length_cons, Nat.add_right_cancel_iff] at hw
      rw [h.objs_succ ht]
      match d, hrun with
      | 0, hrun =>
        obtain ⟨c, hc⟩ := ih 0 w (by omega) hw hrun
        refine ⟨c, ?_⟩
        have hlt : mnRankW k w < (mnObjs β 0 L).length := by
          by_contra hcon
          rw [List.getElem?_eq_none (by omega)] at hc
          exact absurd hc (by simp)
        simp only [mnRankW, zero_mul, zero_add]
        rw [List.getElem?_append_left (by simpa using hlt), List.getElem?_map, hc]
        rfl
      | 1, hrun =>
        obtain ⟨ht1, hrun'⟩ := hrun
        obtain ⟨c, hc⟩ := ih (t + 1) w ht1 hw hrun'
        refine ⟨c, ?_⟩
        rw [if_pos ht1]
        simp only [mnRankW, one_mul]
        rw [List.getElem?_append_right (by simp [h.len_eq_mnG, hw]), List.length_map,
          h.len_eq_mnG, hw, Nat.add_sub_cancel_left, List.getElem?_map, hc]
        rfl
      | _ + 2, hrun => exact absurd hrun (by simp [mnRunOK])

/-- Every rank object of length `L` from `a_t` is a legal word from the state `t`, of index
`mnRankW k w`. -/
theorem objs_elem (L : ℕ) : ∀ (t n : ℕ), t < k → n < (mnObjs β t L).length →
    ∃ (w : List ℕ) (c : ℝ), (mnObjs β t L)[n]? = some (w, c, 0) ∧ mnRunOK k t w ∧
      w.length = L ∧ mnRankW k w = n := by
  induction L with
  | zero =>
    intro t n _ hn
    rw [h.objs_zero] at hn ⊢
    simp only [List.length_singleton, Nat.lt_one_iff] at hn
    subst hn
    exact ⟨[], mnCap β t, by simp, by simp [mnRunOK], rfl, rfl⟩
  | succ L ih =>
    intro t n ht hn
    rw [h.len_succ ht] at hn
    rw [h.objs_succ ht]
    by_cases hA : n < (mnObjs β 0 L).length
    · obtain ⟨w, c, hc, hrun, hw, hr⟩ := ih 0 n (by omega) hA
      refine ⟨0 :: w, c, ?_, hrun, by simp [hw], by simp [mnRankW, hr]⟩
      rw [List.getElem?_append_left (by simpa using hA), List.getElem?_map, hc]
      rfl
    · have ht1 : t + 1 < k := by
        by_contra hc
        rw [if_neg hc] at hn
        omega
      rw [if_pos ht1] at hn
      obtain ⟨w, c, hc, hrun, hw, hr⟩ := ih (t + 1) (n - (mnObjs β 0 L).length) ht1 (by omega)
      refine ⟨1 :: w, c, ?_, ⟨ht1, hrun⟩, by simp [hw], ?_⟩
      · rw [if_pos ht1, List.getElem?_append_right (by simp; omega), List.length_map,
          List.getElem?_map, hc]
        rfl
      · simp only [mnRankW, one_mul, hw, hr, ← h.len_eq_mnG L]
        omega

theorem subset_range {e : Finset ℕ} {v : ℕ} (hv : v = ∑ i ∈ e, mnG k i) : e ⊆ range (v + 1) := by
  intro i hi
  have h1 : mnG k i ≤ v := hv ▸ Finset.single_le_sum (fun j _ => Nat.zero_le _) hi
  have h2 := h.mnG_ge i
  rw [Finset.mem_range]
  omega

theorem rankW_eq {e : Finset ℕ} {v : ℕ} (hv : v = ∑ i ∈ e, mnG k i) :
    mnRankW k (mnWord e (v + 1)) = v := by
  rw [mnRankW_mnWord, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.2 (h.subset_range hv), ← hv]

/-- Paper: c:multinacci. The rank object of `v` is its representation word, and its digit sum is
`z_G(v) = |e|`. -/
theorem rankObj (v : ℕ) (e : Finset ℕ) (he : MnNoRun k e) (hv : v = ∑ i ∈ e, mnG k i) :
    (crankObjOf β (fun _ => 1) v).1 =
        (List.range (v + 1)).reverse.map (fun i => if i ∈ e then 1 else 0) ∧
      mnScore β v = e.card := by
  have hk := h.two_le
  have hrun : mnRunOK k 0 (mnWord e (v + 1)) :=
    mnRunOK_mnWord_of_win k e (v + 1) 0 (by omega) (mnWin_of_noRun he (v + 1))
  obtain ⟨c, hc⟩ := h.objs_index (v + 1) 0 (mnWord e (v + 1)) (by omega) (mnWord_length _ _) hrun
  rw [h.rankW_eq hv] at hc
  have hobj : crankObjOf β (fun _ => 1) v = (mnWord e (v + 1), c, 0) := by
    unfold crankObjOf
    rw [List.getD_eq_getElem?_getD]
    have : crankObjs β (fun _ => 1) 1 (v + 1) = mnObjs β 0 (v + 1) := by
      rw [mnObjs, mnCap_zero]
    rw [this, hc]
    rfl
  refine ⟨by rw [hobj]; rfl, ?_⟩
  unfold mnScore crankScore
  rw [if_pos (Int.natCast_nonneg v), Int.toNat_natCast, hobj]
  unfold crankObjScore
  simp only [zero_add]
  rw [mnWord_sum, Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.2 (h.subset_range hv)]
  simp

/-- Paper: c:multinacci. Every `v ≥ 0` has a unique representation `v = ∑_{i∈e} G_i` by a set
`e` with no `k` consecutive elements. -/
theorem repr (v : ℕ) : ∃! e : Finset ℕ, MnNoRun k e ∧ v = ∑ i ∈ e, mnG k i := by
  have hk := h.two_le
  -- existence: the rank object of index `v` of length `v + 1`
  have hlen : v < (mnObjs β 0 (v + 1)).length := by
    rw [h.len_eq_mnG]
    have := h.mnG_ge (v + 1)
    omega
  obtain ⟨w, c, hc, hrun, hw, hr⟩ := h.objs_elem (v + 1) 0 v (by omega) hlen
  have hbin := mnRunOK_binary k w 0 hrun
  have hwe : mnWord (mnSet w) (v + 1) = w := by rw [← hw]; exact mnWord_mnSet w hbin
  have hsub : mnSet w ⊆ range (v + 1) := hw ▸ mnSet_subset w
  refine ⟨mnSet w, ⟨?_, ?_⟩, ?_⟩
  · refine mnNoRun_of_win (by omega) ?_ hsub
    rw [← hwe] at hrun
    exact mnWin_of_mnRunOK k _ (v + 1) 0 (by omega) hrun
  · rw [← hwe, mnRankW_mnWord, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.2 hsub] at hr
    exact hr.symm
  · -- uniqueness: both words sit at index `v`
    rintro e' ⟨he', hv'⟩
    have hrun' : mnRunOK k 0 (mnWord e' (v + 1)) :=
      mnRunOK_mnWord_of_win k e' (v + 1) 0 (by omega) (mnWin_of_noRun he' (v + 1))
    obtain ⟨c', hc'⟩ :=
      h.objs_index (v + 1) 0 (mnWord e' (v + 1)) (by omega) (mnWord_length _ _) hrun'
    rw [h.rankW_eq hv', hc] at hc'
    have hweq : mnWord e' (v + 1) = w := by
      simp only [Option.some.injEq, Prod.mk.injEq] at hc'
      exact hc'.1.symm
    have h1 := mnSet_mnWord e' (v + 1)
    rw [hweq, Finset.inter_eq_left.2 (h.subset_range hv')] at h1
    exact h1.symm

end MnRoot

end GelfondSarnak.LocalLaws
