import GelfondSarnak.LocalLaws.BlockMarkovB

/-!
# The effective cycle test

Paper, Appendix `pisot-laws.tex`, Section `cllt:block-statement`, the effective test:
* `blockClosed_dvd`: closed walks decompose into simple cycles (split at a repeated vertex);
* `blockIso_closed`: the windows of a finite legal word form a closed walk with the same weight;
* `blockClosed_word`: a closed walk through `0^m` is the window walk of a finite legal word;
* `blockCycleTest_holds : BlockCycleTestStatement`.
-/

set_option autoImplicit false
noncomputable section
namespace GelfondSarnak.LocalLaws
open Finset MeasureTheory GelfondSarnak.PisotNumeration
open scoped goldenRatio
open Classical

/-! ### Closed walks and the effective cycle test -/

/-- The edge relation on states. -/
abbrev blockE {m : ℕ} (u u' : BlockState m) : Prop := BlockEdge u.1 u'.1

/-- A closed walk: a nonempty chain whose last vertex has an edge to its first one. -/
def BlockClosed (m : ℕ) (l : List (BlockState m)) : Prop :=
  l ≠ [] ∧ l.IsChain blockE ∧ ∀ u ∈ l.getLast?, ∀ u' ∈ l.head?, blockE u u'

lemma blockDup_split {α : Type} (l : List α) (h : ¬ l.Nodup) :
    ∃ (A : List α) (x : α) (B C : List α), l = A ++ x :: (B ++ x :: C) := by
  induction l with
  | nil => exact absurd List.nodup_nil h
  | cons a l ih =>
    rw [List.nodup_cons] at h
    by_cases ha : a ∈ l
    · obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
      exact ⟨[], a, s, t, rfl⟩
    · obtain ⟨A, x, B, C, rfl⟩ := ih (by tauto)
      exact ⟨a :: A, x, B, C, rfl⟩

lemma blockClosed_split {m : ℕ} {A B C : List (BlockState m)} {x : BlockState m}
    (h : BlockClosed m (A ++ x :: (B ++ x :: C))) :
    BlockClosed m (x :: B) ∧ BlockClosed m (A ++ x :: C) := by
  obtain ⟨-, hc, hcl⟩ := h
  obtain ⟨hA, hxBC, hAx⟩ := List.isChain_append.1 hc
  have e : x :: (B ++ x :: C) = (x :: B) ++ (x :: C) := rfl
  rw [e] at hxBC
  obtain ⟨hxB, hxC, hBx⟩ := List.isChain_append.1 hxBC
  refine ⟨⟨by simp, hxB, fun u hu u' hu' => ?_⟩, ⟨by simp, ?_, fun u hu u' hu' => ?_⟩⟩
  · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hu'
    subst hu'
    exact hBx u hu _ (by simp)
  · exact List.IsChain.append hA hxC fun a ha y hy => hAx a ha y (by simpa using hy)
  · apply hcl u ?_ u' ?_
    · simp only [List.getLast?_append, List.getLast?_cons, Option.mem_def] at hu ⊢
      cases C with
      | nil => simpa using hu
      | cons c C => simpa using hu
    · cases A with
      | nil => simpa using hu'
      | cons a A => simpa using hu'

lemma blockClosed_dvd {m : ℕ} (F : (Fin m → ℕ) → ℤ) (D : ℤ)
    (hD : ∀ c, BlockCycle m c → D ∣ blockCycleWeight m F c) :
    ∀ l, BlockClosed m l → D ∣ blockCycleWeight m F l := by
  intro l
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    intro hl
    by_cases hnd : l.Nodup
    · exact hD l ⟨hl.1, hnd, hl.2.1, hl.2.2⟩
    · obtain ⟨A, x, B, C, rfl⟩ := blockDup_split l hnd
      obtain ⟨h1, h2⟩ := blockClosed_split hl
      have l1 := ih _ (by rw [← hn]; simp; omega) (x :: B) rfl h1
      have l2 := ih _ (by rw [← hn]; simp) (A ++ x :: C) rfl h2
      have e : blockCycleWeight m F (A ++ x :: (B ++ x :: C)) =
          blockCycleWeight m F (x :: B) + blockCycleWeight m F (A ++ x :: C) := by
        unfold blockCycleWeight
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
        ring
      rw [e]; exact dvd_add l1 l2

lemma blockPath_of_transGen {m : ℕ} {a b : BlockState m} (h : Relation.TransGen blockE a b) :
    ∃ P : List (BlockState m), P.head? = some a ∧ (P ++ [b]).IsChain blockE := by
  induction h with
  | single hab => exact ⟨[a], rfl, List.isChain_pair.2 hab⟩
  | @tail b c _ hbc ih =>
    obtain ⟨P, h1, h2⟩ := ih
    refine ⟨P ++ [b], by simp [h1], List.IsChain.append h2 (List.isChain_singleton c) ?_⟩
    intro x hx y hy
    simp only [List.getLast?_append, List.getLast?_singleton, Option.mem_def] at hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    simp at hx
    rw [← hx, ← hy]; exact hbc

lemma blockWeight_sum {m : ℕ} (F : (Fin m → ℕ) → ℤ) (l : List (BlockState m)) :
    blockCycleWeight m F l = ∑ k : Fin l.length, (F l[k].1 - blockBeta m F) := by
  unfold blockCycleWeight
  conv_lhs => rw [← List.ofFn_getElem (xs := l)]
  rw [List.map_ofFn, List.sum_ofFn]
  rfl

/-- The windows of a finite legal word: a range of positions outside of which they are `0^m`. -/
lemma blockIso_range {m : ℕ} (F : (Fin m → ℕ) → ℤ) (w : ℤ → ℕ) (hw : FibFinWord w) :
    ∃ (a : ℤ) (N : ℕ), 1 ≤ N ∧ blockZWin m w a = (fun _ => 0) ∧
      blockZWin m w (a + N) = (fun _ => 0) ∧
      blockIso m F w = ∑ k ∈ range N, (F (blockZWin m w (a + k)) - blockBeta m F) := by
  obtain ⟨hw1, hw2, hfin⟩ := hw
  set R : ℕ := (hfin.toFinset.sup fun i => i.natAbs) + 1 with hR
  have hsupp : ∀ i, w i ≠ 0 → -(R : ℤ) < i ∧ i < R := by
    intro i hi
    have hmem : i ∈ hfin.toFinset := by simpa using hi
    have h0 : i.natAbs ≤ hfin.toFinset.sup fun i => i.natAbs :=
      le_sup (f := fun i : ℤ => i.natAbs) hmem
    have hlt : i.natAbs < R := by rw [hR]; omega
    rcases Int.natAbs_eq i with h | h <;> constructor <;> omega
  have hzero : ∀ i : ℤ, (i + m ≤ -(R : ℤ) ∨ (R : ℤ) ≤ i) → blockZWin m w i = fun _ => 0 := by
    intro i hi
    funext t
    unfold blockZWin
    by_contra hne
    have := hsupp _ hne
    have ht := t.2
    omega
  refine ⟨-(R : ℤ) - m, 2 * R + m, by omega, hzero _ (Or.inl (by omega)),
    hzero _ (Or.inr (by push_cast; omega)), ?_⟩
  set f : ℤ → ℤ := fun i => F (fun t : Fin m => w (i + t)) - blockBeta m F with hf
  have hfz : ∀ i : ℤ, (i + m ≤ -(R : ℤ) ∨ (R : ℤ) ≤ i) → f i = 0 := by
    intro i hi
    simp only [hf]
    have := hzero i hi
    unfold blockZWin at this
    rw [this]; unfold blockBeta; ring
  have hsub : Function.support f ⊆
      ↑((range (2 * R + m)).image fun k : ℕ => (-(R : ℤ) - m) + (k : ℤ)) := by
    intro i hi
    rw [Function.mem_support] at hi
    have h1 : ¬ (i + m ≤ -(R : ℤ) ∨ (R : ℤ) ≤ i) := fun h => hi (hfz i h)
    push Not at h1
    simp only [coe_image, coe_range, Set.mem_image, Set.mem_Iio]
    refine ⟨(i - (-(R : ℤ) - m)).toNat, ?_, ?_⟩ <;> omega
  unfold blockIso
  change ∑ᶠ i : ℤ, f i = _
  rw [finsum_eq_sum_of_support_subset f hsub, sum_image (by intro x _ y _ e; simp at e; omega)]
  rfl

/-- The window state at `i`. -/
def blockZState (m : ℕ) (w : ℤ → ℕ) (hw : FibFinWord w) (i : ℤ) : BlockState m :=
  ⟨blockZWin m w i, (mem_blockStates _).2 (blockZWin_legal hw i)⟩

/-- The isolated score of a finite legal word is the weight of a closed walk. -/
lemma blockIso_closed {m : ℕ} (hm : 1 ≤ m) (F : (Fin m → ℕ) → ℤ) (w : ℤ → ℕ)
    (hw : FibFinWord w) : ∃ l, BlockClosed m l ∧ blockIso m F w = blockCycleWeight m F l := by
  obtain ⟨a, N, hN, ha, haN, hiso⟩ := blockIso_range F w hw
  set l := List.ofFn fun k : Fin N => blockZState m w hw (a + k) with hl
  have hlen : l.length = N := List.length_ofFn
  have hget : ∀ (i : ℕ) (hi : i < l.length), l[i] = blockZState m w hw (a + i) := by
    intro i hi; simp [hl]
  refine ⟨l, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hl]; simp; omega
  · rw [List.isChain_iff_getElem]
    intro i hi
    rw [hget, hget]
    have := blockZWin_edge hm hw (a + i)
    simp only [blockE, blockZState]
    rwa [show a + ((i + 1 : ℕ) : ℤ) = a + i + 1 by push_cast; ring]
  · intro u hu u' hu'
    rw [List.getLast?_eq_getElem?, hlen] at hu
    rw [List.head?_eq_getElem?] at hu'
    rw [Option.mem_def, List.getElem?_eq_getElem (by omega), Option.some.injEq, hget] at hu
    rw [Option.mem_def, List.getElem?_eq_getElem (by omega), Option.some.injEq, hget] at hu'
    rw [← hu, ← hu']
    have := blockZWin_edge hm hw (a + ((N - 1 : ℕ) : ℤ))
    simp only [blockE, blockZState]
    have e1 : a + ((N - 1 : ℕ) : ℤ) + 1 = a + N := by push_cast [Nat.cast_sub hN]; ring
    rw [e1, haN] at this
    rwa [Nat.cast_zero, add_zero, ha]
  · rw [hiso]
    unfold blockCycleWeight
    rw [hl, List.map_ofFn, List.sum_ofFn]
    exact (Fin.sum_univ_eq_sum_range (fun k => F (blockZWin m w (a + k)) - blockBeta m F) N).symm

lemma blockLast_eq {m : ℕ} (hm : 1 ≤ m) (u : Fin m → ℕ) :
    blockLast u = u ⟨m - 1, by omega⟩ := by
  unfold blockLast; simp only [show 0 < m by omega, ↓reduceDIte]

/-- A closed walk through `0^m` is the window walk of a finite legal word. -/
lemma blockClosed_word {m : ℕ} (hm : 1 ≤ m) (F : (Fin m → ℕ) → ℤ) (l : List (BlockState m))
    (hl : BlockClosed m l) (h0 : l.head? = some (blockZero m)) :
    ∃ w, FibFinWord w ∧ blockIso m F w = blockCycleWeight m F l := by
  obtain ⟨hne, hch, hcl⟩ := hl
  set N := l.length with hNdef
  have hN : 0 < N := List.length_pos_iff.2 hne
  set s : ℕ → BlockState m := fun k => l[k % N]'(Nat.mod_lt _ hN) with hs
  have hs_edge : ∀ k, blockE (s k) (s (k + 1)) := by
    intro k
    simp only [hs]
    by_cases hk : k % N + 1 < N
    · have e : (k + 1) % N = k % N + 1 := by
        rw [Nat.add_mod, Nat.one_mod_eq_one.2 (by omega)]; exact Nat.mod_eq_of_lt hk
      have := List.isChain_iff_getElem.1 hch (k % N) hk
      convert this using 2
    · have hk1 : k % N = N - 1 := by have := Nat.mod_lt k hN; omega
      have e : (k + 1) % N = 0 := by
        rw [Nat.add_mod, hk1]
        rcases Nat.lt_or_ge 1 N with h1 | h1
        · rw [Nat.one_mod_eq_one.2 (by omega), Nat.sub_add_cancel (by omega), Nat.mod_self]
        · have : N = 1 := by omega
          rw [this]
      have hu : l[N - 1]'(by omega) ∈ l.getLast? := by
        rw [List.getLast?_eq_getElem?]; exact List.getElem?_eq_getElem _
      have hu' : l[0]'hN ∈ l.head? := by
        rw [List.head?_eq_getElem?]; exact List.getElem?_eq_getElem _
      have := hcl _ hu _ hu'
      convert this using 2
  have hs0 : s 0 = blockZero m := by
    simp only [hs, Nat.zero_mod]
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hN, Option.some.injEq] at h0
    exact h0
  have hsN : s N = s 0 := by simp only [hs, Nat.mod_self, Nat.zero_mod]
  set w : ℤ → ℕ := fun j => if 0 ≤ j ∧ j < N then blockLast (s (j.toNat + 1)).1 else 0 with hw
  have hwin : ∀ k : ℕ, k ≤ N → blockZWin m w ((k : ℤ) - m) = (s k).1 := by
    intro k
    induction k with
    | zero =>
      intro _
      funext t
      rw [hs0]
      unfold blockZWin
      simp only [hw, blockZero]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by have := t.2; omega))]
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hed := hs_edge k
      funext t
      unfold blockZWin
      by_cases ht : t.val + 1 < m
      · have e1 := congrFun ih' ⟨t.val + 1, ht⟩
        unfold blockZWin at e1
        have e2 := hed.1 t ⟨t.val + 1, ht⟩ rfl
        rw [e2, ← e1]
        congr 1; push_cast; ring
      · have htv : t.val = m - 1 := by have := t.2; omega
        have e1 : ((k + 1 : ℕ) : ℤ) - m + (t : ℕ) = k := by
          rw [htv]; push_cast [Nat.cast_sub hm]; ring
        rw [e1]
        simp only [hw]
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩), Int.toNat_natCast,
          blockLast_eq hm]
        exact congrArg _ (Fin.ext htv.symm)
  have hzero : ∀ i : ℤ, (i + m ≤ 0 ∨ (N : ℤ) - m ≤ i) → blockZWin m w i = fun _ => 0 := by
    intro i hi
    funext t
    unfold blockZWin
    rcases hi with hi | hi
    · simp only [hw]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by have := t.2; omega))]
    · by_cases hp : i + (t : ℕ) < N
      · have hr : (i + (t : ℕ) - ((N : ℤ) - m)).toNat < m := by omega
        have := congrFun (hwin N le_rfl) ⟨_, hr⟩
        unfold blockZWin at this
        rw [show ((N : ℤ) - m + ((i + (t : ℕ) - ((N : ℤ) - m)).toNat : ℕ)) = i + (t : ℕ) by
          omega] at this
        rw [this, hsN, hs0]; rfl
      · simp only [hw]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  refine ⟨w, ⟨fun j => ?_, fun j => ?_, ?_⟩, ?_⟩
  · simp only [hw]; split_ifs
    · exact blockLast_le (blockState_legal _)
    · omega
  · rintro ⟨h1, h2⟩
    simp only [hw] at h1 h2
    split_ifs at h1 h2 with c1 c2
    · have := (hs_edge (j.toNat + 1)).2
      rw [show (j + 1).toNat + 1 = j.toNat + 1 + 1 by omega] at h2
      exact this ⟨h1, h2⟩
  · refine (Set.finite_Ico (0 : ℤ) N).subset fun j hj => ?_
    rw [Function.mem_support] at hj
    simp only [hw] at hj
    split_ifs at hj with c
    · exact ⟨c.1, c.2⟩
    · exact absurd rfl hj
  · set f : ℤ → ℤ := fun i => F (fun t : Fin m => w (i + t)) - blockBeta m F with hf
    have hfz : ∀ i : ℤ, (i + m ≤ 0 ∨ (N : ℤ) - m ≤ i) → f i = 0 := by
      intro i hi
      simp only [hf]
      have := hzero i hi
      unfold blockZWin at this
      rw [this]; unfold blockBeta; ring
    have hsub : Function.support f ⊆ ↑((range N).image fun k : ℕ => (k : ℤ) - m) := by
      intro i hi
      rw [Function.mem_support] at hi
      have h1 : ¬ (i + m ≤ 0 ∨ (N : ℤ) - m ≤ i) := fun h => hi (hfz i h)
      push Not at h1
      simp only [coe_image, coe_range, Set.mem_image, Set.mem_Iio]
      refine ⟨(i + m).toNat, ?_, ?_⟩ <;> omega
    unfold blockIso
    change ∑ᶠ i : ℤ, f i = _
    rw [finsum_eq_sum_of_support_subset f hsub, sum_image (by intro x _ y _ e; simp at e; omega),
      blockWeight_sum, ← Fin.sum_univ_eq_sum_range (fun k => f ((k : ℤ) - m)) N]
    refine sum_congr rfl fun k _ => ?_
    simp only [hf]
    have := hwin k k.2.le
    unfold blockZWin at this
    rw [this]
    simp only [hs, Nat.mod_eq_of_lt k.2]
    rfl

lemma blockCycleWeight_append {m : ℕ} (F : (Fin m → ℕ) → ℤ) (l l' : List (BlockState m)) :
    blockCycleWeight m F (l ++ l') = blockCycleWeight m F l + blockCycleWeight m F l' := by
  unfold blockCycleWeight; rw [List.map_append, List.sum_append]

lemma blockGetLast_append {α : Type} (P Q : List α) (hQ : Q ≠ []) :
    (P ++ Q).getLast? = Q.getLast? := by
  rw [List.getLast?_append]
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (mt List.getLast?_eq_none_iff.1 hQ)
  rw [hx]; rfl

lemma blockHead_append {α : Type} (P Q : List α) (hP : P ≠ []) : (P ++ Q).head? = P.head? := by
  cases P with
  | nil => exact absurd rfl hP
  | cons a P => rfl

/-- Paper: cllt:block-statement, the effective test. -/
theorem blockCycleTest_holds : BlockCycleTestStatement := by
  intro m hm F
  refine ⟨blockState_transGen hm, fun D => ⟨fun hD c hc => ?_, fun hD w hw => ?_⟩⟩
  · obtain ⟨c0, hc0⟩ : ∃ c0, c.head? = some c0 :=
      Option.ne_none_iff_exists'.1 (mt List.head?_eq_none_iff.1 hc.1)
    obtain ⟨P, hP0, hPc⟩ := blockPath_of_transGen (blockState_transGen hm (blockZero m) c0)
    obtain ⟨Q, hQ0, hQc⟩ := blockPath_of_transGen (blockState_transGen hm c0 (blockZero m))
    obtain ⟨hP, -, hPl⟩ := List.isChain_append.1 hPc
    obtain ⟨hQ, -, hQl⟩ := List.isChain_append.1 hQc
    have hPne : P ≠ [] := fun h => by rw [h] at hP0; exact absurd hP0 (by simp)
    have hQne : Q ≠ [] := fun h => by rw [h] at hQ0; exact absurd hQ0 (by simp)
    have hlast : ∀ R : List (BlockState m), ∀ u ∈ (R ++ Q).getLast?, ∀ u' ∈ (R ++ Q).head?,
        R.head? = some (blockZero m) → blockE u u' := by
      intro R u hu u' hu' hR
      rw [blockGetLast_append _ _ hQne] at hu
      have hRne : R ≠ [] := fun h => by rw [h] at hR; exact absurd hR (by simp)
      rw [blockHead_append _ _ hRne, hR, Option.mem_def, Option.some.injEq] at hu'
      rw [← hu']
      exact hQl u hu _ (by simp)
    have cl1 : BlockClosed m (P ++ Q) := by
      refine ⟨by simp [hPne], List.IsChain.append hP hQ fun x hx y hy => ?_,
        fun u hu u' hu' => hlast P u hu u' hu' hP0⟩
      rw [hQ0, Option.mem_def, Option.some.injEq] at hy
      rw [← hy]; exact hPl x hx _ (by simp)
    have hcQ : (c ++ Q).IsChain blockE := by
      refine List.IsChain.append hc.2.2.1 hQ fun x hx y hy => ?_
      rw [hQ0, Option.mem_def, Option.some.injEq] at hy
      rw [← hy]; exact hc.2.2.2 x hx c0 hc0
    have cl2 : BlockClosed m (P ++ (c ++ Q)) := by
      refine ⟨by simp [hPne], List.IsChain.append hP hcQ fun x hx y hy => ?_, fun u hu u' hu' => ?_⟩
      · rw [blockHead_append _ _ hc.1, hc0, Option.mem_def, Option.some.injEq] at hy
        rw [← hy]; exact hPl x hx _ (by simp)
      · rw [← List.append_assoc] at hu hu'
        refine hlast (P ++ c) u hu u' hu' ?_
        rw [blockHead_append _ _ hPne, hP0]
    have hh1 : (P ++ Q).head? = some (blockZero m) := by rw [blockHead_append _ _ hPne, hP0]
    have hh2 : (P ++ (c ++ Q)).head? = some (blockZero m) := by
      rw [blockHead_append _ _ hPne, hP0]
    obtain ⟨w1, hw1, e1⟩ := blockClosed_word hm F _ cl1 hh1
    obtain ⟨w2, hw2, e2⟩ := blockClosed_word hm F _ cl2 hh2
    have h1 := hD w1 hw1
    have h2 := hD w2 hw2
    rw [e1, blockCycleWeight_append] at h1
    rw [e2, blockCycleWeight_append, blockCycleWeight_append] at h2
    have h3 : D ∣ blockCycleWeight m F P + blockCycleWeight m F Q + blockCycleWeight m F c := by
      have : blockCycleWeight m F P + (blockCycleWeight m F c + blockCycleWeight m F Q) =
          blockCycleWeight m F P + blockCycleWeight m F Q + blockCycleWeight m F c := by ring
      rwa [this] at h2
    exact (dvd_add_right h1).1 h3
  · obtain ⟨l, hl, e⟩ := blockIso_closed hm F w hw
    rw [e]; exact blockClosed_dvd F D hD l hl

end GelfondSarnak.LocalLaws
