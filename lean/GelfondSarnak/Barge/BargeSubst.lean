import GelfondSarnak.Barge.Address
import GelfondSarnak.Barge.Internal
import GelfondSarnak.Pisot.Finiteness
import Mathlib.Data.Finset.Sort

/-!
# Barge's β-substitution

Barge (2018), §2: for a Pisot number `β` the points `{0, 1} ∪ {T_β^i(1)}` partition `[0, 1]` into
the prototiles `[s_{k}, s_{k+1}]`; the substitution follows the β-transformation `T_β` across the
partition. Here the partition points are `{0} ∪ caps β` (the caps of the repository's greedy
machine are `{1} ∪` the orbit of `1` under the left-continuous β-map, `bpts`), sorted as
`bs 0 = 0 < bs 1 < ⋯ < bs N = 1`. Prototile `k : Fin N` is `[bs k, bs (k+1)]`; its substitution
`sub k` lists the tiles of the `1`-periodic partition `{j + bs i}` that start in
`[β · bs k, β · bs (k+1))` (`qList`); both ends are partition points modulo `1`
(`fract_mul_mem_bpts`), so these tiles exactly tile that interval.

Link with greedy digits: the tiles of `T0 = ⋃ₙ Ψⁿ{⟨0, 0⟩}` sit at `hornerR l + bs k` for legal
words `l` (the block start is a nonnegative `β`-integer, `exists_legal_of_mem_T0`), and conversely
every legal word gives a block of tiles in `T0` (`block_mem_T0`). Barge's Property 1 (a tile of type
`k ≥ 1` is preceded by a tile of type `k − 1`) is `pred_type_of_adjacent`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Barge

open GelfondSarnak.Pisot

noncomputable section

open Classical

variable {β : ℝ} [Fact (IsIntegral ℤ β)] (hP : IsPisot β)

/-- The partition points `{0} ∪ caps β`. -/
def bpts : Finset ℝ := insert 0 (caps_finite hP).toFinset

/-- The number of fine prototiles. -/
def bN : ℕ := (caps_finite hP).toFinset.card

omit [Fact (IsIntegral ℤ β)] in
theorem zero_not_mem_caps : (0 : ℝ) ∉ caps β := fun h => lt_irrefl _ (caps_mem h).1

theorem card_bpts : (bpts hP).card = bN hP + 1 := by
  unfold bpts bN
  rw [Finset.card_insert_of_notMem]
  rw [Set.Finite.mem_toFinset]
  exact zero_not_mem_caps

theorem bN_pos : 0 < bN hP := by
  unfold bN
  exact Finset.card_pos.mpr ⟨1, (Set.Finite.mem_toFinset _).mpr (one_mem_caps β)⟩

/-- The sorted partition points. -/
def bs (i : Fin (bN hP + 1)) : ℝ := (bpts hP).orderEmbOfFin (card_bpts hP) i

/-- The fine prototile types. -/
abbrev BT : Type := Fin (bN hP)

instance : NeZero (bN hP) := ⟨(bN_pos hP).ne'⟩

/-- Left end of prototile `k`. -/
def bl (k : BT hP) : ℝ := bs hP k.castSucc

/-- Right end of prototile `k`. -/
def br (k : BT hP) : ℝ := bs hP k.succ

theorem mem_bpts {x : ℝ} : x ∈ bpts hP ↔ x = 0 ∨ x ∈ caps β := by
  unfold bpts
  rw [Finset.mem_insert, Set.Finite.mem_toFinset]

theorem bs_strictMono : StrictMono (bs hP) := by
  unfold bs
  exact ((bpts hP).orderEmbOfFin (card_bpts hP)).strictMono

theorem bs_mem (i : Fin (bN hP + 1)) : bs hP i ∈ bpts hP := by
  unfold bs
  exact Finset.orderEmbOfFin_mem _ _ i

theorem exists_bs_eq {x : ℝ} (hx : x ∈ bpts hP) : ∃ i, bs hP i = x := by
  have h := Finset.range_orderEmbOfFin (bpts hP) (card_bpts hP)
  have hx' : x ∈ Set.range ⇑((bpts hP).orderEmbOfFin (card_bpts hP)) := by
    rw [h]; exact hx
  obtain ⟨i, hi⟩ := hx'
  exact ⟨i, hi⟩

theorem mem_bpts_bounds {x : ℝ} (hx : x ∈ bpts hP) : 0 ≤ x ∧ x ≤ 1 := by
  rcases (mem_bpts hP).mp hx with h | h
  · rw [h]; exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨(caps_mem h).1.le, (caps_mem h).2⟩

theorem bs_zero : bs hP 0 = 0 := by
  obtain ⟨i, hi⟩ := exists_bs_eq hP ((mem_bpts hP).mpr (Or.inl rfl))
  have h1 : bs hP 0 ≤ bs hP i := (bs_strictMono hP).monotone (Fin.zero_le i)
  have h2 := (mem_bpts_bounds hP (bs_mem hP 0)).1
  linarith

theorem bs_last : bs hP (Fin.last _) = 1 := by
  obtain ⟨i, hi⟩ := exists_bs_eq hP ((mem_bpts hP).mpr (Or.inr (one_mem_caps β)))
  have h1 : bs hP i ≤ bs hP (Fin.last _) := (bs_strictMono hP).monotone (Fin.le_last i)
  have h2 := (mem_bpts_bounds hP (bs_mem hP (Fin.last _))).2
  linarith

theorem bl_lt_br (k : BT hP) : bl hP k < br hP k := by
  unfold bl br
  exact bs_strictMono hP (Fin.castSucc_lt_succ (i := k))

theorem br_eq_bl_succ (k : BT hP) (hk : k.val + 1 < bN hP) :
    br hP k = bl hP ⟨k.val + 1, hk⟩ := by
  unfold bl br
  congr 1

omit [Fact (IsIntegral ℤ β)] in
theorem capAfter_mem_ZB : ∀ (w : List ℕ) (c : ℝ), c ∈ ZB β → capAfter β c w ∈ ZB β
  | [], c, hc => hc
  | j :: w, c, hc => by
      rw [capAfter_cons]
      apply capAfter_mem_ZB w
      unfold capStep
      rcases min_choice (1 : ℝ) (β * c - j) with h | h <;> rw [h]
      · exact one_mem _
      · exact sub_mem (mul_mem beta_mem_ZB hc) (natCast_mem _ j)

omit [Fact (IsIntegral ℤ β)] in
theorem caps_subset_ZB {c : ℝ} (hc : c ∈ caps β) : c ∈ ZB β := by
  obtain ⟨w, -, rfl⟩ := hc
  exact capAfter_mem_ZB w 1 (one_mem _)

theorem bs_mem_ZB (i : Fin (bN hP + 1)) : bs hP i ∈ ZB β := by
  rcases (mem_bpts hP).mp (bs_mem hP i) with h | h
  · rw [h]; exact zero_mem _
  · exact caps_subset_ZB h

/-- The partition points are mapped into the partition points by `x ↦ fract (βx)`. -/
theorem fract_mul_mem_bpts {x : ℝ} (hx : x ∈ bpts hP) : Int.fract (β * x) ∈ bpts hP := by
  rcases (mem_bpts hP).mp hx with h | h
  · rw [h, mul_zero, Int.fract_zero]
    exact (mem_bpts hP).mpr (Or.inl rfl)
  · by_cases h0 : Int.fract (β * x) = 0
    · rw [h0]; exact (mem_bpts hP).mpr (Or.inl rfl)
    · have hβ : 0 < β := by linarith [hP.2.1]
      have hy : 0 ≤ β * x := mul_nonneg hβ.le (caps_mem h).1.le
      set j := ⌊β * x⌋₊ with hj
      have hjz : ((j : ℤ) : ℝ) = (⌊β * x⌋ : ℝ) := by
        rw [hj, Int.natCast_floor_eq_floor hy]
      have hfr : Int.fract (β * x) = β * x - j := by
        rw [Int.fract]
        rw [← hjz]
        push_cast; ring
      have hpos := lt_of_le_of_ne (Int.fract_nonneg (β * x)) (Ne.symm h0)
      have hlt1 := Int.fract_lt_one (β * x)
      have hjlt : (j : ℝ) < β * x := by linarith
      have hleg : LegalFrom β x [j] := ⟨hjlt, trivial⟩
      have hmem := capAfter_mem_caps h hleg
      have hcap : capAfter β x [j] = Int.fract (β * x) := by
        show min 1 (β * x - j) = _
        rw [hfr, min_eq_right (by linarith)]
      rw [hcap] at hmem
      exact (mem_bpts hP).mpr (Or.inr hmem)

/-- The types of the tiles `[j + bs i, j + bs (i+1))` of the `1`-periodic partition that start in
`[a, b)`, in increasing order. -/
def qList (a b : ℝ) : List (BT hP) :=
  (List.range (⌈b - ⌊a⌋⌉₊ + 1)).flatMap fun d =>
    (List.finRange (bN hP)).filter fun i =>
      a ≤ ((⌊a⌋ : ℝ) + d) + bl hP i ∧ ((⌊a⌋ : ℝ) + d) + bl hP i < b

/-- The fine `β`-substitution on types. -/
def bsub (k : BT hP) : List (BT hP) := qList hP (β * bl hP k) (β * br hP k)

/-! ### Bounds, `Q`-vertices and the tiles of `qList` -/

theorem bs_nonneg (i : Fin (bN hP + 1)) : 0 ≤ bs hP i := (mem_bpts_bounds hP (bs_mem hP i)).1

theorem bs_le_one (i : Fin (bN hP + 1)) : bs hP i ≤ 1 := (mem_bpts_bounds hP (bs_mem hP i)).2

theorem bl_nonneg (k : BT hP) : 0 ≤ bl hP k := bs_nonneg hP _

theorem br_le_one (k : BT hP) : br hP k ≤ 1 := bs_le_one hP _

theorem bl_lt_one (k : BT hP) : bl hP k < 1 := lt_of_lt_of_le (bl_lt_br hP k) (br_le_one hP k)

theorem br_pos (k : BT hP) : 0 < br hP k := lt_of_le_of_lt (bl_nonneg hP k) (bl_lt_br hP k)

theorem bl_zero' (h : 0 < bN hP) : bl hP ⟨0, h⟩ = 0 := by
  unfold bl
  rw [← bs_zero hP]
  congr 1

theorem bl_strictMono : StrictMono (bl hP) := fun _ _ h =>
  bs_strictMono hP (Fin.castSucc_lt_castSucc_iff.mpr h)

omit [Fact (IsIntegral ℤ β)] in
include hP in
theorem beta_pos : 0 < β := by linarith [hP.2.1]

/-- `v` is a vertex of the `1`-periodic partition. -/
def QV (v : ℝ) : Prop := ∃ (j : ℤ) (i : Fin (bN hP + 1)), v = j + bs hP i

theorem qV_of_fract {v : ℝ} (h : Int.fract v ∈ bpts hP) : QV hP v := by
  obtain ⟨i, hi⟩ := exists_bs_eq hP h
  exact ⟨⌊v⌋, i, by rw [hi, Int.floor_add_fract]⟩

theorem qV_bl (j : ℤ) (k : BT hP) : QV hP (j + bl hP k) := ⟨j, k.castSucc, rfl⟩

theorem qV_br (j : ℤ) (k : BT hP) : QV hP (j + br hP k) := ⟨j, k.succ, rfl⟩

theorem exists_start_eq {v : ℝ} (hv : QV hP v) : ∃ (j : ℤ) (i : BT hP), v = j + bl hP i := by
  obtain ⟨j, i, rfl⟩ := hv
  rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
  · exact ⟨j, i', rfl⟩
  · refine ⟨j + 1, ⟨0, bN_pos hP⟩, ?_⟩
    rw [bl_zero', bs_last]; push_cast; ring

/-- A periodic tile cannot straddle a vertex. -/
theorem end_le_of_start_lt {v : ℝ} (hv : QV hP v) {j : ℤ} {i : BT hP}
    (h : (j : ℝ) + bl hP i < v) : (j : ℝ) + br hP i ≤ v := by
  obtain ⟨J, I, rfl⟩ := hv
  rcases lt_trichotomy j J with hjJ | rfl | hjJ
  · have : (j : ℝ) + 1 ≤ J := by exact_mod_cast hjJ
    linarith [br_le_one hP i, bs_nonneg hP I]
  · have h1 : bs hP i.castSucc < bs hP I := by unfold bl at h; linarith
    have h2 : i.castSucc < I := (bs_strictMono hP).lt_iff_lt.mp h1
    have h3 : i.succ ≤ I := Fin.castSucc_lt_iff_succ_le.mp h2
    have h4 : bs hP i.succ ≤ bs hP I := (bs_strictMono hP).monotone h3
    unfold br; linarith
  · have : (J : ℝ) + 1 ≤ j := by exact_mod_cast hjJ
    linarith [bl_nonneg hP i, bs_le_one hP I]

/-- Start of the periodic tile `(j, i)`. -/
def pst (x : ℤ × BT hP) : ℝ := x.1 + bl hP x.2

/-- End of the periodic tile `(j, i)`. -/
def pen (x : ℤ × BT hP) : ℝ := x.1 + br hP x.2

/-- The periodic tiles starting in `[a, b)`, in increasing order. -/
def qPairs (a b : ℝ) : List (ℤ × BT hP) :=
  (List.range (⌈b - ⌊a⌋⌉₊ + 1)).flatMap fun (d : ℕ) =>
    ((List.finRange (bN hP)).filter fun i =>
      a ≤ ((⌊a⌋ : ℝ) + d) + bl hP i ∧ ((⌊a⌋ : ℝ) + d) + bl hP i < b).map
        fun i => (⌊a⌋ + (d : ℤ), i)

theorem qList_eq (a b : ℝ) : qList hP a b = (qPairs hP a b).map Prod.snd := by
  simp [qList, qPairs, List.map_flatMap, List.map_map, Function.comp_def, List.flatMap_assoc]

theorem mem_qPairs {a b : ℝ} {x : ℤ × BT hP} :
    x ∈ qPairs hP a b ↔ a ≤ pst hP x ∧ pst hP x < b := by
  obtain ⟨j, i⟩ := x
  simp only [qPairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    List.mem_finRange, true_and, decide_eq_true_eq, pst, Prod.mk.injEq]
  constructor
  · rintro ⟨d, hd, i', ⟨h1, h2⟩, rfl, rfl⟩
    push_cast
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have hj1 : ⌊a⌋ ≤ j := by
      have : (⌊a⌋ : ℝ) < j + 1 := by linarith [Int.floor_le a, bl_lt_one hP i]
      have : ⌊a⌋ < j + 1 := by exact_mod_cast this
      omega
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, j = ⌊a⌋ + d := ⟨(j - ⌊a⌋).toNat, by omega⟩
    refine ⟨d, ?_, i, ⟨?_, ?_⟩, rfl, rfl⟩
    · have h3 : ((⌊a⌋ : ℝ) + d) < b := by push_cast at h2; linarith [bl_nonneg hP i]
      have h4 : (d : ℝ) ≤ ⌈b - ⌊a⌋⌉₊ := by linarith [Nat.le_ceil (b - ⌊a⌋)]
      have : d ≤ ⌈b - ⌊a⌋⌉₊ := by exact_mod_cast h4
      omega
    · push_cast at h1; exact h1
    · push_cast at h2; exact h2

theorem pairwise_qPairs (a b : ℝ) :
    (qPairs hP a b).Pairwise (fun x y => pst hP x < pst hP y) := by
  unfold qPairs
  rw [List.pairwise_flatMap]
  constructor
  · intro d _
    rw [List.pairwise_map]
    apply List.Pairwise.filter
    refine (List.pairwise_lt_finRange _).imp ?_
    intro i i' hii'
    simp only [pst]
    have : bl hP i < bl hP i' := bl_strictMono hP hii'
    linarith
  · refine List.pairwise_lt_range.imp ?_
    intro d d' hdd' x hx y hy
    simp only [List.mem_map, List.mem_filter] at hx hy
    obtain ⟨i, -, rfl⟩ := hx
    obtain ⟨i', -, rfl⟩ := hy
    simp only [pst]
    push_cast
    have : (d : ℝ) + 1 ≤ d' := by exact_mod_cast hdd'
    linarith [bl_lt_one hP i, bl_nonneg hP i']

omit [Fact (IsIntegral ℤ β)] in
/-- A sorted list of gap-free, non-overlapping intervals starting at `a`: the `k`-th interval
starts at `a` plus the sum of the first `k` lengths. -/
theorem chain_start {α : Type} (L : List α) (st en : α → ℝ) (a b : ℝ)
    (hsort : L.Pairwise (fun x y => st x < st y))
    (hlt : ∀ x ∈ L, st x < en x)
    (hab : ∀ x ∈ L, a ≤ st x ∧ en x ≤ b)
    (hno : ∀ x ∈ L, ∀ y ∈ L, st x < st y → en x ≤ st y)
    (hnext : ∀ x ∈ L, en x < b → ∃ y ∈ L, st y = en x)
    (hfirst : ∃ x ∈ L, st x = a) :
    ∀ k (hk : k < L.length), st L[k] = a + ((L.take k).map (fun x => en x - st x)).sum := by
  rw [List.pairwise_iff_getElem] at hsort
  intro k
  induction k with
  | zero =>
    intro hk
    obtain ⟨x, hx, hxa⟩ := hfirst
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hx
    simp only [List.take_zero, List.map_nil, List.sum_nil, add_zero]
    have h1 := (hab _ (List.getElem_mem hk)).1
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · exact hxa
    · have := hsort 0 m hk hm hm0
      linarith
  | succ k ih =>
    intro hk
    have hk' : k < L.length := by omega
    have ihk := ih hk'
    rw [List.take_add_one, List.getElem?_eq_getElem hk', Option.toList_some, List.map_append,
      List.sum_append, List.map_singleton, List.sum_singleton]
    have hs := hsort k (k+1) hk' hk (Nat.lt_succ_self k)
    have he := hno _ (List.getElem_mem hk') _ (List.getElem_mem hk) hs
    have hb := (hab _ (List.getElem_mem hk)).2
    have hl := hlt _ (List.getElem_mem hk)
    obtain ⟨y, hy, hye⟩ := hnext _ (List.getElem_mem hk') (by linarith)
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hy
    have hlk := hlt _ (List.getElem_mem hk')
    have hmk : k + 1 ≤ m := by
      by_contra hcon
      rcases Nat.lt_or_ge m k with hmk | hmk
      · have := hsort m k hm hk' hmk; linarith
      · obtain rfl : m = k := by omega
        linarith
    have hle : st L[k+1] ≤ st L[m] := by
      rcases Nat.lt_or_ge (k+1) m with h | h
      · exact (hsort (k+1) m hk hm h).le
      · obtain rfl : m = k + 1 := by omega
        exact le_rfl
    linarith

omit [Fact (IsIntegral ℤ β)] in
theorem chain_total {α : Type} (L : List α) (st en : α → ℝ) (a b : ℝ)
    (hsort : L.Pairwise (fun x y => st x < st y))
    (hlt : ∀ x ∈ L, st x < en x)
    (hab : ∀ x ∈ L, a ≤ st x ∧ en x ≤ b)
    (hno : ∀ x ∈ L, ∀ y ∈ L, st x < st y → en x ≤ st y)
    (hnext : ∀ x ∈ L, en x < b → ∃ y ∈ L, st y = en x)
    (hfirst : ∃ x ∈ L, st x = a) :
    (L.map (fun x => en x - st x)).sum = b - a := by
  have hstart := chain_start L st en a b hsort hlt hab hno hnext hfirst
  have hne : L ≠ [] := by
    obtain ⟨x, hx, -⟩ := hfirst
    exact List.ne_nil_of_mem hx
  have hpos : 0 < L.length := List.length_pos_iff.mpr hne
  have hlast : L.length - 1 < L.length := by omega
  have hend : en L[L.length - 1] = b := by
    by_contra hcon
    have hlt' : en L[L.length - 1] < b :=
      lt_of_le_of_ne (hab _ (List.getElem_mem hlast)).2 hcon
    obtain ⟨y, hy, hye⟩ := hnext _ (List.getElem_mem hlast) hlt'
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hy
    have := hlt _ (List.getElem_mem hlast)
    rcases Nat.lt_or_ge m (L.length - 1) with h | h
    · have := (List.pairwise_iff_getElem.mp hsort) m (L.length - 1) hm hlast h; linarith
    · obtain rfl : m = L.length - 1 := by omega
      linarith
  have hs := hstart (L.length - 1) hlast
  have h1 : L.take (L.length - 1 + 1) = L.take (L.length - 1) ++ [L[L.length - 1]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hlast, Option.toList_some]
  have h2 : L.length - 1 + 1 = L.length := by omega
  rw [h2, List.take_length] at h1
  conv_lhs => rw [h1]
  rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  linarith

theorem qPairs_props {a b : ℝ} (ha : QV hP a) (hb : QV hP b) (hab : a < b) :
    qPairs hP a b ≠ [] ∧
    (∀ x ∈ qPairs hP a b, a ≤ pst hP x ∧ pen hP x ≤ b) ∧
    (∀ k (hk : k < (qPairs hP a b).length), pst hP (qPairs hP a b)[k] =
      a + (((qPairs hP a b).take k).map (fun x => pen hP x - pst hP x)).sum) ∧
    ((qPairs hP a b).map (fun x => pen hP x - pst hP x)).sum = b - a := by
  have hlt : ∀ x ∈ qPairs hP a b, pst hP x < pen hP x := fun x _ => by
    unfold pst pen; linarith [bl_lt_br hP x.2]
  have hab' : ∀ x ∈ qPairs hP a b, a ≤ pst hP x ∧ pen hP x ≤ b := fun x hx => by
    have h := (mem_qPairs hP).mp hx
    exact ⟨h.1, end_le_of_start_lt hP hb h.2⟩
  have hno : ∀ x ∈ qPairs hP a b, ∀ y ∈ qPairs hP a b, pst hP x < pst hP y →
      pen hP x ≤ pst hP y := fun x _ y _ h => end_le_of_start_lt hP (qV_bl hP y.1 y.2) h
  have hnext : ∀ x ∈ qPairs hP a b, pen hP x < b →
      ∃ y ∈ qPairs hP a b, pst hP y = pen hP x := by
    intro x hx h
    obtain ⟨j, i, hji⟩ := exists_start_eq hP (qV_br hP x.1 x.2)
    refine ⟨(j, i), (mem_qPairs hP).mpr ⟨?_, ?_⟩, ?_⟩
    · have := (hab' x hx).1; have := hlt x hx
      simp only [pst, pen] at *; linarith
    · simp only [pst, pen] at *; linarith
    · simp only [pst, pen] at *; linarith
  have hfirst : ∃ x ∈ qPairs hP a b, pst hP x = a := by
    obtain ⟨j, i, hji⟩ := exists_start_eq hP ha
    refine ⟨(j, i), (mem_qPairs hP).mpr ⟨?_, ?_⟩, ?_⟩ <;> simp only [pst] <;> linarith
  refine ⟨?_, hab', chain_start _ _ _ a b (pairwise_qPairs hP a b) hlt hab' hno hnext hfirst,
    chain_total _ _ _ a b (pairwise_qPairs hP a b) hlt hab' hno hnext hfirst⟩
  obtain ⟨x, hx, -⟩ := hfirst
  exact List.ne_nil_of_mem hx

theorem qV_mul_bl (k : BT hP) : QV hP (β * bl hP k) :=
  qV_of_fract hP (fract_mul_mem_bpts hP (bs_mem hP _))

theorem qV_mul_br (k : BT hP) : QV hP (β * br hP k) :=
  qV_of_fract hP (fract_mul_mem_bpts hP (bs_mem hP _))

theorem mul_bl_lt_mul_br (k : BT hP) : β * bl hP k < β * br hP k :=
  mul_lt_mul_of_pos_left (bl_lt_br hP k) (beta_pos hP)

theorem bsub_eq (k : BT hP) :
    bsub hP k = (qPairs hP (β * bl hP k) (β * br hP k)).map Prod.snd := qList_eq hP _ _

theorem bsub_ne_nil (k : BT hP) : bsub hP k ≠ [] := by
  rw [bsub_eq, Ne, List.map_eq_nil_iff]
  exact (qPairs_props hP (qV_mul_bl hP k) (qV_mul_br hP k) (mul_bl_lt_mul_br hP k)).1

theorem bsub_len (k : BT hP) :
    β * (br hP k - bl hP k) = ((bsub hP k).map fun i => br hP i - bl hP i).sum := by
  rw [bsub_eq, List.map_map]
  have := (qPairs_props hP (qV_mul_bl hP k) (qV_mul_br hP k) (mul_bl_lt_mul_br hP k)).2.2.2
  have hf : ((fun i => br hP i - bl hP i) ∘ Prod.snd) =
      (fun x : ℤ × BT hP => pen hP x - pst hP x) := by
    funext x; simp only [Function.comp, pen, pst]; ring
  rw [hf, this]; ring

/-- Barge's `β`-substitution as a tile substitution. -/
def bargeSubst : TSubst where
  A := BT hP
  nA := ⟨⟨0, bN_pos hP⟩⟩
  len k := br hP k - bl hP k
  len_pos k := sub_pos.2 (bl_lt_br hP k)
  sub := bsub hP
  sub_ne_nil := bsub_ne_nil hP
  infl := β
  one_lt_infl := hP.2.1
  len_sub := bsub_len hP

@[simp] theorem bargeSubst_infl : (bargeSubst hP).infl = β := rfl

@[simp] theorem bargeSubst_len (k : BT hP) : (bargeSubst hP).len k = br hP k - bl hP k := rfl

/-- The tiles of the substituted tile: the periodic partition tiles in `β·[bl k, br k)`, moved
along with the tile. -/
theorem mem_subTiles_barge {τ σ : Tile (BT hP)} :
    σ ∈ (bargeSubst hP).subTiles τ ↔
      ∃ j : ℤ, β * bl hP τ.type ≤ j + bl hP σ.type ∧ j + br hP σ.type ≤ β * br hP τ.type ∧
        σ.pos = β * (τ.pos - bl hP τ.type) + j + bl hP σ.type := by
  refine ((bargeSubst hP).mem_subTiles (τ := τ) (σ := σ)).trans ?_
  obtain ⟨-, hmem, hst, -⟩ := qPairs_props hP (qV_mul_bl hP τ.type) (qV_mul_br hP τ.type)
    (mul_bl_lt_mul_br hP τ.type)
  set L := qPairs hP (β * bl hP τ.type) (β * br hP τ.type) with hL
  have hsub : bsub hP τ.type = L.map Prod.snd := bsub_eq hP τ.type
  have hoff : ∀ k, (bargeSubst hP).off τ.type k =
      ((L.take k).map (fun x => pen hP x - pst hP x)).sum := by
    intro k
    show (((bsub hP τ.type).take k).map (fun i => br hP i - bl hP i)).sum = _
    rw [hsub, ← List.map_take, List.map_map]
    congr 2
    funext x
    simp only [Function.comp, pen, pst]
    ring
  have hlen : ((bargeSubst hP).sub τ.type).length = L.length := by
    show (bsub hP τ.type).length = L.length
    rw [hsub, List.length_map]
  have key : ∀ (l : List (BT hP)) (hl : l = L.map Prod.snd) k (hk : k < l.length)
      (hk' : k < L.length), l[k] = (L[k]'hk').2 := by
    intro l hl k hk hk'
    subst hl
    rw [List.getElem_map]
  have hget : ∀ k (hk : k < ((bargeSubst hP).sub τ.type).length),
      ((bargeSubst hP).sub τ.type)[k] = (L[k]'(hlen ▸ hk)).2 := fun k hk =>
    key _ hsub k hk _
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hk' : k < L.length := hlen ▸ hk
    have hx := hmem _ (List.getElem_mem hk')
    have hs := hst k hk'
    refine ⟨(L[k]).1, ?_, ?_, ?_⟩
    · simp only [hget k hk]; exact hx.1
    · simp only [hget k hk]; exact hx.2
    · simp only [hget k hk, hoff k]
      show β * τ.pos + _ = _
      have e : pst hP L[k] = (L[k].1 : ℝ) + bl hP L[k].2 := rfl
      linarith
  · rintro ⟨j, h1, h2, h3⟩
    have hx : ((j, σ.type) : ℤ × BT hP) ∈ L := by
      rw [hL, mem_qPairs]
      refine ⟨h1, ?_⟩
      simp only [pst]
      linarith [bl_lt_br hP σ.type]
    obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hx
    refine ⟨k, hlen ▸ hk, ?_⟩
    have hs := hst k hk
    rw [hkx] at hs
    apply Tile.ext
    · rw [hget k (hlen ▸ hk)]
      simp only [hkx]
    · show σ.pos = β * τ.pos + _
      rw [hoff k]
      have e : pst hP ((j, σ.type) : ℤ × BT hP) = (j : ℝ) + bl hP σ.type := rfl
      linarith

/-! ### Auxiliary lemmas on supertiles -/

theorem right_eq (τ : Tile (BT hP)) :
    (bargeSubst hP).right τ = τ.pos + (br hP τ.type - bl hP τ.type) := rfl

/-- Two tiles of a supertile whose supports overlap are equal. -/
theorem iter_eq_of_overlap {S : TSubst} {n : ℕ} {τ ρ ρ' : Tile S.A} (hρ : ρ ∈ (S.Ψ^[n]) {τ})
    (hρ' : ρ' ∈ (S.Ψ^[n]) {τ}) (h1 : ρ.pos < S.right ρ') (h2 : ρ'.pos < S.right ρ) :
    ρ = ρ' := by
  have b1 := S.iterate_single_bounds n τ hρ
  have b2 := S.iterate_single_bounds n τ hρ'
  have l1 : ρ.pos < S.right ρ := by unfold TSubst.right; linarith [S.len_pos ρ.type]
  have l2 : ρ'.pos < S.right ρ' := by unfold TSubst.right; linarith [S.len_pos ρ'.type]
  obtain ⟨σ, -, hu⟩ := S.existsUnique_iterate_single n τ (max ρ.pos ρ'.pos)
    ⟨le_trans b1.1 (le_max_left _ _), lt_of_lt_of_le (max_lt l1 h2) b1.2⟩
  have e1 := hu ρ ⟨hρ, le_max_left _ _, max_lt l1 h2⟩
  have e2 := hu ρ' ⟨hρ', le_max_right _ _, max_lt h1 l2⟩
  rw [e1, e2]

/-- A tile of a supertile that is not at its left end has a predecessor in the supertile. -/
theorem exists_pred_of_lt {S : TSubst} (n : ℕ) (τ : Tile S.A) {σ' : Tile S.A}
    (hσ' : σ' ∈ (S.Ψ^[n]) {τ}) (hlt : S.infl ^ n * τ.pos < σ'.pos) :
    ∃ σ ∈ (S.Ψ^[n]) {τ}, S.right σ = σ'.pos := by
  induction n generalizing σ' with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Set.mem_singleton_iff] at hσ'
    subst hσ'
    simp at hlt
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hσ' ⊢
    obtain ⟨ρ', hρ', hσ'⟩ := hσ'
    obtain ⟨k, hk, rfl⟩ := S.mem_subTiles.mp hσ'
    cases k with
    | zero =>
      simp only [S.off_zero, add_zero] at hlt ⊢
      have h' : S.infl * (S.infl ^ n * τ.pos) < S.infl * ρ'.pos := by
        rw [pow_succ] at hlt; linarith
      obtain ⟨ρ, hρ, hr⟩ := ih hρ' (lt_of_mul_lt_mul_left h' S.infl_pos.le)
      have hL : 0 < (S.sub ρ.type).length := List.length_pos_of_ne_nil (S.sub_ne_nil _)
      refine ⟨⟨(S.sub ρ.type)[(S.sub ρ.type).length - 1]'(by omega),
        S.infl * ρ.pos + S.off ρ.type ((S.sub ρ.type).length - 1)⟩,
        ⟨ρ, hρ, S.mem_subTiles.mpr ⟨_, by omega, rfl⟩⟩, ?_⟩
      rw [S.right_subTile _ _ _ (by omega), Nat.sub_add_cancel hL, S.off_length]
      unfold TSubst.right at hr
      rw [← hr]
      ring
    | succ m =>
      exact ⟨⟨(S.sub ρ'.type)[m]'(by omega), S.infl * ρ'.pos + S.off ρ'.type m⟩,
        ⟨ρ', hρ', S.mem_subTiles.mpr ⟨m, by omega, rfl⟩⟩, S.right_subTile _ _ _ (by omega)⟩

theorem mem_subW_iter_iff {S : TSubst} (n : ℕ) (τ : Tile S.A) (b : S.A) :
    b ∈ (S.subW^[n]) [τ.type] ↔ ∃ σ ∈ (S.Ψ^[n]) {τ}, σ.type = b := by
  have := congrArg (b ∈ ·) (S.types_iterate_single n τ)
  simp only [Set.mem_image, Set.mem_ofPred_eq, eq_iff_iff] at this
  exact this.symm

theorem subW_iter_mono {S : TSubst} (r : ℕ) {w1 w2 : List S.A} (h : ∀ x ∈ w1, x ∈ w2) :
    ∀ x ∈ (S.subW^[r]) w1, x ∈ (S.subW^[r]) w2 := by
  induction r generalizing w1 w2 with
  | zero => simpa using h
  | succ r ih =>
    simp only [Function.iterate_succ_apply]
    apply ih
    intro x hx
    simp only [TSubst.subW, List.mem_flatMap] at hx ⊢
    obtain ⟨a, ha, hx⟩ := hx
    exact ⟨a, h a ha, hx⟩

/-! ### Arithmetic of the partition -/

theorem succ_of_br_eq_bl {j j' : ℤ} {s t : BT hP} (h : (j : ℝ) + br hP s = j' + bl hP t)
    (ht : t.val ≠ 0) : s.val + 1 = t.val := by
  have ht0 : 0 < bl hP t := by
    have : bl hP ⟨0, bN_pos hP⟩ < bl hP t :=
      bl_strictMono hP (Fin.lt_def.mpr (by simp only; omega))
    rwa [bl_zero'] at this
  have ht1 := bl_lt_one hP t
  have hs0 := br_pos hP s
  have hs1 := br_le_one hP s
  have hjj : j = j' := by
    have h1 : (j : ℝ) - j' < 1 := by linarith
    have h2 : (j' : ℝ) - j < 1 := by linarith
    have h1' : j - j' < 1 := by exact_mod_cast h1
    have h2' : j' - j < 1 := by exact_mod_cast h2
    omega
  subst hjj
  have h3 : bs hP s.succ = bs hP t.castSucc := by unfold br bl at h; linarith
  have h4 := congrArg Fin.val ((bs_strictMono hP).injective h3)
  simpa using h4

theorem val_eq_zero_of_int {j m : ℤ} {t : BT hP} (h : (j : ℝ) + bl hP t = m) : t.val = 0 := by
  have h0 := bl_nonneg hP t
  have h1 := bl_lt_one hP t
  have hm : m = j := by
    have a1 : (m : ℝ) - j < 1 := by linarith
    have a2 : (j : ℝ) - m < 1 := by linarith
    have : m - j < 1 := by exact_mod_cast a1
    have : j - m < 1 := by exact_mod_cast a2
    omega
  subst hm
  have : bl hP t = bl hP ⟨0, bN_pos hP⟩ := by rw [bl_zero']; linarith
  have := congrArg Fin.val ((bl_strictMono hP).injective this)
  simpa using this

theorem eq_of_bl_le_lt {i k : BT hP} (h1 : bl hP i ≤ bl hP k) (h2 : bl hP k < br hP i) :
    i = k := by
  rcases lt_trichotomy i k with h | h | h
  · exfalso
    have : i.succ ≤ k.castSucc := Fin.succ_le_castSucc_iff.mpr h
    have := (bs_strictMono hP).monotone this
    unfold bl br at *; linarith
  · exact h
  · exfalso; have := bl_strictMono hP h; linarith

theorem exists_interval {y : ℝ} (h0 : 0 ≤ y) : ∀ (m : ℕ) (hm : m < bN hP + 1),
    y < β * bs hP ⟨m, hm⟩ → ∃ k : BT hP, k.succ.val ≤ m ∧ β * bl hP k ≤ y ∧ y < β * br hP k
  | 0, hm, h => by
    exfalso
    have : bs hP ⟨0, hm⟩ = 0 := bs_zero hP
    rw [this, mul_zero] at h; linarith
  | m + 1, hm, h => by
    by_cases h' : y < β * bs hP ⟨m, by omega⟩
    · obtain ⟨k, hk, hk1, hk2⟩ := exists_interval h0 m (by omega) h'
      exact ⟨k, by omega, hk1, hk2⟩
    · push Not at h'
      exact ⟨⟨m, by omega⟩, le_rfl, h', h⟩

/-! ### Property 1 -/

theorem pred_type_aux (c : BT hP) (v : ℝ) : ∀ n : ℕ, ∀ σ σ' : Tile (BT hP),
    σ ∈ ((bargeSubst hP).Ψ^[n]) {⟨c, v⟩} → σ' ∈ ((bargeSubst hP).Ψ^[n]) {⟨c, v⟩} →
    (bargeSubst hP).right σ = σ'.pos → σ'.type.val ≠ 0 → σ.type.val + 1 = σ'.type.val := by
  intro n
  induction n with
  | zero =>
    intro σ σ' hσ hσ' hadj _
    simp only [Function.iterate_zero, id_eq] at hσ hσ'
    have e : σ = σ' := hσ.trans hσ'.symm
    subst e
    exfalso
    have := right_eq hP σ
    linarith [bl_lt_br hP σ.type]
  | succ n ih =>
    intro σ σ' hσ hσ' hadj hne
    rw [Function.iterate_succ_apply'] at hσ hσ'
    obtain ⟨ρ, hρ, hσρ⟩ := hσ
    obtain ⟨τ, hτ, hσ'τ⟩ := hσ'
    obtain ⟨j, -, -, hj⟩ := (mem_subTiles_barge hP).mp hσρ
    obtain ⟨j', -, -, hj'⟩ := (mem_subTiles_barge hP).mp hσ'τ
    have hβ := beta_pos hP
    have hX : ρ.pos - bl hP ρ.type = τ.pos - bl hP τ.type := by
      by_cases hρτ : ρ = τ
      · rw [hρτ]
      · have hb1 : β * ρ.pos ≤ σ.pos ∧ (bargeSubst hP).right σ ≤ β * (bargeSubst hP).right ρ :=
          (bargeSubst hP).subTile_bounds hσρ
        have hb2 : β * τ.pos ≤ σ'.pos ∧ (bargeSubst hP).right σ' ≤ β * (bargeSubst hP).right τ :=
          (bargeSubst hP).subTile_bounds hσ'τ
        have hl1 : σ.pos < (bargeSubst hP).right σ := by
          have := right_eq hP σ; linarith [bl_lt_br hP σ.type]
        have hl2 : σ'.pos < (bargeSubst hP).right σ' := by
          have := right_eq hP σ'; linarith [bl_lt_br hP σ'.type]
        have hrt : (bargeSubst hP).right ρ ≤ τ.pos := by
          by_contra hcon
          push Not at hcon
          apply hρτ
          refine iter_eq_of_overlap hρ hτ ?_ hcon
          by_contra hcon2
          push Not at hcon2
          have : β * (bargeSubst hP).right τ ≤ β * ρ.pos := mul_le_mul_of_nonneg_left hcon2 hβ.le
          linarith
        have e1 : β * (bargeSubst hP).right ρ ≤ β * τ.pos := mul_le_mul_of_nonneg_left hrt hβ.le
        have e2' : β * (bargeSubst hP).right ρ = β * τ.pos := by linarith
        have e2 : (bargeSubst hP).right ρ = τ.pos := mul_left_cancel₀ hβ.ne' e2'
        have e3 : σ'.pos = β * τ.pos := by linarith
        have hk : τ.type.val ≠ 0 := by
          intro hk0
          have hτ0 : bl hP τ.type = 0 := by
            have : τ.type = ⟨0, bN_pos hP⟩ := Fin.ext hk0
            rw [this, bl_zero']
          apply hne
          apply val_eq_zero_of_int hP (j := j') (m := 0)
          rw [hτ0] at hj'
          push_cast
          linarith
        have hpred := ih ρ τ hρ hτ e2 hk
        have hbr : br hP ρ.type = bl hP τ.type := by
          rw [br_eq_bl_succ hP ρ.type (by omega)]
          congr 1
          exact Fin.ext hpred
        have := right_eq hP ρ
        linarith
    have := right_eq hP σ
    have hX' : β * (ρ.pos - bl hP ρ.type) = β * (τ.pos - bl hP τ.type) := by rw [hX]
    have key : (j : ℝ) + br hP σ.type = j' + bl hP σ'.type := by linarith
    exact succ_of_br_eq_bl hP key hne

/-! ### The auxiliary half tiling -/

/-- The type `0` (auxiliary copy of `b0`). -/
def bz : BT hP := ⟨0, bN_pos hP⟩

/-- Auxiliary copy of `T0`. -/
def TZ : Set (Tile (BT hP)) := ⋃ n : ℕ, ((bargeSubst hP).Ψ^[n]) {⟨bz hP, 0⟩}

theorem bl_bz : bl hP (bz hP) = 0 := bl_zero' hP _

theorem mem_TZ {τ : Tile (BT hP)} : τ ∈ TZ hP ↔ ∃ n : ℕ, τ ∈ ((bargeSubst hP).Ψ^[n]) {⟨bz hP, 0⟩} :=
  Set.mem_iUnion

theorem start_mem_Ψ' : (⟨bz hP, 0⟩ : Tile (BT hP)) ∈ (bargeSubst hP).Ψ {⟨bz hP, 0⟩} := by
  refine ⟨⟨bz hP, 0⟩, Set.mem_singleton _, ?_⟩
  refine (mem_subTiles_barge hP).mpr ⟨0, ?_, ?_, ?_⟩
  · simp [bl_bz]
  · simp only [Int.cast_zero, zero_add]
    have := br_pos hP (bz hP)
    nlinarith [hP.2.1]
  · simp [bl_bz]

theorem iter_mono_TZ {m n : ℕ} (h : m ≤ n) :
    ((bargeSubst hP).Ψ^[m]) {⟨bz hP, 0⟩} ⊆ ((bargeSubst hP).Ψ^[n]) {⟨bz hP, 0⟩} := by
  have step : ∀ k, ((bargeSubst hP).Ψ^[k]) {⟨bz hP, 0⟩} ⊆
      ((bargeSubst hP).Ψ^[k+1]) {⟨bz hP, 0⟩} := by
    intro k
    induction k with
    | zero =>
      simp only [Function.iterate_zero, id_eq, zero_add, Function.iterate_one,
        Set.singleton_subset_iff]
      exact start_mem_Ψ' hP
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' _ (k + 1)]
      exact (bargeSubst hP).Ψ_mono ih
  exact monotone_nat_of_le_succ step h

theorem Ψ_TZ : (bargeSubst hP).Ψ (TZ hP) = TZ hP := by
  ext σ
  constructor
  · rintro ⟨τ, hτ, hσ⟩
    obtain ⟨n, hn⟩ := (mem_TZ hP).mp hτ
    refine (mem_TZ hP).mpr ⟨n + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    exact ⟨τ, hn, hσ⟩
  · intro hσ
    obtain ⟨n, hn⟩ := (mem_TZ hP).mp hσ
    have := iter_mono_TZ hP (Nat.le_succ n) hn
    rw [Function.iterate_succ_apply'] at this
    obtain ⟨τ, hτ, hστ⟩ := this
    exact ⟨τ, (mem_TZ hP).mpr ⟨n, hτ⟩, hστ⟩

theorem existsUnique_TZ {x : ℝ} (hx : 0 ≤ x) :
    ∃! τ, τ ∈ TZ hP ∧ τ.pos ≤ x ∧ x < (bargeSubst hP).right τ := by
  have hr : (bargeSubst hP).right ⟨bz hP, 0⟩ = br hP (bz hP) := by
    show (0:ℝ) + (br hP (bz hP) - bl hP (bz hP)) = _
    rw [bl_bz]; ring
  have hbr := br_pos hP (bz hP)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (x / br hP (bz hP)) hP.2.1
  have hx' : (bargeSubst hP).infl ^ n * (⟨bz hP, 0⟩ : Tile (BT hP)).pos ≤ x ∧
      x < (bargeSubst hP).infl ^ n * (bargeSubst hP).right ⟨bz hP, 0⟩ := by
    rw [hr, bargeSubst_infl]
    refine ⟨by simp [hx], ?_⟩
    rwa [div_lt_iff₀ hbr] at hn
  obtain ⟨τ, ⟨hτ, h1, h2⟩, -⟩ := (bargeSubst hP).existsUnique_iterate_single n ⟨bz hP, 0⟩ x hx'
  refine ⟨τ, ⟨(mem_TZ hP).mpr ⟨n, hτ⟩, h1, h2⟩, ?_⟩
  rintro τ' ⟨hτ', h1', h2'⟩
  obtain ⟨m, hm⟩ := (mem_TZ hP).mp hτ'
  have hτ'' := iter_mono_TZ hP (le_max_left m n) hm
  have hτn := iter_mono_TZ hP (le_max_right m n) hτ
  exact iter_eq_of_overlap hτ'' hτn (by linarith) (by linarith)

theorem pos_nonneg_TZ {τ : Tile (BT hP)} (hτ : τ ∈ TZ hP) : 0 ≤ τ.pos := by
  obtain ⟨n, hn⟩ := (mem_TZ hP).mp hτ
  have := ((bargeSubst hP).iterate_single_bounds n ⟨bz hP, 0⟩ hn).1
  simpa using this

theorem exists_legal_aux : ∀ (n : ℕ) (τ : Tile (BT hP)),
    τ ∈ ((bargeSubst hP).Ψ^[n]) {⟨bz hP, 0⟩} →
    ∃ l : List ℕ, Legal β l ∧ τ.pos - bl hP τ.type = hornerR β l ∧
      br hP τ.type ≤ capAfter β 1 l := by
  intro n
  induction n with
  | zero =>
    intro τ hn
    simp only [Function.iterate_zero, id_eq] at hn
    subst hn
    exact ⟨[], trivial, by simp [bl_bz], br_le_one hP _⟩
  | succ n ih =>
    intro τ hn
    rw [Function.iterate_succ_apply'] at hn
    obtain ⟨ρ, hρ, hσ⟩ := hn
    obtain ⟨l, hl, hX, hc⟩ := ih ρ hρ
    obtain ⟨j, h1, h2, h3⟩ := (mem_subTiles_barge hP).mp hσ
    have hβ := beta_pos hP
    have hj0 : 0 ≤ j := by
      have : (0:ℝ) ≤ β * bl hP ρ.type := mul_nonneg hβ.le (bl_nonneg hP _)
      have : (-1 : ℝ) < j := by linarith [bl_lt_one hP τ.type]
      have : (-1 : ℤ) < j := by exact_mod_cast this
      omega
    lift j to ℕ using hj0
    push_cast at h1 h2 h3
    have hbc : β * br hP ρ.type ≤ β * capAfter β 1 l := mul_le_mul_of_nonneg_left hc hβ.le
    have hjc : (j : ℝ) < β * capAfter β 1 l := by linarith [br_pos hP τ.type]
    refine ⟨l ++ [j], ?_, ?_, ?_⟩
    · exact (legalFrom_append β 1 l [j]).mpr ⟨hl, hjc, trivial⟩
    · rw [hornerR_append, ← hX]; linarith
    · rw [capAfter_append]
      show br hP τ.type ≤ min 1 (β * capAfter β 1 l - j)
      exact le_min (br_le_one hP _) (by linarith)

theorem exists_legal_TZ {τ : Tile (BT hP)} (hτ : τ ∈ TZ hP) :
    ∃ l : List ℕ, Legal β l ∧ τ.pos - bl hP τ.type = hornerR β l ∧
      br hP τ.type ≤ capAfter β 1 l := by
  obtain ⟨n, hn⟩ := (mem_TZ hP).mp hτ
  exact exists_legal_aux hP n τ hn

theorem block0_mem_TZ (k : BT hP) : (⟨k, bl hP k⟩ : Tile (BT hP)) ∈ TZ hP := by
  obtain ⟨τ, ⟨hτ, h1, h2⟩, -⟩ := existsUnique_TZ hP (bl_nonneg hP k)
  obtain ⟨l, hl, hX, -⟩ := exists_legal_TZ hP hτ
  have hv : hornerR β l = 0 := by
    obtain ⟨u, hu, hval, hlead⟩ := exists_strip hP.2.1 l hl
    rcases hlead with rfl | hlead
    · rw [← hval]; rfl
    · exfalso
      have : (1:ℝ) ≤ β ^ (u.length - 1) := one_le_pow₀ hP.2.1.le
      have : τ.pos - bl hP τ.type < 1 := by linarith [bl_nonneg hP τ.type, bl_lt_one hP k]
      linarith
  rw [hv] at hX
  have hpos : τ.pos = bl hP τ.type := by linarith
  have := right_eq hP τ
  rw [hpos] at this
  have htype : τ.type = k := eq_of_bl_le_lt hP (by linarith) (by linarith)
  have : τ = ⟨k, bl hP k⟩ := Tile.ext htype (by rw [hpos, htype])
  rw [← this]; exact hτ

theorem block_mem_TZ : ∀ (l : List ℕ), Legal β l → ∀ (k : BT hP), br hP k ≤ capAfter β 1 l →
    (⟨k, hornerR β l + bl hP k⟩ : Tile (BT hP)) ∈ TZ hP := by
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro _ k _
    simp only [hornerR_nil, zero_add]
    exact block0_mem_TZ hP k
  | append_singleton l j ih =>
    intro hl k' hk'
    have hl' := (legalFrom_append β 1 l [j]).mp hl
    obtain ⟨hl, hj, -⟩ := hl'
    rw [capAfter_append] at hk'
    have hk'' : br hP k' ≤ β * capAfter β 1 l - j := le_trans hk' (min_le_right _ _)
    have hcmem : capAfter β 1 l ∈ caps β := capAfter_mem_caps (one_mem_caps β) hl
    obtain ⟨m, hm⟩ := exists_bs_eq hP ((mem_bpts hP).mpr (Or.inr hcmem))
    have hy0 : (0:ℝ) ≤ j + bl hP k' := add_nonneg (Nat.cast_nonneg j) (bl_nonneg hP k')
    have hy1 : (j : ℝ) + bl hP k' < β * bs hP ⟨m.val, m.isLt⟩ := by
      rw [show (⟨m.val, m.isLt⟩ : Fin (bN hP + 1)) = m from rfl, hm]
      linarith [bl_lt_br hP k']
    obtain ⟨k, hkm, hk1, hk2⟩ := exists_interval hP hy0 m.val m.isLt hy1
    have hkc : br hP k ≤ capAfter β 1 l := by
      rw [← hm]
      exact (bs_strictMono hP).monotone (Fin.le_iff_val_le_val.mpr hkm)
    have hτ := ih hl k hkc
    rw [← Ψ_TZ]
    refine ⟨_, hτ, ?_⟩
    refine (mem_subTiles_barge hP).mpr ⟨j, ?_, ?_, ?_⟩
    · simpa using hk1
    · have := end_le_of_start_lt hP (qV_mul_br hP k) (j := (j : ℤ)) (i := k')
        (by push_cast; linarith)
      simpa using this
    · simp only [hornerR_append]
      push_cast
      ring

theorem bz_mem_bsub : bz hP ∈ bsub hP (bz hP) := by
  obtain ⟨τ, hτ, hσ⟩ := start_mem_Ψ' hP
  rw [Set.mem_singleton_iff] at hτ
  subst hτ
  obtain ⟨k, hk, he⟩ := (bargeSubst hP).mem_subTiles.mp hσ
  have h : ∀ (l : List (BT hP)) (k : ℕ) (hk : k < l.length), bz hP = l[k] → bz hP ∈ l :=
    fun l k hk h => h ▸ List.getElem_mem hk
  exact h _ k hk (congrArg Tile.type he)

theorem bz_mem_iter (r : ℕ) : bz hP ∈ ((bargeSubst hP).subW^[r]) [bz hP] := by
  induction r with
  | zero =>
    show bz hP ∈ ([bz hP] : List (BT hP))
    exact List.mem_singleton_self _
  | succ r ih =>
    rw [Function.iterate_succ_apply]
    refine subW_iter_mono r ?_ _ ih
    intro x hx
    have hx' : x = bz hP := List.mem_singleton.mp hx
    subst hx'
    show bz hP ∈ ([bz hP] : List (BT hP)).flatMap (bsub hP)
    exact List.mem_flatMap.mpr ⟨bz hP, List.mem_singleton_self _, bz_mem_bsub hP⟩

theorem exists_bz_mem (k : BT hP) : ∃ n, bz hP ∈ ((bargeSubst hP).subW^[n]) [k] := by
  have hlen := sub_pos.2 (bl_lt_br hP k)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / (br hP k - bl hP k)) hP.2.1
  refine ⟨n, ?_⟩
  by_contra hno
  have hno' : ∀ σ ∈ ((bargeSubst hP).Ψ^[n]) {(⟨k, 0⟩ : Tile (BT hP))}, σ.type ≠ bz hP :=
    fun σ hσ he => hno ((mem_subW_iter_iff (S := bargeSubst hP) n ⟨k, 0⟩ (bz hP)).mpr ⟨σ, hσ, he⟩)
  have claim : ∀ t : ℕ, ∀ σ : Tile (BT hP), σ ∈ ((bargeSubst hP).Ψ^[n]) {⟨k, 0⟩} →
      σ.type.val = t → σ.pos ≤ bl hP σ.type := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro σ hσ ht
      have hb := ((bargeSubst hP).iterate_single_bounds n ⟨k, 0⟩ hσ).1
      simp only [mul_zero] at hb
      rcases eq_or_lt_of_le hb with h0 | h0
      · rw [← h0]; exact bl_nonneg hP _
      · have h0' : (bargeSubst hP).infl ^ n * (⟨k, 0⟩ : Tile (BT hP)).pos < σ.pos := by
          simpa using h0
        obtain ⟨ρ, hρ, hr⟩ := exists_pred_of_lt n ⟨k, 0⟩ hσ h0'
        have hne : σ.type.val ≠ 0 := fun h => hno' σ hσ (Fin.ext h)
        have hpred := pred_type_aux hP k 0 n ρ σ hρ hσ hr hne
        have hρle := ih ρ.type.val (by omega) ρ hρ rfl
        have hbr : br hP ρ.type = bl hP σ.type := by
          rw [br_eq_bl_succ hP ρ.type (by omega)]
          congr 1
          exact Fin.ext hpred
        have := right_eq hP ρ
        linarith
  have hlen1 : (1 : ℝ) < (bargeSubst hP).infl ^ n * (bargeSubst hP).right ⟨k, 0⟩ := by
    show (1:ℝ) < β ^ n * ((0:ℝ) + (br hP k - bl hP k))
    rw [zero_add]
    rwa [div_lt_iff₀ hlen] at hn
  obtain ⟨σ, ⟨hσ, h1, h2⟩, -⟩ :=
    (bargeSubst hP).existsUnique_iterate_single n ⟨k, 0⟩ 1 ⟨by simp, hlen1⟩
  have := claim _ σ hσ rfl
  have := right_eq hP σ
  linarith [br_le_one hP σ.type]

theorem bz_mem_iter_ge (k : BT hP) : ∃ n, ∀ m, n ≤ m → bz hP ∈ ((bargeSubst hP).subW^[m]) [k] := by
  obtain ⟨n, hn⟩ := exists_bz_mem hP k
  refine ⟨n, fun m hm => ?_⟩
  obtain ⟨r, rfl⟩ : ∃ r, m = r + n := ⟨m - n, by omega⟩
  rw [Function.iterate_add_apply]
  refine subW_iter_mono r ?_ _ (bz_mem_iter hP r)
  intro x hx
  have hx' : x = bz hP := List.mem_singleton.mp hx
  subst hx'
  exact hn

theorem all_mem_iter_bz : ∃ M, ∀ k : BT hP, k ∈ ((bargeSubst hP).subW^[M]) [bz hP] := by
  have h : ∀ k : BT hP, ∃ n, (⟨k, bl hP k⟩ : Tile (BT hP)) ∈
      ((bargeSubst hP).Ψ^[n]) {⟨bz hP, 0⟩} := fun k => (mem_TZ hP).mp (block0_mem_TZ hP k)
  choose nk hnk using h
  refine ⟨Finset.univ.sup nk, fun k => ?_⟩
  have hk := iter_mono_TZ hP (Finset.le_sup (f := nk) (Finset.mem_univ k)) (hnk k)
  exact (mem_subW_iter_iff (S := bargeSubst hP) _ ⟨bz hP, 0⟩ k).mpr ⟨⟨k, bl hP k⟩, hk, rfl⟩

theorem len_mem_ZB (k : BT hP) : (bargeSubst hP).len k ∈ ZB β :=
  sub_mem (bs_mem_ZB hP _) (bs_mem_ZB hP _)

theorem primitive_barge : (bargeSubst hP).Primitive := by
  obtain ⟨M, hM⟩ := all_mem_iter_bz hP
  have h := bz_mem_iter_ge hP
  choose nz hnz using h
  refine ⟨M + (Finset.univ.sup nz + 1), by omega, fun a b => ?_⟩
  rw [Function.iterate_add_apply]
  refine subW_iter_mono M ?_ _ (hM b)
  intro x hx
  have hx' : x = bz hP := List.mem_singleton.mp hx
  subst hx'
  exact hnz a _ (le_trans (Finset.le_sup (f := nz) (Finset.mem_univ a)) (Nat.le_succ _))

theorem isPisotOver_barge (hβ : ∀ n : ℤ, β ≠ n) : (bargeSubst hP).IsPisotOver β :=
  ⟨rfl, hP, hβ, len_mem_ZB hP, primitive_barge hP⟩

/-! ### The half tiling `T0` and greedy digits -/

/-- The type `0` (the prototile `[0, bs 1]`). -/
def b0 : BT hP := ⟨0, bN_pos hP⟩

/-- The half tiling `⋃ₙ Ψⁿ{⟨0, 0⟩}` of `[0, ∞)`. -/
def T0 : Set (Tile (BT hP)) := ⋃ n : ℕ, ((bargeSubst hP).Ψ^[n]) {⟨b0 hP, 0⟩}

theorem start_mem_Ψ : (⟨b0 hP, 0⟩ : Tile (BT hP)) ∈ (bargeSubst hP).Ψ {⟨b0 hP, 0⟩} :=
  start_mem_Ψ' hP

theorem Ψ_T0 : (bargeSubst hP).Ψ (T0 hP) = T0 hP :=
  Ψ_TZ hP

/-- Every point of `[0, ∞)` lies in exactly one tile of `T0`. -/
theorem existsUnique_T0 {x : ℝ} (hx : 0 ≤ x) :
    ∃! τ, τ ∈ T0 hP ∧ τ.pos ≤ x ∧ x < (bargeSubst hP).right τ :=
  existsUnique_TZ hP hx

theorem pos_nonneg_of_mem_T0 {τ : Tile (BT hP)} (hτ : τ ∈ T0 hP) : 0 ≤ τ.pos :=
  pos_nonneg_TZ hP hτ

/-- Tiles of `T0` sit at block starts `hornerR l`, `l` legal, at the offset of their type. -/
theorem exists_legal_of_mem_T0 {τ : Tile (BT hP)} (hτ : τ ∈ T0 hP) :
    ∃ l : List ℕ, Legal β l ∧ τ.pos - bl hP τ.type = hornerR β l ∧
      br hP τ.type ≤ capAfter β 1 l :=
  exists_legal_TZ hP hτ

/-- Conversely every legal word starts a block of tiles of `T0`. -/
theorem block_mem_T0 {l : List ℕ} (hl : Legal β l) {k : BT hP}
    (hk : br hP k ≤ capAfter β 1 l) : (⟨k, hornerR β l + bl hP k⟩ : Tile (BT hP)) ∈ T0 hP :=
  block_mem_TZ hP l hl k hk

theorem b0_mem_T0 {l : List ℕ} (hl : Legal β l) :
    (⟨b0 hP, hornerR β l⟩ : Tile (BT hP)) ∈ T0 hP := by
  have hc : capAfter β 1 l ∈ caps β := capAfter_mem_caps (one_mem_caps β) hl
  obtain ⟨m, hm⟩ := exists_bs_eq hP ((mem_bpts hP).mpr (Or.inr hc))
  have hm0 : m.val ≠ 0 := by
    intro h0
    have : m = 0 := Fin.ext h0
    rw [this, bs_zero] at hm
    exact zero_not_mem_caps (hm ▸ hc)
  have hk : br hP (b0 hP) ≤ capAfter β 1 l := by
    rw [← hm]
    unfold br
    apply (bs_strictMono hP).monotone
    rw [Fin.le_iff_val_le_val]
    simp only [b0, Fin.val_succ]
    omega
  have := block_mem_T0 hP hl hk
  have hb : bl hP (b0 hP) = 0 := bl_zero' hP _
  rw [hb, add_zero] at this
  exact this

/-- Barge's Property 1: in a supertile, a tile of type `k ≥ 1` is preceded by a tile of type
`k − 1`. -/
theorem pred_type_of_adjacent {n : ℕ} {c : BT hP} {v : ℝ} {σ σ' : Tile (BT hP)}
    (hσ : σ ∈ ((bargeSubst hP).Ψ^[n]) {⟨c, v⟩}) (hσ' : σ' ∈ ((bargeSubst hP).Ψ^[n]) {⟨c, v⟩})
    (hadj : (bargeSubst hP).right σ = σ'.pos) (hne : σ'.type.val ≠ 0) :
    σ.type.val + 1 = σ'.type.val :=
  pred_type_aux hP c v n σ σ' hσ hσ' hadj hne

/-- The type `0` has a legal predecessor. -/
theorem legal2_pred_b0 : ∃ b, (bargeSubst hP).Legal2 b (b0 hP) := by
  have hN := bN_pos hP
  let bL : BT hP := ⟨bN hP - 1, by omega⟩
  have hbL : br hP bL = 1 := by
    unfold br
    rw [← bs_last hP]
    congr 1
    ext
    simp only [bL, Fin.val_succ, Fin.val_last]
    omega
  have h1 := block_mem_T0 hP (l := []) trivial (k := bL) (by rw [hbL]; exact le_rfl)
  have h2 := b0_mem_T0 hP (l := [1]) ⟨by simpa using hP.2.1, trivial⟩
  obtain ⟨m1, hm1⟩ := (mem_TZ hP).mp h1
  obtain ⟨m2, hm2⟩ := (mem_TZ hP).mp h2
  refine ⟨bL, max m1 m2, b0 hP, 1, ?_, ?_⟩
  · have := iter_mono_TZ hP (le_max_left m1 m2) hm1
    have e : (⟨bL, 1 - (bargeSubst hP).len bL⟩ : Tile (BT hP)) =
        ⟨bL, hornerR β [] + bl hP bL⟩ := by
      ext
      · rfl
      · simp only [bargeSubst_len, hbL, hornerR_nil]
        ring
    exact e ▸ this
  · have := iter_mono_TZ hP (le_max_right m1 m2) hm2
    have e : hornerR β [1] = 1 := by simp [hornerR]
    rw [e] at this
    exact this

end

end GelfondSarnak.Barge
