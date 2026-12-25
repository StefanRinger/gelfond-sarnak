import GelfondSarnak.Morphic.CopyCount

/-!
# Window counts in segments of concatenated tiles

List lemmas for the covering argument in the proof of d:tile-frequencies (Paper,
Appendix E): a segment of a concatenation of blocks is a partial block, a run of complete
blocks and a partial block (`drop_take_flatMap_eq`); window counts of concatenations are
bounded above and below by the counts in the blocks (`windowCount_flatMap_le`,
`windowCount_flatMap_ge'`); and the total length of the blocks without "active" symbols is
bounded by the number of windows of length `2l + 1` without active symbols plus `2l` per
active block (`nonActive_length_le_windowCount`): "outside the selected complete active
`m`-tiles, a position is either within `l` of a tile boundary ... or in a translate of
`A_l`".
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

/-! ### Upper bounds -/

theorem windowCount_append_le_length (K : ℕ) (Q : (Fin K → ℂ) → Prop) (U U' : List ℂ) :
    windowCount K Q (U ++ U') ≤ U.length + windowCount K Q U' := by
  classical
  unfold windowCount
  set s' := (Finset.range (U'.length + 1 - K)).filter fun j => Q (window K U' j) with hs'
  calc ((Finset.range ((U ++ U').length + 1 - K)).filter fun j => Q (window K (U ++ U') j)).card
      ≤ (Finset.range U.length ∪ s'.map (addLeftEmbedding U.length)).card := by
        apply Finset.card_le_card
        intro j hj
        rw [Finset.mem_filter, Finset.mem_range, List.length_append] at hj
        rw [Finset.mem_union, Finset.mem_range, Finset.mem_map]
        by_cases hjU : j < U.length
        · exact Or.inl hjU
        · right
          refine ⟨j - U.length, ?_, by simp only [addLeftEmbedding_apply]; omega⟩
          rw [hs', Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, ?_⟩
          have : window K (U ++ U') j = window K U' (j - U.length) := by
            funext i
            simp only [window]
            rw [List.getD_append_right _ _ _ _ (by omega)]
            congr 1
            omega
          rw [← this]
          exact hj.2
    _ ≤ (Finset.range U.length).card + (s'.map (addLeftEmbedding U.length)).card :=
        Finset.card_union_le _ _
    _ = U.length + s'.card := by rw [Finset.card_range, Finset.card_map]

theorem windowCount_append_le (K : ℕ) (Q : (Fin K → ℂ) → Prop) (U U' : List ℂ) :
    windowCount K Q (U ++ U') ≤ windowCount K Q U + (K - 1) + windowCount K Q U' := by
  classical
  unfold windowCount
  set s₁ := (Finset.range (U.length + 1 - K)).filter fun j => Q (window K U j) with hs₁
  set s' := (Finset.range (U'.length + 1 - K)).filter fun j => Q (window K U' j) with hs'
  calc ((Finset.range ((U ++ U').length + 1 - K)).filter fun j => Q (window K (U ++ U') j)).card
      ≤ (s₁ ∪ Finset.Ico (U.length + 1 - K) U.length ∪
          s'.map (addLeftEmbedding U.length)).card := by
        apply Finset.card_le_card
        intro j hj
        rw [Finset.mem_filter, Finset.mem_range, List.length_append] at hj
        rw [Finset.mem_union, Finset.mem_union, Finset.mem_Ico, Finset.mem_map]
        by_cases hjU : j < U.length
        · by_cases hj1 : j < U.length + 1 - K
          · left; left
            rw [hs₁, Finset.mem_filter, Finset.mem_range]
            refine ⟨hj1, ?_⟩
            have : window K (U ++ U') j = window K U j := by
              funext i
              have hi := i.isLt
              simp only [window]
              rw [List.getD_append _ _ _ _ (by omega)]
            rw [← this]
            exact hj.2
          · left; right
            exact ⟨by omega, hjU⟩
        · right
          refine ⟨j - U.length, ?_, by simp only [addLeftEmbedding_apply]; omega⟩
          rw [hs', Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, ?_⟩
          have : window K (U ++ U') j = window K U' (j - U.length) := by
            funext i
            simp only [window]
            rw [List.getD_append_right _ _ _ _ (by omega)]
            congr 1
            omega
          rw [← this]
          exact hj.2
    _ ≤ (s₁ ∪ Finset.Ico (U.length + 1 - K) U.length).card +
          (s'.map (addLeftEmbedding U.length)).card := Finset.card_union_le _ _
    _ ≤ s₁.card + (Finset.Ico (U.length + 1 - K) U.length).card +
          (s'.map (addLeftEmbedding U.length)).card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ s₁.card + (K - 1) + s'.card := by
        rw [Nat.card_Ico, Finset.card_map]
        omega

theorem windowCount_le_length (K : ℕ) (hK : 1 ≤ K) (Q : (Fin K → ℂ) → Prop) (U : List ℂ) :
    windowCount K Q U ≤ U.length := (windowCount_le K Q U).trans (by omega)

theorem windowCount_le_append_left (K : ℕ) (hK : 1 ≤ K) (Q : (Fin K → ℂ) → Prop)
    (U M : List ℂ) : windowCount K Q M ≤ windowCount K Q (U ++ M) :=
  le_trans (Nat.le_add_left _ _) (windowCount_append_ge K hK Q U M)

theorem windowCount_le_append_right (K : ℕ) (hK : 1 ≤ K) (Q : (Fin K → ℂ) → Prop)
    (M U : List ℂ) : windowCount K Q M ≤ windowCount K Q (M ++ U) :=
  le_trans (Nat.le_add_right _ _) (windowCount_append_ge K hK Q M U)

/-- Upper bound for a concatenation of blocks: a marked block contributes its own windows
and at most `K − 1` crossing windows, an unmarked block at most its length. -/
theorem windowCount_flatMap_le (K : ℕ) (hK : 1 ≤ K) (Q : (Fin K → ℂ) → Prop) {α : Type*}
    (g : α → List ℂ) (p : α → Prop) [DecidablePred p] (L : List α) :
    windowCount K Q (L.flatMap g) ≤
      (L.map fun c => if p c then windowCount K Q (g c) + (K - 1) else (g c).length).sum := by
  induction L with
  | nil =>
    have := windowCount_le K Q []
    simp only [List.flatMap_nil, List.length_nil, List.map_nil, List.sum_nil] at this ⊢
    omega
  | cons c L ih =>
    rw [List.flatMap_cons, List.map_cons, List.sum_cons]
    by_cases hc : p c
    · rw [if_pos hc]
      have := windowCount_append_le K Q (g c) (L.flatMap g)
      omega
    · rw [if_neg hc]
      have := windowCount_append_le_length K Q (g c) (L.flatMap g)
      omega

/-- Lower bound for a concatenation of blocks by the windows of the marked blocks. -/
theorem windowCount_flatMap_ge' (K : ℕ) (hK : 1 ≤ K) (Q : (Fin K → ℂ) → Prop) {α : Type*}
    (g : α → List ℂ) (p : α → Prop) [DecidablePred p] (L : List α) :
    (L.map fun c => if p c then windowCount K Q (g c) else 0).sum ≤
      windowCount K Q (L.flatMap g) := by
  induction L with
  | nil => simp
  | cons c L ih =>
    rw [List.flatMap_cons, List.map_cons, List.sum_cons]
    refine le_trans ?_ (windowCount_append_ge K hK Q _ _)
    by_cases hc : p c
    · rw [if_pos hc]
      omega
    · rw [if_neg hc]
      omega

/-! ### Segments of concatenations -/

theorem take_flatMap_eq {α : Type*} (g : α → List ℂ) (B : ℕ) (hB : ∀ c, (g c).length ≤ B)
    (L : List α) (H : ℕ) :
    ∃ (mid : List α) (pre : List ℂ), (L.flatMap g).take H = mid.flatMap g ++ pre ∧
      pre.length ≤ B := by
  induction L generalizing H with
  | nil => exact ⟨[], [], by simp, by simp⟩
  | cons c L ih =>
    rw [List.flatMap_cons]
    by_cases hH : H ≤ (g c).length
    · refine ⟨[], (g c).take H, ?_, by rw [List.length_take]; exact (min_le_right _ _).trans (hB c)⟩
      rw [List.take_append_of_le_length hH]
      simp
    · obtain ⟨mid, pre, h1, h2⟩ := ih (H - (g c).length)
      refine ⟨c :: mid, pre, ?_, h2⟩
      rw [List.take_append, List.take_of_length_le (by omega), h1, List.flatMap_cons,
        List.append_assoc]

/-- A segment of a concatenation of blocks is a final piece of a block, a run of complete
blocks and an initial piece of a block. -/
theorem drop_take_flatMap_eq {α : Type*} (g : α → List ℂ) (B : ℕ) (hB : ∀ c, (g c).length ≤ B)
    (L : List α) (n H : ℕ) :
    ∃ (suf : List ℂ) (mid : List α) (pre : List ℂ),
      ((L.flatMap g).drop n).take H = suf ++ mid.flatMap g ++ pre ∧ suf.length ≤ B ∧
        pre.length ≤ B := by
  induction L generalizing n with
  | nil => exact ⟨[], [], [], by simp, by simp, by simp⟩
  | cons c L ih =>
    rw [List.flatMap_cons]
    by_cases hn : (g c).length ≤ n
    · rw [List.drop_append, List.drop_eq_nil_of_le hn, List.nil_append]
      exact ih (n - (g c).length)
    · rw [List.drop_append_of_le_length (by omega)]
      by_cases hH : H ≤ ((g c).drop n).length
      · refine ⟨((g c).drop n).take H, [], [], ?_, ?_, by simp⟩
        · rw [List.take_append_of_le_length hH]
          simp
        · rw [List.length_take, List.length_drop]
          exact (min_le_right _ _).trans ((Nat.sub_le _ _).trans (hB c))
      · obtain ⟨mid, pre, h1, h2⟩ := take_flatMap_eq g B hB L (H - ((g c).drop n).length)
        refine ⟨(g c).drop n, mid, pre, ?_,
          by rw [List.length_drop]; exact (Nat.sub_le _ _).trans (hB c), h2⟩
        rw [List.take_append, List.take_of_length_le (by omega), h1, List.append_assoc]

/-! ### Blocks without active symbols -/

/-- The first index of a symbol of `S` (or the length). -/
def firstStop (S : Finset ℂ) (R : List ℂ) : ℕ := R.findIdx fun v => decide (v ∈ S)

theorem firstStop_le (S : Finset ℂ) (R : List ℂ) : firstStop S R ≤ R.length :=
  List.findIdx_le_length

theorem getD_notMem_of_lt_firstStop (S : Finset ℂ) (R : List ℂ) {i : ℕ}
    (h : i < firstStop S R) : i < R.length ∧ R.getD i 0 ∉ S := by
  have hlt : i < R.length := lt_of_lt_of_le h (firstStop_le S R)
  refine ⟨hlt, ?_⟩
  have := List.not_of_lt_findIdx h
  rw [List.getD_eq_getElem _ _ hlt]
  simpa using this

theorem firstStop_append_of_forall (S : Finset ℂ) (U R : List ℂ) (hU : ∀ v ∈ U, v ∉ S) :
    firstStop S (U ++ R) = U.length + firstStop S R := by
  unfold firstStop
  rw [List.findIdx_append]
  have : U.findIdx (fun v => decide (v ∈ S)) = U.length :=
    List.findIdx_eq_length.mpr fun v hv => by simpa using hU v hv
  rw [this, if_neg (lt_irrefl _), Nat.add_comm]

open Classical in
/-- Positions of `M` (inside `M ++ T`) starting a window of length `2l + 1` without symbols
of `S`. -/
def goodCount (S : Finset ℂ) (l : ℕ) (M T : List ℂ) : ℕ :=
  ((Finset.range M.length).filter fun p =>
    p + 2 * l < (M ++ T).length ∧ ∀ i ≤ 2 * l, (M ++ T).getD (p + i) 0 ∉ S).card

open Classical in
/-- Positions of the block `U` starting an `S`-free window inside `U ++ R`. -/
def headGood (S : Finset ℂ) (l : ℕ) (U R : List ℂ) : ℕ :=
  ((Finset.range U.length).filter fun p =>
    p + 2 * l < (U ++ R).length ∧ ∀ i ≤ 2 * l, (U ++ R).getD (p + i) 0 ∉ S).card

theorem goodCount_append (S : Finset ℂ) (l : ℕ) (U M T : List ℂ) :
    goodCount S l (U ++ M) T = headGood S l U (M ++ T) + goodCount S l M T := by
  classical
  unfold goodCount headGood
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, List.length_append,
    Finset.sum_range_add, List.append_assoc]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  have hlen : (U ++ (M ++ T)).length = U.length + (M ++ T).length := by
    simp only [List.length_append]
  have hget : ∀ i, (U ++ (M ++ T)).getD (U.length + p + i) 0 = (M ++ T).getD (p + i) 0 := by
    intro i
    rw [List.getD_append_right _ _ _ _ (by omega)]
    congr 1
    omega
  have hiff : (U.length + p + 2 * l < (U ++ (M ++ T)).length ∧
      ∀ i ≤ 2 * l, (U ++ (M ++ T)).getD (U.length + p + i) 0 ∉ S) ↔
      (p + 2 * l < (M ++ T).length ∧ ∀ i ≤ 2 * l, (M ++ T).getD (p + i) 0 ∉ S) := by
    rw [hlen]
    simp only [hget]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  simp only [hiff]

/-- The length of the blocks without symbols of `S` is at most the number of windows without
symbols of `S`, plus `2l` per marked block (the invariant form with a continuation `T`). -/
theorem nonActive_length_le (S : Finset ℂ) (l : ℕ) {α : Type*} (act : α → Prop)
    [DecidablePred act] (g : α → List ℂ) (T : List ℂ) (mid : List α)
    (hS : ∀ c ∈ mid, ¬ act c → ∀ v ∈ g c, v ∉ S) :
    (mid.map fun c => if act c then 0 else (g c).length).sum +
        (2 * l - min (2 * l) (firstStop S (mid.flatMap g ++ T))) ≤
      goodCount S l (mid.flatMap g) T + 2 * l * mid.countP (fun c => decide (act c)) +
        (2 * l - min (2 * l) (firstStop S T)) := by
  classical
  induction mid with
  | nil => simp
  | cons c mid ih =>
    have ih' := ih fun c' hc' => hS c' (List.mem_cons_of_mem c hc')
    rw [List.flatMap_cons, List.map_cons, List.sum_cons, List.countP_cons, goodCount_append]
    by_cases hc : act c
    · simp only [hc, ite_true, decide_true]
      have : 2 * l - min (2 * l) (firstStop S (g c ++ mid.flatMap g ++ T)) ≤ 2 * l := by omega
      nlinarith
    · simp only [hc, ite_false, decide_false, Bool.false_eq_true, add_zero]
      have hgc : ∀ v ∈ g c, v ∉ S := hS c List.mem_cons_self hc
      have hfs : firstStop S (g c ++ mid.flatMap g ++ T) =
          (g c).length + firstStop S (mid.flatMap g ++ T) := by
        rw [List.append_assoc, firstStop_append_of_forall S _ _ hgc]
      have hfsR := firstStop_le S (mid.flatMap g ++ T)
      have hGlb : min (g c).length ((g c).length + firstStop S (mid.flatMap g ++ T) - 2 * l) ≤
          headGood S l (g c) (mid.flatMap g ++ T) := by
        unfold headGood
        calc min (g c).length ((g c).length + firstStop S (mid.flatMap g ++ T) - 2 * l)
            = (Finset.range (min (g c).length
                ((g c).length + firstStop S (mid.flatMap g ++ T) - 2 * l))).card :=
              (Finset.card_range _).symm
          _ ≤ _ := by
            apply Finset.card_le_card
            intro p hp
            rw [Finset.mem_range] at hp
            simp only [Finset.mem_filter, Finset.mem_range]
            refine ⟨by omega, ?_, fun i hi => ?_⟩
            · rw [List.length_append]
              omega
            · by_cases hpi : p + i < (g c).length
              · rw [List.getD_append _ _ _ _ hpi, List.getD_eq_getElem _ _ hpi]
                exact hgc _ (List.getElem_mem hpi)
              · rw [List.getD_append_right _ _ _ _ (by omega)]
                exact (getD_notMem_of_lt_firstStop S _ (by omega)).2
      rw [hfs]
      omega

theorem goodCount_nil_eq_windowCount (S : Finset ℂ) (l : ℕ) (M : List ℂ) :
    goodCount S l M [] = windowCount (2 * l + 1) (fun v => ∀ i, v i ∉ S) M := by
  classical
  unfold goodCount windowCount
  simp only [Finset.filter_congr_decidable]
  apply congrArg Finset.card
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, List.append_nil]
  unfold window
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨by omega, fun i => h2 i (by omega)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, by omega, fun i hi => h2 ⟨i, by omega⟩⟩

/-- The covering count: blocks without symbols of `S` have total length at most the number
of `S`-free windows of length `2l + 1` plus `2l` per marked block plus `2l`. -/
theorem nonActive_length_le_windowCount (S : Finset ℂ) (l : ℕ) {α : Type*} (act : α → Prop)
    [DecidablePred act] (g : α → List ℂ) (mid : List α)
    (hS : ∀ c ∈ mid, ¬ act c → ∀ v ∈ g c, v ∉ S) :
    (mid.map fun c => if act c then 0 else (g c).length).sum ≤
      windowCount (2 * l + 1) (fun v => ∀ i, v i ∉ S) (mid.flatMap g) +
        2 * l * mid.countP (fun c => decide (act c)) + 2 * l := by
  have h := nonActive_length_le S l act g [] mid hS
  rw [goodCount_nil_eq_windowCount] at h
  have : firstStop S ([] : List ℂ) = 0 := rfl
  rw [this] at h
  omega

end

end GelfondSarnak.Morphic
