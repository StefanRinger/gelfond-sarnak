import GelfondSarnak.LocalLaws.BergmanDefs

/-!
# Infrastructure for the finite certificates of Section `cllt:bgtrans`

Paper, `pisot-laws.tex`, Section `cllt:bgtrans` ("A finite calculation with two carries").
The finite calculations of the paper (reachable states, trimming, the dead set) are checked by
the kernel (`decide +kernel`, no compiled evaluation) on generated certificates. This file contains
the data structures and the soundness lemmas of the checkers:

* states are coded by natural numbers (`bgCode`, `bgDecode`; `bg_decode_code` on the box of the
  carry bounds);
* a binary search tree `BgTree` of codes with BFS depth and parent data; `BgTree.find_mem`;
* `bgRun_append`, `bgStep_boxed`;
* the checkers `bgCheckClosed`, `bgCheckParents`, and their soundness: the reachable states are
  exactly the decoded keys of the tree (`bg_reachable_iff_of_checks`).
-/

set_option autoImplicit false

namespace GelfondSarnak.LocalLaws

/-! ## Search trees of codes -/

/-- A binary search tree of codes with two data fields (BFS depth, parent data). -/
inductive BgTree where
  | leaf : BgTree
  | node : BgTree → ℕ → ℕ → ℕ → BgTree → BgTree

namespace BgTree

/-- Search for a key; returns the two data fields. -/
def find (k : ℕ) : BgTree → Option (ℕ × ℕ)
  | leaf => none
  | node l key d a r => if k < key then find k l else if key < k then find k r else some (d, a)

/-- The entries in order. -/
def toList : BgTree → List (ℕ × ℕ × ℕ)
  | leaf => []
  | node l key d a r => toList l ++ (key, d, a) :: toList r

theorem find_mem {k : ℕ} {d a : ℕ} : ∀ {t : BgTree}, t.find k = some (d, a) → (k, d, a) ∈ t.toList
  | leaf, h => by simp [find] at h
  | node l key d' a' r, h => by
    unfold find at h
    unfold toList
    split_ifs at h with h1 h2
    · exact List.mem_append_left _ (find_mem h)
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (find_mem h))
    · have hk : k = key := by omega
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      subst hk
      exact List.mem_append_right _ List.mem_cons_self

end BgTree

/-! ## Codes of states -/

/-- A Boolean as `0` or `1`. -/
def bgBN (x : Bool) : ℕ := if x then 1 else 0

/-- The code of a state with `|a| ≤ 22`, `|b| ≤ 10`, `|c| ≤ 22`, `|d| ≤ 10`. -/
def bgCode (s : BgState) : ℕ :=
  ((((((bgBN s.t * 2 + bgBN s.i0) * 2 + bgBN s.j0) * 2 + bgBN s.k0) * 45 + (s.a + 22).toNat) * 21 +
    (s.b + 10).toNat) * 45 + (s.c + 22).toNat) * 21 + (s.d + 10).toNat

/-- Decoding. -/
def bgDecode (k : ℕ) : BgState :=
  ⟨decide ((k / 7144200) % 2 = 1), decide ((k / 3572100) % 2 = 1),
    decide ((k / 1786050) % 2 = 1), decide ((k / 893025) % 2 = 1),
    ((k / 19845) % 45 : ℕ) - 22, ((k / 945) % 21 : ℕ) - 10,
    ((k / 21) % 45 : ℕ) - 22, (k % 21 : ℕ) - 10⟩

/-- The box of the carry bounds. -/
def BgBoxed (s : BgState) : Prop := |s.a| ≤ 22 ∧ |s.b| ≤ 10 ∧ |s.c| ≤ 22 ∧ |s.d| ≤ 10

theorem bg_decode_code (s : BgState) (h : BgBoxed s) : bgDecode (bgCode s) = s := by
  obtain ⟨t, i0, j0, k0, a, b, c, d⟩ := s
  obtain ⟨ha, hb, hc, hd⟩ := h
  simp only [abs_le] at ha hb hc hd
  set T := 8 * bgBN t + 4 * bgBN i0 + 2 * bgBN j0 + bgBN k0 with hTdef
  have hT : T < 16 := by simp only [hTdef, bgBN]; split_ifs <;> omega
  have hk : bgCode ⟨t, i0, j0, k0, a, b, c, d⟩ = T * 893025 + (a + 22).toNat * 19845 +
      (b + 10).toNat * 945 + (c + 22).toNat * 21 + (d + 10).toNat := by
    simp only [bgCode, hTdef]; ring
  rw [hk]
  set k := T * 893025 + (a + 22).toNat * 19845 + (b + 10).toNat * 945 + (c + 22).toNat * 21 +
    (d + 10).toNat with hkdef
  have e1 : (k / 19845) % 45 = (a + 22).toNat := by omega
  have e2 : (k / 945) % 21 = (b + 10).toNat := by omega
  have e3 : (k / 21) % 45 = (c + 22).toNat := by omega
  have e4 : k % 21 = (d + 10).toNat := by omega
  have f1 : k / 7144200 = T / 8 := by omega
  have f2 : k / 3572100 = T / 4 := by omega
  have f3 : k / 1786050 = T / 2 := by omega
  have f4 : k / 893025 = T := by omega
  unfold bgDecode
  rw [e1, e2, e3, e4, f1, f2, f3, f4]
  simp only [BgState.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, by omega, by omega, by omega, by omega⟩ <;>
    cases t <;> cases i0 <;> cases j0 <;> cases k0 <;> simp [hTdef, bgBN]

theorem bgStep_boxed {s s' : BgState} {z p r : Bool} (h : bgStep s z p r = some s') :
    BgBoxed s' := by
  unfold bgStep at h
  by_cases h1 : (s.i0 && z || s.j0 && p || s.k0 && r) = true
  · rw [if_pos h1] at h; cases h
  rw [if_neg h1] at h
  simp only [Option.ite_none_right_eq_some] at h
  obtain ⟨h2, h3⟩ := h
  simp only [Option.some.injEq] at h3
  subst h3
  simp only [bgCarryBound, Bool.and_eq_true, decide_eq_true_eq] at h2
  exact ⟨h2.1.1, h2.1.2.1, h2.2.1, h2.2.2.1⟩

theorem bgZero_boxed : BgBoxed bgZero := by
  unfold BgBoxed bgZero; norm_num

/-! ## Runs -/

theorem bgRun_append (s : BgState) (w₁ w₂ : List (Bool × Bool × Bool)) :
    bgRun s (w₁ ++ w₂) = (bgRun s w₁).bind fun s' => bgRun s' w₂ := by
  induction w₁ generalizing s with
  | nil => simp [bgRun]
  | cons x w ih =>
    obtain ⟨z, p, r⟩ := x
    simp only [List.cons_append, bgRun]
    cases bgStep s z p r with
    | none => simp
    | some s' => simp [ih]

theorem bgRun_cons (s : BgState) (z p r : Bool) (w : List (Bool × Bool × Bool)) :
    bgRun s ((z, p, r) :: w) = (bgStep s z p r).bind fun s' => bgRun s' w := rfl

theorem bgReachable_step {s s' : BgState} {z p r : Bool} (hs : BgReachable s)
    (h : bgStep s z p r = some s') : BgReachable s' := by
  obtain ⟨w, hw⟩ := hs
  refine ⟨w ++ [(z, p, r)], ?_⟩
  rw [bgRun_append, hw]
  simp [bgRun, h]

/-! ## The reachable set from a certificate tree -/

/-- The states of the tree. -/
def bgTreeStates (T : BgTree) : List BgState := T.toList.map fun x => bgDecode x.1

/-- Closure: every successor of a state of the tree is in the tree. -/
def bgCheckClosed (T : BgTree) : Bool :=
  T.toList.all fun x => bgAllTriples.all fun tr =>
    match bgStep (bgDecode x.1) tr.1 tr.2.1 tr.2.2 with
    | none => true
    | some s' => (T.find (bgCode s')).isSome

/-- The parent of a state, from the parent data `aux` (triple and previous triple). -/
def bgParent (s : BgState) (aux : ℕ) : BgState × (Bool × Bool × Bool) :=
  let z := decide ((aux / 32) % 2 = 1)
  let p := decide ((aux / 16) % 2 = 1)
  let r := decide ((aux / 8) % 2 = 1)
  let pt := !s.t
  let e : ℤ := if pt then -bgBit r else bgBit r
  let b := s.a + bgBit p + bgBit z
  let a := s.b - b - 2 * bgBit p
  let d := s.c + e + bgBit z
  let c := s.d - d - 2 * e
  (⟨pt, decide ((aux / 4) % 2 = 1), decide ((aux / 2) % 2 = 1), decide (aux % 2 = 1), a, b, c, d⟩,
    (z, p, r))

/-- Parents: depth zero is the zero state; every other entry is a step from an entry of depth
one less. -/
def bgCheckParents (T : BgTree) : Bool :=
  T.toList.all fun x =>
    if x.2.1 = 0 then decide (bgDecode x.1 = bgZero)
    else
      let pa := bgParent (bgDecode x.1) x.2.2
      decide (bgDecode (bgCode pa.1) = pa.1) &&
      (match T.find (bgCode pa.1) with
        | some (d', _) => decide (d' + 1 = x.2.1)
        | none => false) &&
      decide (bgStep pa.1 pa.2.1 pa.2.2.1 pa.2.2.2 = some (bgDecode x.1))

theorem bg_closed_sound (T : BgTree) (hT : bgCheckClosed T = true) {s s' : BgState}
    (hs : s ∈ bgTreeStates T) {z p r : Bool} (h : bgStep s z p r = some s') :
    s' ∈ bgTreeStates T := by
  unfold bgCheckClosed at hT
  unfold bgTreeStates at hs ⊢
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs
  have h1 := List.all_eq_true.1 hT x hx
  have h2 := List.all_eq_true.1 h1 (z, p, r) (by simp [bgAllTriples]; cases z <;> cases p <;>
    cases r <;> simp)
  simp only [h] at h2
  obtain ⟨⟨d, a⟩, hf⟩ := Option.isSome_iff_exists.1 h2
  have hm := BgTree.find_mem hf
  exact List.mem_map.2 ⟨_, hm, bg_decode_code s' (bgStep_boxed h)⟩

theorem bg_run_closed (T : BgTree) (hT : bgCheckClosed T = true) :
    ∀ (w : List (Bool × Bool × Bool)) (s s' : BgState), s ∈ bgTreeStates T →
      bgRun s w = some s' → s' ∈ bgTreeStates T := by
  intro w
  induction w with
  | nil => intro s s' hs h; simp only [bgRun, Option.some.injEq] at h; exact h ▸ hs
  | cons x w ih =>
    intro s s' hs h
    obtain ⟨z, p, r⟩ := x
    rw [bgRun_cons] at h
    cases hst : bgStep s z p r with
    | none => rw [hst] at h; simp at h
    | some m =>
      rw [hst] at h
      exact ih m s' (bg_closed_sound T hT hs hst) h

theorem bg_parents_sound (T : BgTree) (hT : bgCheckParents T = true) :
    ∀ n : ℕ, ∀ x ∈ T.toList, x.2.1 = n → BgReachable (bgDecode x.1) := by
  intro n
  induction n with
  | zero =>
    intro x hx hn
    have h := List.all_eq_true.1 hT x hx
    rw [if_pos hn] at h
    rw [of_decide_eq_true h]
    exact ⟨[], rfl⟩
  | succ n ih =>
    intro x hx hn
    have h := List.all_eq_true.1 hT x hx
    rw [if_neg (by omega)] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hdc, hfind⟩, hstep⟩ := h
    set pa := bgParent (bgDecode x.1) x.2.2
    cases hf : T.find (bgCode pa.1) with
    | none => rw [hf] at hfind; simp at hfind
    | some y =>
      obtain ⟨d', a'⟩ := y
      rw [hf] at hfind
      simp only [decide_eq_true_eq] at hfind
      have hm := BgTree.find_mem hf
      have hr := ih (bgCode pa.1, d', a') hm (by simp only; omega)
      simp only at hr
      rw [hdc] at hr
      exact bgReachable_step hr hstep

/-- The reachable states are exactly the states of a certificate tree. -/
theorem bg_reachable_iff_of_checks (T : BgTree) (hC : bgCheckClosed T = true)
    (hP : bgCheckParents T = true) (h0 : (T.find (bgCode bgZero)).isSome = true) (s : BgState) :
    BgReachable s ↔ s ∈ bgTreeStates T := by
  constructor
  · rintro ⟨w, hw⟩
    refine bg_run_closed T hC w bgZero s ?_ hw
    obtain ⟨⟨d, a⟩, hf⟩ := Option.isSome_iff_exists.1 h0
    exact List.mem_map.2 ⟨_, BgTree.find_mem hf, bg_decode_code _ bgZero_boxed⟩
  · intro hs
    unfold bgTreeStates at hs
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs
    exact bg_parents_sound T hP x.2.1 x hx rfl

/-- The codes of the tree are strictly increasing and decode back. -/
def bgCheckCodes (T : BgTree) : Bool :=
  decide ((T.toList.map fun x => x.1).IsChain (· < ·)) &&
    T.toList.all fun x => decide (bgCode (bgDecode x.1) = x.1)

theorem bg_treeStates_nodup (T : BgTree) (h : bgCheckCodes T = true) :
    (bgTreeStates T).Nodup := by
  unfold bgCheckCodes at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hc, hd⟩ := h
  have hkeys : (T.toList.map fun x => x.1).Nodup := by
    have hp := (List.isChain_iff_pairwise.1 hc)
    exact hp.imp (fun h => ne_of_lt h)
  have hmap : (bgTreeStates T).map bgCode = T.toList.map fun x => x.1 := by
    unfold bgTreeStates
    rw [List.map_map]
    refine List.map_congr_left fun x hx => ?_
    exact hd x hx
  rw [← hmap] at hkeys
  exact List.Nodup.of_map _ hkeys

end GelfondSarnak.LocalLaws
