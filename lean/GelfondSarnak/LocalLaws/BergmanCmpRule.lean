import GelfondSarnak.LocalLaws.BergmanSheetLift
import GelfondSarnak.LocalLaws.BergmanPairGraph

/-!
# The local cost rule of Lemma `cllt:bgcompare`

Paper, `pisot-laws.tex`, proof of Lemma `cllt:bgcompare`: "For a pair with first index `i` use
the word `[i−R, i+R)` at height `h = i+R` and the sheet at the top of this word. When complete
aligned marks occur strictly above and below the pair, the sheet at the upper cut is obtained
by recurrence and the whole intervening path by Lemma `cllt:bgsync`. Thus the cost is a
function of this lifted cell. Set this cost to zero in case of failure. [...] The same rule
recovers the cost on every successful stationary path."

We use the window of the `2R` indices `i + R, …, i − R + 1` (`R` even), so that both ends of the
window are pair boundaries (cuts before even indices). The window word is read high to low as a
list `ws`, the offset `u` of a letter is its position in `ws`.

* `bgcRule R ws σ`: the cost read off the unique path between the marked states at an upper
  and a lower mark (`BgcSucc`), given the sheet `σ` at the top of the window; zero on failure.
* `bgc_rule_run`: on every run inside `D` from an even state through the window, on success,
  the rule returns the cost of the run at the pair (offsets `R`, `R + 1`).
* `bgc_rule_sample`: the instance for the padded accepting path of an integer `v`, with the
  sheet `−(V + 3U) mod 5` of (cllt:bgsheet).
* `bgc_rule_chain`: the instance for the pair chain (paths of pair edges).

Only the end theorems `bergmanSync_holds`, `bgTransAccept_holds`, `bgTransTrim_holds`,
`bgTransUnique_holds`, `bgSheetRec_holds`, `bgSheetLift_holds`, `bgPairGraph_holds`,
`bergmanExpansion_holds` are used. Small run lemmas are copied from
`BergmanSync.lean` under new names (origin noted at each).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration

/-! ## Runs (copied from `BergmanSync.lean`/`BergmanUnique.lean`) -/

theorem bgc_run_cons (s : BgState) (z p r : Bool) (w : List (Bool × Bool × Bool)) :
    bgRun s ((z, p, r) :: w) = (bgStep s z p r).bind fun s' => bgRun s' w := rfl

theorem bgc_dRun_cons (s : BgState) (z p r : Bool) (w : List (Bool × Bool × Bool)) :
    bgDRun s ((z, p, r) :: w) = (bgDStep s z p r).bind fun s' => bgDRun s' w := rfl

/-- Copy of `bgDStep_spec` (`BergmanUnique.lean`). -/
theorem bgc_dStep_spec {s m : BgState} {z p r : Bool} (h : bgDStep s z p r = some m) :
    bgStep s z p r = some m ∧ m ∈ bgDList := by
  unfold bgDStep at h
  cases hst : bgStep s z p r with
  | none => rw [hst] at h; simp at h
  | some m' =>
    rw [hst] at h
    simp only at h
    by_cases hm : m' ∈ bgDList
    · rw [if_pos hm] at h; simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, hm⟩
    · rw [if_neg hm] at h; simp at h

theorem bgc_dStep_of_step {a a₁ : BgState} {z p r : Bool} (h : bgStep a z p r = some a₁)
    (h₁ : a₁ ∈ bgDList) : bgDStep a z p r = some a₁ := by
  unfold bgDStep
  rw [h]
  simp [h₁]

/-- Copy of `bgStep_t` (`BergmanSync.lean`). -/
theorem bgc_step_t {s s' : BgState} {z p r : Bool} (h : bgStep s z p r = some s') :
    s'.t = !s.t := by
  unfold bgStep at h
  by_cases h1 : (s.i0 && z || s.j0 && p || s.k0 && r) = true
  · rw [if_pos h1] at h; cases h
  rw [if_neg h1] at h
  simp only [Option.ite_none_right_eq_some] at h
  obtain ⟨-, h3⟩ := h
  simp only [Option.some.injEq] at h3
  subst h3
  rfl

/-- Copy of `bg_dRun_run` (`BergmanSync.lean`). -/
theorem bgc_dRun_run : ∀ (w : List (Bool × Bool × Bool)) (s s' : BgState),
    bgDRun s w = some s' → bgRun s w = some s' := by
  intro w
  induction w with
  | nil => intro s s' h; exact h
  | cons x w ih =>
    intro s s' h
    obtain ⟨z, p, r⟩ := x
    rw [bgc_dRun_cons] at h
    cases hd : bgDStep s z p r with
    | none => rw [hd] at h; simp at h
    | some m =>
      rw [hd, Option.bind_some] at h
      rw [bgc_run_cons, (bgc_dStep_spec hd).1, Option.bind_some]
      exact ih m s' h

theorem bgc_dRun_mem : ∀ (w : List (Bool × Bool × Bool)) (s s' : BgState), s ∈ bgDList →
    bgDRun s w = some s' → s' ∈ bgDList := by
  intro w
  induction w with
  | nil => intro s s' hs h; simp only [bgDRun, Option.some.injEq] at h; subst h; exact hs
  | cons x w ih =>
    intro s s' _ h
    obtain ⟨z, p, r⟩ := x
    rw [bgc_dRun_cons] at h
    cases hd : bgDStep s z p r with
    | none => rw [hd] at h; simp at h
    | some m =>
      rw [hd, Option.bind_some] at h
      exact ih m s' (bgc_dStep_spec hd).2 h

/-- Copy of `bgDRun_append` (`BergmanSync.lean`). -/
theorem bgc_dRun_append (s : BgState) (w₁ w₂ : List (Bool × Bool × Bool)) :
    bgDRun s (w₁ ++ w₂) = (bgDRun s w₁).bind fun s' => bgDRun s' w₂ := by
  induction w₁ generalizing s with
  | nil => simp [bgDRun]
  | cons x w ih =>
    obtain ⟨z, p, r⟩ := x
    simp only [List.cons_append, bgDRun]
    cases bgDStep s z p r with
    | none => simp
    | some s' => simp [ih]

theorem bgc_dRun_split {s s'' : BgState} {w₁ w₂ : List (Bool × Bool × Bool)}
    (h : bgDRun s (w₁ ++ w₂) = some s'') : ∃ s', bgDRun s w₁ = some s' ∧ bgDRun s' w₂ = some s'' := by
  rw [bgc_dRun_append] at h
  cases h1 : bgDRun s w₁ with
  | none => rw [h1] at h; simp at h
  | some s' => rw [h1, Option.bind_some] at h; exact ⟨s', rfl, h⟩

/-- The sheet along a run in `D` (after `bg_sheet_run`, `BergmanSync.lean`). -/
theorem bgc_sheet_dRun : ∀ (w : List (Bool × Bool × Bool)) (s s' : BgState), bgDRun s w = some s' →
    bgSheet s' = bgSheetRec (bgSheet s) (w.map Prod.fst) := by
  intro w
  induction w with
  | nil => intro s s' h; simp only [bgDRun, Option.some.injEq] at h; subst h; rfl
  | cons x w ih =>
    intro s s' h
    obtain ⟨z, p, r⟩ := x
    rw [bgc_dRun_cons] at h
    cases hst : bgDStep s z p r with
    | none => rw [hst] at h; simp at h
    | some m =>
      rw [hst, Option.bind_some] at h
      rw [ih m s' h, bgSheetRec_holds s z p r m (bgc_dStep_spec hst).1]
      rfl

/-- The parity bit along a run in `D` (after `bg_t_run`, `BergmanSync.lean`). -/
theorem bgc_t_dRun : ∀ (w : List (Bool × Bool × Bool)) (s s' : BgState), bgDRun s w = some s' →
    (s'.t = s.t ↔ Even w.length) := by
  intro w
  induction w with
  | nil => intro s s' h; simp only [bgDRun, Option.some.injEq] at h; subst h; simp
  | cons x w ih =>
    intro s s' h
    obtain ⟨z, p, r⟩ := x
    rw [bgc_dRun_cons] at h
    cases hst : bgDStep s z p r with
    | none => rw [hst] at h; simp at h
    | some m =>
      rw [hst, Option.bind_some] at h
      have h1 := ih m s' h
      have h2 := bgc_step_t (bgc_dStep_spec hst).1
      rw [List.length_cons, Nat.even_add_one, ← h1, h2]
      cases s'.t <;> cases s.t <;> simp

/-- A run all of whose prefix states lie in `D` is a run in `D`. -/
theorem bgc_dRun_of_prefix : ∀ (w : List (Bool × Bool × Bool)) (s s' : BgState),
    (∀ k ≤ w.length, ∃ m ∈ bgDList, bgRun s (w.take k) = some m) →
    bgRun s w = some s' → bgDRun s w = some s' := by
  intro w
  induction w with
  | nil => intro s s' _ h; exact h
  | cons x w ih =>
    intro s s' hpre h
    obtain ⟨z, p, r⟩ := x
    rw [bgc_run_cons] at h
    cases hst : bgStep s z p r with
    | none => rw [hst] at h; simp at h
    | some m =>
      rw [hst, Option.bind_some] at h
      obtain ⟨m', hm'D, hm'⟩ := hpre 1 (by simp)
      simp only [List.take_succ_cons, List.take_zero, bgc_run_cons, hst, Option.bind_some,
        bgRun] at hm'
      simp only [Option.some.injEq] at hm'
      subst hm'
      rw [bgc_dRun_cons, bgc_dStep_of_step hst hm'D, Option.bind_some]
      refine ih m s' (fun k hk => ?_) h
      obtain ⟨m'', hm''D, hm''⟩ := hpre (k + 1) (by simp; omega)
      refine ⟨m'', hm''D, ?_⟩
      simpa [List.take_succ_cons, bgc_run_cons, hst] using hm''

/-! ## List lemmas -/

theorem bgc_take_zip {α β : Type} (l : List α) (l' : List β) (i : ℕ) :
    (List.zip l l').take i = List.zip (l.take i) (l'.take i) := by
  simp only [List.zip_eq_zipWith, List.take_zipWith]

theorem bgc_drop_zip {α β : Type} (l : List α) (l' : List β) (i : ℕ) :
    (List.zip l l').drop i = List.zip (l.drop i) (l'.drop i) := by
  simp only [List.zip_eq_zipWith, List.drop_zipWith]

theorem bgc_map_fst_zip {α β : Type} (l : List α) (l' : List β) (h : l.length ≤ l'.length) :
    (List.zip l l').map Prod.fst = l := List.map_fst_zip h

/-! ## The rule -/

/-- The mark `01000` (a marked cut before an even index `k`: `z_{k+4} ⋯ z_k`, high to low). -/
def bgcMark : List Bool := [false, true, false, false, false]

/-- A mark at offset `u` of the window word: the five letters at offsets `u − 4, …, u` read
`01000`, i.e. a marked cut before the letter at offset `u`. -/
def BgcMarkAt (ws : List Bool) (u : ℕ) : Prop := 4 ≤ u ∧ (ws.drop (u - 4)).take 5 = bgcMark

/-- Paper: `cllt:bgcompare`, proof: "complete aligned marks occur strictly above and below the
pair". In the window of half-width `R` the pair sits at the offsets `R`, `R + 1`; an upper mark
is a mark at an even offset `u ≤ R` (cut before the index `≥ i`), a lower one at an even offset
`u' ≥ R + 2` (cut before an index `≤ i − 2`). -/
def BgcSucc (R : ℕ) (ws : List Bool) : Prop :=
  (∃ u, Even u ∧ u ≤ R ∧ BgcMarkAt ws u) ∧ ∃ u', Even u' ∧ R + 2 ≤ u' ∧ BgcMarkAt ws u'

/-- A Boolean as a natural number. -/
def bgcBit (b : Bool) : ℕ := if b then 1 else 0

/-- The cost `p + r + p' + r'` of the output pairs at offsets `q`, `q + 1`. -/
def bgcPairCost (pr : List (Bool × Bool)) (q : ℕ) : ℕ :=
  bgcBit (pr.getD q (false, false)).1 + bgcBit (pr.getD q (false, false)).2 +
    bgcBit (pr.getD (q + 1) (false, false)).1 + bgcBit (pr.getD (q + 1) (false, false)).2

/-- A witness of the rule: an upper mark at offset `x.1`, a lower mark at offset `x.2.1`, and
an output word `x.2.2` leading in `D` from the marked state of the recurrence sheet at the upper
cut to some marked state. -/
def BgcSpec (R : ℕ) (ws : List Bool) (σ : ZMod 5) (x : ℕ × ℕ × List (Bool × Bool)) : Prop :=
  Even x.1 ∧ x.1 ≤ R ∧ BgcMarkAt ws x.1 ∧ Even x.2.1 ∧ R + 2 ≤ x.2.1 ∧ BgcMarkAt ws x.2.1 ∧
    x.2.2.length = x.2.1 - x.1 ∧
    ∃ σ' : ZMod 5, bgDRun (bgMarked (bgSheetRec σ (ws.take x.1)))
      (List.zip ((ws.drop x.1).take (x.2.1 - x.1)) x.2.2) = some (bgMarked σ')

open Classical in
/-- Paper: `cllt:bgcompare`, proof. The cost of the pair at offsets `R`, `R + 1` of the window
word `ws`, given the sheet `σ` at the top of the window, read on the path between the marked
states at an upper and a lower mark (Lemma `cllt:bgsync`); zero in case of failure. -/
def bgcRule (R : ℕ) (ws : List Bool) (σ : ZMod 5) : ℕ :=
  if h : ∃ x, BgcSpec R ws σ x then
    bgcPairCost (Classical.choose h).2.2 (R - (Classical.choose h).1)
  else 0

/-! ## Correctness on runs in `D` -/

theorem bgc_marked_spec (σ : ZMod 5) : bgMarked σ ∈ bgDList ∧ bgSheet (bgMarked σ) = σ :=
  ⟨(bergmanSync_holds.1 σ).1, (bergmanSync_holds.1 σ).2.1⟩

theorem bgc_mark_length {ws : List Bool} {u : ℕ} (h : BgcMarkAt ws u) : u + 1 ≤ ws.length := by
  have h2 := congrArg List.length h.2
  simp only [List.length_take, List.length_drop, bgcMark, List.length_cons,
    List.length_nil] at h2
  omega

theorem bgc_mark_get {ws : List Bool} {u : ℕ} (h : BgcMarkAt ws u) :
    (ws.drop (u - 4)).take 4 = [false, true, false, false] ∧ ws.drop u ≠ [] ∧
      ws.getD u true = false := by
  obtain ⟨hu, h⟩ := h
  have hlen := bgc_mark_length ⟨hu, h⟩
  refine ⟨?_, ?_, ?_⟩
  · have : (ws.drop (u - 4)).take 4 = ((ws.drop (u - 4)).take 5).take 4 := by
      rw [List.take_take]; simp
    rw [this, h]; rfl
  · intro h'
    have := congrArg List.length h'
    simp at this; omega
  · have h3 : ws.getD u true = ((ws.drop (u - 4)).take 5).getD 4 true := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take,
        List.getElem?_drop]
      simp only [show (4 : ℕ) < 5 from by norm_num, ite_true]
      congr 2; omega
    rw [h3, h]; rfl

/-- At a mark, the state of a run in `D` from an even state is the marked state of the
recurrence sheet. -/
theorem bgc_state_at_mark {ws : List Bool} {prs : List (Bool × Bool)} {s s' : BgState}
    (hs : s ∈ bgDList) (ht : s.t = false) (hlen : prs.length = ws.length)
    (hrun : bgDRun s (List.zip ws prs) = some s') {u : ℕ} (heven : Even u)
    (hmark : BgcMarkAt ws u) :
    bgDRun s (List.zip (ws.take u) (prs.take u)) =
      some (bgMarked (bgSheetRec (bgSheet s) (ws.take u))) := by
  obtain ⟨hm4, -, hget⟩ := bgc_mark_get hmark
  have hu4 := hmark.1
  have hulen := bgc_mark_length hmark
  set Z := List.zip ws prs with hZ
  have hZlen : Z.length = ws.length := by simp [hZ, hlen]
  have htk : Z.take u = Z.take (u - 4) ++ (Z.drop (u - 4)).take 4 := by
    rw [← List.take_add]; congr 1; omega
  have hsplit : Z = Z.take u ++ Z.drop u := (List.take_append_drop u Z).symm
  have hZu : List.zip (ws.take u) (prs.take u) = Z.take u := by rw [hZ, bgc_take_zip]
  rw [hsplit, htk, List.append_assoc] at hrun
  obtain ⟨s₀, h₀, hrest⟩ := bgc_dRun_split hrun
  obtain ⟨s₁, h₁, hrest'⟩ := bgc_dRun_split hrest
  have hs₀ : s₀ ∈ bgDList := bgc_dRun_mem _ _ _ hs h₀
  have hs₀t : s₀.t = false := by
    have := (bgc_t_dRun _ _ _ h₀).2 (by
      rw [List.length_take, hZlen, min_eq_left (by omega)]
      exact (Nat.even_sub (by omega)).2 (by simp [heven, show Even 4 from by decide]))
    rw [this, ht]
  -- the next letter is a zero, read inside `D`
  have hnext : ∃ p r m, bgDStep s₁ false p r = some m := by
    have hlt : u < Z.length := by omega
    rw [List.drop_eq_getElem_cons hlt] at hrest'
    have hZu' : Z[u] = (ws[u]'(by omega), prs[u]'(by omega)) := by
      simp [hZ, List.getElem_zip]
    have hw : ws[u]'(by omega) = false := by
      rw [List.getD_eq_getElem _ _ (by omega)] at hget; exact hget
    rw [hZu', hw] at hrest'
    rw [bgc_dRun_cons] at hrest'
    cases hd : bgDStep s₁ false (prs[u]'(by omega)).1 (prs[u]'(by omega)).2 with
    | none => rw [hd] at hrest'; simp at hrest'
    | some m => exact ⟨_, _, m, hd⟩
  have h4 : (Z.drop (u - 4)).take 4 =
      List.zip [false, true, false, false] ((prs.drop (u - 4)).take 4) := by
    rw [hZ, bgc_drop_zip, bgc_take_zip, hm4]
  have hmk : s₁ = bgMarked (bgSheet s₁) :=
    bergmanSync_holds.2.1 s₀ hs₀ hs₀t ((prs.drop (u - 4)).take 4) s₁ (by
      simp only [List.length_take, List.length_drop, hlen]; omega) (by rw [← h4]; exact h₁) hnext
  have h01 : bgDRun s (Z.take u) = some s₁ := by
    rw [htk, bgc_dRun_append, h₀, Option.bind_some, h₁]
  have hsh : bgSheet s₁ = bgSheetRec (bgSheet s) (ws.take u) := by
    rw [bgc_sheet_dRun _ _ _ h01, ← hZu, bgc_map_fst_zip _ _ (by simp [hlen])]
  rw [hZu, h01, ← hsh, ← hmk]

theorem bgc_sheetRec_append (σ : ZMod 5) (a b : List Bool) :
    bgSheetRec σ (a ++ b) = bgSheetRec (bgSheetRec σ a) b := by
  induction a generalizing σ with
  | nil => rfl
  | cons z a ih => exact ih _

/-- The segment between two cuts as part of a run. -/
theorem bgc_segment_run {ws : List Bool} {prs : List (Bool × Bool)} {s s' : BgState}
    (hs : s ∈ bgDList) (ht : s.t = false) (hlen : prs.length = ws.length)
    (hrun : bgDRun s (List.zip ws prs) = some s') {u u' : ℕ} (hu : Even u) (hu' : Even u')
    (huu' : u ≤ u') (hm : BgcMarkAt ws u) (hm' : BgcMarkAt ws u') :
    bgDRun (bgMarked (bgSheetRec (bgSheet s) (ws.take u)))
        (List.zip ((ws.drop u).take (u' - u)) ((prs.drop u).take (u' - u))) =
      some (bgMarked (bgSheetRec (bgSheet s) (ws.take u'))) := by
  have h1 := bgc_state_at_mark hs ht hlen hrun hu hm
  have h2 := bgc_state_at_mark hs ht hlen hrun hu' hm'
  have hsplit : List.zip (ws.take u') (prs.take u') = List.zip (ws.take u) (prs.take u) ++
      List.zip ((ws.drop u).take (u' - u)) ((prs.drop u).take (u' - u)) := by
    rw [← bgc_take_zip, ← bgc_take_zip, ← bgc_take_zip, ← bgc_drop_zip, ← List.take_add]
    congr 1; omega
  rw [hsplit, bgc_dRun_append, h1, Option.bind_some] at h2
  exact h2

theorem bgc_getD_drop_take {α : Type} (l : List α) (u n q : ℕ) (d : α) (hq : q < n) :
    ((l.drop u).take n).getD q d = l.getD (u + q) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take,
    if_pos hq, List.getElem?_drop]

/-- Paper: `cllt:bgcompare`, proof: "the whole intervening path [is given] by Lemma
`cllt:bgsync`. Thus the cost is a function of this lifted cell." On every run inside `D` from
an even state through the window, on success, the rule applied with the sheet of the initial
state returns the cost of the run at the pair. -/
theorem bgc_rule_run {R : ℕ} {ws : List Bool} {prs : List (Bool × Bool)} {s s' : BgState}
    (hs : s ∈ bgDList) (ht : s.t = false) (hlen : prs.length = ws.length)
    (hrun : bgDRun s (List.zip ws prs) = some s') (hsucc : BgcSucc R ws) :
    bgcRule R ws (bgSheet s) = bgcPairCost prs R := by
  obtain ⟨⟨u, hu, huR, hmu⟩, ⟨u', hu', hu'R, hmu'⟩⟩ := hsucc
  have hex : ∃ x, BgcSpec R ws (bgSheet s) x :=
    ⟨(u, u', (prs.drop u).take (u' - u)), hu, huR, hmu, hu', hu'R, hmu', by
      have := bgc_mark_length hmu'
      show List.length (List.take (u' - u) (List.drop u prs)) = u' - u
      simp only [List.length_take, List.length_drop, hlen]; omega,
      _, bgc_segment_run (u := u) (u' := u') hs ht hlen hrun hu hu' (by omega) hmu hmu'⟩
  unfold bgcRule
  rw [dif_pos hex]
  obtain ⟨hx1, hx1R, hmx1, hx2, hx2R, hmx2, hxlen, σ', hxrun⟩ := Classical.choose_spec hex
  set x := Classical.choose hex
  -- the witness is the actual output word on the segment
  have hact := bgc_segment_run hs ht hlen hrun hx1 hx2 (by omega) hmx1 hmx2
  have hsheet : σ' = bgSheetRec (bgSheet s) (ws.take x.2.1) := by
    have e1 := bgc_sheet_dRun _ _ _ hxrun
    rw [(bgc_marked_spec σ').2, (bgc_marked_spec _).2] at e1
    rw [e1, bgc_map_fst_zip _ _ (by
      have := bgc_mark_length hmx2
      simp only [List.length_take, List.length_drop, hxlen]; omega)]
    have : ws.take x.2.1 = ws.take x.1 ++ (ws.drop x.1).take (x.2.1 - x.1) := by
      rw [← List.take_add]; congr 1; omega
    rw [this, bgc_sheetRec_append]
  rw [hsheet] at hxrun
  have hD1 := (bgc_marked_spec (bgSheetRec (bgSheet s) (ws.take x.1))).1
  have hD2 := (bgc_marked_spec (bgSheetRec (bgSheet s) (ws.take x.2.1))).1
  have hlen2 : x.2.1 + 1 ≤ ws.length := bgc_mark_length hmx2
  have huniq := bgTransUnique_holds _ hD1 _ hD2 ((ws.drop x.1).take (x.2.1 - x.1)) x.2.2
    ((prs.drop x.1).take (x.2.1 - x.1)) (by
      rw [hxlen]; simp only [List.length_take, List.length_drop]; omega) (by
      simp only [List.length_take, List.length_drop, hlen])
    (bgc_dRun_run _ _ _ hxrun) (bgc_dRun_run _ _ _ hact)
  rw [huniq]
  unfold bgcPairCost
  rw [bgc_getD_drop_take _ _ _ _ _ (by omega), bgc_getD_drop_take _ _ _ _ _ (by omega)]
  rw [show x.1 + (R - x.1) = R from by omega, show x.1 + (R - x.1 + 1) = R + 1 from by omega]

/-! ## The sample instance -/

/-- The window word `z_t, z_{t−1}, …, z_{t−2R+1}` of the Zeckendorf digits of `v`, high to low
(the window of the pair with first index `t − R`). -/
def bgcZWin (v t R : ℕ) : List Bool := (List.range (2 * R)).map fun p => bgZeck v (t - p)

/-- Paper: (cllt:bgsheet). The sheet `−(V + 3U) mod 5` before reading the index `h − 1`, for
the high lattice vector `(U, V)` of `v` at `h`. -/
def bgcSheetAt (v h : ℕ) : ZMod 5 :=
  -(((bgHighLattice v h).2 + 3 * (bgHighLattice v h).1 : ℤ) : ZMod 5)

theorem bgc_bit_decide {d : ℕ} (hd : d ≤ 1) : bgcBit (decide (d = 1)) = d := by
  interval_cases d <;> rfl

theorem bgc_zeck_high (v j : ℕ) (hj : v + 6 ≤ j) : bgZeck v j = false := by
  unfold bgZeck
  by_contra hcon
  simp only [decide_eq_false_iff_not, not_not] at hcon
  have h1 : Nat.fib j ≤ v := by
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := Nat.fib) hcon)
    rwa [Nat.sum_zeckendorf_fib] at this
  have h2 : j ≤ Nat.fib j := Nat.le_fib_self (by omega)
  omega

theorem bgc_map_range_drop_take {α : Type} (f : ℕ → α) (H a n : ℕ) (h : a + n ≤ H) :
    (((List.range H).map f).drop a).take n = (List.range n).map fun p => f (a + p) := by
  apply List.ext_getElem
  · simp; omega
  · intro k h1 h2
    simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]

theorem bgc_bgZero_mem : bgZero ∈ bgDList := by decide

/-- Paper: `cllt:bgcompare`, proof: "Each actual cost is read on the padded accepting path for
the sample." On success, the rule applied to the window of `v` at the pair with first index
`i` and to the sheet (cllt:bgsheet) at the top of the window returns the actual pair cost
`p_i + r_i + p_{i−1} + r_{i−1}` of `v`. -/
theorem bgc_rule_sample {v i R : ℕ} (hi : Even i) (hR : Even R) (hRi : R ≤ i) (hi1 : 1 ≤ i)
    (hsucc : BgcSucc R (bgcZWin v (i + R) R)) :
    bgcRule R (bgcZWin v (i + R) R) (bgcSheetAt v (i + R + 1)) = bgPairCostAt v i := by
  set t := i + R with ht
  set H := 2 * (t + v + 8) with hH
  have hHe : Even H := ⟨t + v + 8, by omega⟩
  have hhigh : ∀ j : ℕ, H < j + 6 → bgZeck v j = false := fun j hj => bgc_zeck_high v j (by omega)
  obtain ⟨_, hacc, -, -⟩ := bgTransAccept_holds v H hHe hhigh
  set zs := bgZeckWord v H
  set ps := bgPWord v H
  set rs := bgRWord v H
  have hzs : zs.length = H := by simp [zs, bgZeckWord]
  have hps : ps.length = H := by simp [ps, bgPWord]
  have hrs : rs.length = H := by simp [rs, bgRWord]
  set prs := List.zip ps rs
  have hprs : prs.length = H := by simp [prs, hps, hrs]
  have hpre := bgTransTrim_holds.2.2.2.2.2 zs ps rs _ hacc
  obtain ⟨-, -, s₁, hrun, -⟩ := hacc
  have hdrun : bgDRun bgZero (List.zip zs prs) = some s₁ :=
    bgc_dRun_of_prefix _ _ _ (fun k hk => by
      obtain ⟨m, hm, hm'⟩ := hpre k (by simpa [bgTriples, hzs, hprs] using hk)
      exact ⟨m, hm, hm'⟩) hrun
  -- split at the window top
  rw [← List.take_append_drop (H - t) (List.zip zs prs)] at hdrun
  obtain ⟨sT, hT, hrest⟩ := bgc_dRun_split hdrun
  rw [bgc_drop_zip, ← List.take_append_drop (2 * R) (List.zip (zs.drop (H - t)) (prs.drop (H - t))),
    bgc_take_zip] at hrest
  obtain ⟨sW, hW, -⟩ := bgc_dRun_split hrest
  have hsT : sT ∈ bgDList := bgc_dRun_mem _ _ _ bgc_bgZero_mem hT
  have hsTt : sT.t = false := by
    have := (bgc_t_dRun _ _ _ hT).2 (by
      simp only [List.length_take, List.length_zip, hzs, hprs, min_self]
      rw [min_eq_left (by omega)]
      exact (Nat.even_sub (by omega)).2 (by simp [hHe, ht, hi, hR, Nat.even_add]))
    rw [this]; rfl
  have hws : (zs.drop (H - t)).take (2 * R) = bgcZWin v t R := by
    simp only [zs, bgZeckWord, bgcZWin]
    rw [bgc_map_range_drop_take _ H _ _ (by omega)]
    refine List.map_congr_left fun p hp => ?_
    rw [List.mem_range] at hp
    congr 1; omega
  have hlenW : ((prs.drop (H - t)).take (2 * R)).length = ((zs.drop (H - t)).take (2 * R)).length := by
    simp [hzs, hprs]
  rw [hws] at hW hlenW
  have hrule := bgc_rule_run hsT hsTt hlenW hW hsucc
  -- the sheet at the top
  have hsheet : bgSheet sT = bgcSheetAt v (t + 1) := by
    rw [bgc_sheet_dRun _ _ _ hT, bgc_take_zip, bgc_map_fst_zip _ _ (by simp [hzs, hprs])]
    have hL := bgSheetLift_holds v (t + 1) (by omega)
    dsimp only at hL
    have := hL.2.2.2.2 H (by omega) (fun j hj => hhigh j (by omega))
    rw [show H + 1 - (t + 1) = H - t from by omega] at this
    have h0 : bgSheet bgZero = 0 := by decide
    rw [h0]
    exact this
  rw [hsheet] at hrule
  rw [hrule]
  -- the pair cost
  have hdig : ∀ z : ℤ, bgDigit v z ≤ 1 := (bergmanExpansion_holds v).1.1
  have hR3 : R + 3 ≤ 2 * R := by
    obtain ⟨-, u', -, hu', hm⟩ := hsucc
    have := bgc_mark_length hm
    simp only [bgcZWin, List.length_map, List.length_range] at this; omega
  unfold bgcPairCost
  rw [bgc_getD_drop_take _ _ _ _ _ (show R < 2 * R by omega),
    bgc_getD_drop_take _ _ _ _ _ (show R + 1 < 2 * R by omega)]
  have hget : ∀ q, q < H → prs.getD q (false, false) =
      (decide (bgDigit v ((H - q : ℕ) : ℤ) = 1), decide (bgDigit v (-((H - q : ℕ) : ℤ)) = 1)) := by
    intro q hq
    rw [List.getD_eq_getElem _ _ (by omega)]
    simp [prs, ps, rs, bgPWord, bgRWord, List.getElem_zip]
  rw [hget (H - t + R) (by omega), hget (H - t + (R + 1)) (by omega)]
  simp only
  rw [bgc_bit_decide (hdig _), bgc_bit_decide (hdig _), bgc_bit_decide (hdig _),
    bgc_bit_decide (hdig _)]
  unfold bgPairCostAt
  have e1 : ((H - (H - t + R) : ℕ) : ℤ) = (i : ℤ) := by omega
  have e2 : ((H - (H - t + (R + 1)) : ℕ) : ℤ) = (i : ℤ) - 1 := by omega
  rw [e1, e2]

/-! ## The chain instance -/

/-- A consecutive path of pair edges from the vertex `u`. -/
def BgcConsec : Fin 19 → List BgPairEdge → Prop
  | _, [] => True
  | u, e :: l => e ∈ bgPairEdges ∧ e.u = u ∧ BgcConsec e.v l

/-- The end vertex of a path of pair edges. -/
def bgcEndV : Fin 19 → List BgPairEdge → Fin 19
  | u, [] => u
  | _, e :: l => bgcEndV e.v l

/-- The input digits of a path of pair edges, high to low. -/
def bgcEdgeZ (l : List BgPairEdge) : List Bool := l.flatMap fun e => [e.z₁, e.z₂]

/-- The output pairs `(p, r)` of a path of pair edges. -/
def bgcEdgePR (l : List BgPairEdge) : List (Bool × Bool) :=
  l.flatMap fun e => [(e.p₁, e.r₁), (e.p₂, e.r₂)]

/-- A default pair edge. -/
def bgcDefEdge : BgPairEdge := ⟨0, 0, false, false, false, false, false, false⟩

theorem bgcEdgeZ_length (l : List BgPairEdge) : (bgcEdgeZ l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons e l ih => simp only [bgcEdgeZ, List.flatMap_cons, List.length_append] at ih ⊢; simp [ih]; ring

theorem bgcEdgePR_length (l : List BgPairEdge) : (bgcEdgePR l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [bgcEdgePR, List.flatMap_cons, List.length_append] at ih ⊢; simp [ih]; ring

/-- The run of a consecutive path of pair edges in `D`. -/
theorem bgc_consec_run : ∀ (l : List BgPairEdge) (u : Fin 19), BgcConsec u l →
    bgDRun (bgPairState u) (List.zip (bgcEdgeZ l) (bgcEdgePR l)) =
      some (bgPairState (bgcEndV u l)) := by
  intro l
  induction l with
  | nil => intro u _; rfl
  | cons e l ih =>
    intro u hl
    obtain ⟨he, heu, hl'⟩ := hl
    obtain ⟨m, hm, h1, h2⟩ := bgPairGraph_holds.2.2.2.1 e he
    have hv := (bgPairGraph_holds.1 e.v).1
    subst heu
    simp only [bgcEdgeZ, bgcEdgePR, List.flatMap_cons, List.cons_append, List.nil_append,
      List.zip_cons_cons]
    rw [bgc_dRun_cons, bgc_dStep_of_step h1 hm, Option.bind_some, bgc_dRun_cons,
      bgc_dStep_of_step h2 hv, Option.bind_some]
    exact ih e.v hl'

theorem bgc_edgePR_get (l : List BgPairEdge) (k : ℕ) (hk : k < l.length) :
    (bgcEdgePR l).getD (2 * k) (false, false) = ((l.getD k bgcDefEdge).p₁, (l.getD k bgcDefEdge).r₁) ∧
    (bgcEdgePR l).getD (2 * k + 1) (false, false) =
      ((l.getD k bgcDefEdge).p₂, (l.getD k bgcDefEdge).r₂) := by
  induction l generalizing k with
  | nil => simp at hk
  | cons e l ih =>
    cases k with
    | zero => simp [bgcEdgePR]
    | succ k =>
      have := ih k (by simp at hk; omega)
      simp only [bgcEdgePR, List.flatMap_cons, List.cons_append, List.nil_append] at this ⊢
      simpa [show 2 * (k + 1) = 2 * k + 2 from by ring, List.getD_cons_succ] using this

/-- Paper: `cllt:bgcompare`, proof: "The same rule recovers the cost on every successful
stationary path." For a consecutive path of `R` pair edges (the window) from `u`, on success the
rule applied with the sheet of `u` returns the cost of the middle pair edge. -/
theorem bgc_rule_chain {R : ℕ} (hR : Even R) {u : Fin 19} {l : List BgPairEdge}
    (hl : BgcConsec u l) (hlen : l.length = R) (hsucc : BgcSucc R (bgcEdgeZ l)) :
    bgcRule R (bgcEdgeZ l) (bgSheet (bgPairState u)) = (l.getD (R / 2) bgcDefEdge).cost := by
  have hrun := bgc_consec_run l u hl
  have hu := bgPairGraph_holds.1 u
  have hlenPR : (bgcEdgePR l).length = (bgcEdgeZ l).length := by
    rw [bgcEdgeZ_length, bgcEdgePR_length]
  rw [bgc_rule_run hu.1 hu.2.1 hlenPR hrun hsucc]
  obtain ⟨k, hk⟩ := hR
  have hk' : k < l.length := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      obtain ⟨⟨u', -, hu'R, hm⟩, -⟩ := hsucc
      have := hm.1; omega
    · omega
  obtain ⟨e1, e2⟩ := bgc_edgePR_get l k hk'
  unfold bgcPairCost
  rw [show R = 2 * k from by omega, e1, e2, show 2 * k / 2 = k from by omega]
  rfl

end GelfondSarnak.LocalLaws
