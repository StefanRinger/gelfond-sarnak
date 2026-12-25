import GelfondSarnak.LocalLaws.BergmanUnique

/-!
# The synchronizing word modulo five (Section `cllt:bgmark`)

Paper, `pisot-laws.tex`, Section `cllt:bgmark`: the sheet recurrence `s ↦ 3s − z`
(`BgSheetRecStatement`), Lemma `cllt:bgsync` (`BergmanSyncStatement`) and the table of short
words after it (`BgShortWordStatement`).

The finite parts are checked by the kernel (`decide +kernel`): the five marked states, the
synchronization at the word `0100` (enumeration of all paths in `D`), the table of short words,
and a subset-construction certificate `bgConfs` showing that every legal word starting with `0`
can be read from every marked state inside `D` (34 configurations).

Main results: `bgSheetRec_holds`, `bergmanSync_holds`, `bgShortWord_holds`.
-/

set_option autoImplicit false

namespace GelfondSarnak.LocalLaws

/-! ## The sheet recurrence -/

/-- Paper: `cllt:bgmark`. "Reading `z` sends `s` to `3s − z` independently of the other
tracks." -/
theorem bgSheetRec_holds : BgSheetRecStatement := by
  intro s z p r s' h
  unfold bgStep at h
  by_cases h1 : (s.i0 && z || s.j0 && p || s.k0 && r) = true
  · rw [if_pos h1] at h; cases h
  rw [if_neg h1] at h
  simp only [Option.ite_none_right_eq_some] at h
  obtain ⟨-, h3⟩ := h
  simp only [Option.some.injEq] at h3
  subst h3
  unfold bgSheet
  push_cast
  have h5 : (5 : ZMod 5) = 0 := rfl
  linear_combination ((bgBit p : ZMod 5) - (s.b : ZMod 5)) * h5

theorem bgStep_t {s s' : BgState} {z p r : Bool} (h : bgStep s z p r = some s') : s'.t = !s.t := by
  unfold bgStep at h
  by_cases h1 : (s.i0 && z || s.j0 && p || s.k0 && r) = true
  · rw [if_pos h1] at h; cases h
  rw [if_neg h1] at h
  simp only [Option.ite_none_right_eq_some] at h
  obtain ⟨-, h3⟩ := h
  simp only [Option.some.injEq] at h3
  subst h3
  rfl

/-- The sheet along a run. -/
theorem bg_sheet_run : ∀ (w : List (Bool × Bool × Bool)) (s s' : BgState), bgRun s w = some s' →
    bgSheet s' = bgSheetRec (bgSheet s) (w.map Prod.fst) := by
  intro w
  induction w with
  | nil => intro s s' h; simp only [bgRun, Option.some.injEq] at h; subst h; rfl
  | cons x w ih =>
    intro s s' h
    obtain ⟨z, p, r⟩ := x
    rw [bgRun_cons] at h
    cases hst : bgStep s z p r with
    | none => rw [hst] at h; simp at h
    | some m =>
      rw [hst, Option.bind_some] at h
      rw [ih m s' h, bgSheetRec_holds s z p r m hst]
      rfl

/-- The parity bit `t` along a run. -/
theorem bg_t_run : ∀ (w : List (Bool × Bool × Bool)) (s s' : BgState), bgRun s w = some s' →
    (s'.t = s.t ↔ Even w.length) := by
  intro w
  induction w with
  | nil => intro s s' h; simp only [bgRun, Option.some.injEq] at h; subst h; simp
  | cons x w ih =>
    intro s s' h
    obtain ⟨z, p, r⟩ := x
    rw [bgRun_cons] at h
    cases hst : bgStep s z p r with
    | none => rw [hst] at h; simp at h
    | some m =>
      rw [hst, Option.bind_some] at h
      have h1 := ih m s' h
      have h2 := bgStep_t hst
      rw [List.length_cons, Nat.even_add_one, ← h1, h2]
      cases s'.t <;> cases s.t <;> simp

theorem bg_dRun_run : ∀ (w : List (Bool × Bool × Bool)) (s s' : BgState), bgDRun s w = some s' →
    bgRun s w = some s' := by
  intro w
  induction w with
  | nil => intro s s' h; exact h
  | cons x w ih =>
    intro s s' h
    obtain ⟨z, p, r⟩ := x
    simp only [bgDRun] at h
    cases hd : bgDStep s z p r with
    | none => rw [hd] at h; simp at h
    | some m =>
      rw [hd, Option.bind_some] at h
      rw [bgRun_cons, (bgDStep_spec hd).1, Option.bind_some]
      exact ih m s' h

theorem bg_dRun_mem : ∀ (w : List (Bool × Bool × Bool)) (s s' : BgState), s ∈ bgDList →
    bgDRun s w = some s' → s' ∈ bgDList := by
  intro w s s' hs h
  rcases bgDRun_run w s s' h with ⟨-, h2⟩ | ⟨-, rfl⟩
  · exact h2
  · exact hs

theorem bg_run_dRun : ∀ (w : List (Bool × Bool × Bool)) (s s' : BgState), s ∈ bgDList →
    s' ∈ bgDList → bgRun s w = some s' → bgDRun s w = some s' := by
  intro w
  induction w with
  | nil => intro s s' _ _ h; exact h
  | cons x w ih =>
    intro s s' hs hs' h
    obtain ⟨z, p, r⟩ := x
    rw [bgRun_cons] at h
    cases hst : bgStep s z p r with
    | none => rw [hst] at h; simp at h
    | some m =>
      rw [hst, Option.bind_some] at h
      have hm := bg_step_mem_D hs hst h hs'
      simp only [bgDRun, bgDStep_of_step hst hm, Option.bind_some]
      exact ih m s' hm hs' h

theorem bgDRun_append (s : BgState) (w₁ w₂ : List (Bool × Bool × Bool)) :
    bgDRun s (w₁ ++ w₂) = (bgDRun s w₁).bind fun s' => bgDRun s' w₂ := by
  induction w₁ generalizing s with
  | nil => simp [bgDRun]
  | cons x w ih =>
    obtain ⟨z, p, r⟩ := x
    simp only [List.cons_append, bgDRun]
    cases bgDStep s z p r with
    | none => simp
    | some s' => simp [ih]

/-! ## All paths in `D` with a given input word -/

/-- All output words and end states of paths in `D` from `s` reading `zs`. -/
def bgDPaths : BgState → List Bool → List (List (Bool × Bool) × BgState)
  | s, [] => [([], s)]
  | s, z :: zs => bgOutPairs.flatMap fun o =>
      match bgDStep s z o.1 o.2 with
      | some m => (bgDPaths m zs).map fun x => (o :: x.1, x.2)
      | none => []

theorem bg_mem_dPaths : ∀ (zs : List Bool) (s : BgState) (pr : List (Bool × Bool)) (s' : BgState),
    pr.length = zs.length → (bgDRun s (List.zip zs pr) = some s' ↔ (pr, s') ∈ bgDPaths s zs) := by
  intro zs
  induction zs with
  | nil =>
    intro s pr s' hl
    rw [List.length_nil, List.length_eq_zero_iff] at hl
    subst hl
    simp [bgDRun, bgDPaths, eq_comm]
  | cons z zs ih =>
    intro s pr s' hl
    rcases pr with _ | ⟨⟨p, r⟩, pr⟩
    · simp at hl
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [List.zip_cons_cons, bgDRun, bgDPaths, List.mem_flatMap]
    constructor
    · intro h
      cases hd : bgDStep s z p r with
      | none => rw [hd] at h; simp at h
      | some m =>
        rw [hd, Option.bind_some] at h
        refine ⟨(p, r), bg_mem_outPairs _, ?_⟩
        simp only [hd, List.mem_map]
        exact ⟨(pr, s'), (ih m pr s' hl).1 h, rfl⟩
    · rintro ⟨o, -, ho⟩
      cases hd : bgDStep s z o.1 o.2 with
      | none => rw [hd] at ho; simp at ho
      | some m =>
        rw [hd] at ho
        simp only [List.mem_map] at ho
        obtain ⟨x, hx, hxe⟩ := ho
        simp only [Prod.mk.injEq, List.cons.injEq] at hxe
        obtain ⟨⟨rfl, h1⟩, h2⟩ := hxe
        subst h1 h2
        rw [hd, Option.bind_some]
        exact (ih m x.1 x.2 hl).2 hx

theorem bg_dPaths_length : ∀ (zs : List Bool) (s : BgState) (x : List (Bool × Bool) × BgState),
    x ∈ bgDPaths s zs → x.1.length = zs.length := by
  intro zs
  induction zs with
  | nil => intro s x hx; simp only [bgDPaths, List.mem_singleton] at hx; subst hx; rfl
  | cons z zs ih =>
    intro s x hx
    simp only [bgDPaths, List.mem_flatMap] at hx
    obtain ⟨o, -, ho⟩ := hx
    cases hd : bgDStep s z o.1 o.2 with
    | none => rw [hd] at ho; simp at ho
    | some m =>
      rw [hd] at ho
      simp only [List.mem_map] at ho
      obtain ⟨y, hy, rfl⟩ := ho
      simp [ih m y hy]

/-! ## The kernel checks -/

/-- The five sheets. -/
def bgSheets : List (ZMod 5) := [0, 1, 2, 3, 4]

theorem bg_mem_sheets (σ : ZMod 5) : σ ∈ bgSheets := by
  revert σ; decide

/-- Part (1): the marked states. -/
def bgCheckMarked : Bool :=
  bgSheets.all fun σ => decide (bgMarked σ ∈ bgDList) && decide (bgSheet (bgMarked σ) = σ) &&
    !(bgMarked σ).t && bgOutPairs.any fun o => (bgDStep (bgMarked σ) false o.1 o.2).isSome

theorem bgCheckMarked_eq : bgCheckMarked = true := by decide +kernel

/-- Part (2): synchronization at the word `0100`. -/
def bgCheckSync : Bool :=
  bgDList.all fun s => s.t || (bgDPaths s [false, true, false, false]).all fun x =>
    !(bgOutPairs.any fun o => (bgDStep x.2 false o.1 o.2).isSome) ||
      decide (x.2 = bgMarked (bgSheet x.2))

theorem bgCheckSync_eq : bgCheckSync = true := by decide +kernel

/-- The subset construction: the indices of the `D`-successors of the states with indices in
`S` on the letter `z` (sorted, without repetition). -/
def bgSuccIdx (S : List ℕ) (z : Bool) : List ℕ :=
  (List.range 46).filter fun j => (S.flatMap fun i => bgOutPairs.filterMap fun o =>
    (bgDStep (bgDList.getD i bgZero) z o.1 o.2).map bgDIdx).contains j

/-- The configurations (set of states, last letter) of the subset construction from the marked
states after a first letter `0` (generated). -/
def bgConfs : List (List ℕ × Bool) :=
  [([0, 6], false), ([0, 11], false), ([1], false), ([2, 8], false), ([3], false),
    ([4, 10], false), ([5], false), ([7, 11], false), ([9], false), ([12], true), ([13], true),
    ([14], true), ([15, 18], true), ([16], true), ([17], true), ([19], true), ([20, 27], false),
    ([21, 22], false), ([22, 31], false), ([23, 32], false), ([24], false), ([25], false),
    ([26, 30], false), ([28, 34], false), ([29], false), ([33], false), ([35], true),
    ([36], true), ([37, 41], true), ([38], true), ([39, 42], true), ([39, 44], true),
    ([40, 45], true), ([43], true)]

/-- The configurations start at the marked states, are nonempty, and are closed under legal
letters. -/
def bgCheckConfs : Bool :=
  (bgSheets.all fun σ => bgConfs.contains (bgSuccIdx [bgDIdx (bgMarked σ)] false, false)) &&
    bgConfs.all fun c => !c.1.isEmpty && c.1.all (· < 46) &&
      [false, true].all fun z => (c.2 && z) || bgConfs.contains (bgSuccIdx c.1 z, z)

theorem bgCheckConfs_eq : bgCheckConfs = true := by decide +kernel

/-- The short-word table. -/
def bgCheckShort : Bool :=
  bgShortTable.all fun row => decide ((bgShortSegment row.1).length = 10) &&
    bgSheets.all fun σ =>
      let P := (bgDPaths (bgMarked σ) (bgShortSegment row.1)).filter fun x =>
        decide (x.2 = bgMarked (bgSheet x.2))
      !P.isEmpty && P.all fun x => decide (bgSheet x.2 = row.2.1.getD σ.val 0) &&
        decide (bgPairWordCost x.1 = row.2.2.getD σ.val 0)

theorem bgCheckShort_eq : bgCheckShort = true := by decide +kernel

/-! ## Soundness -/

theorem bg_marked_spec (σ : ZMod 5) : bgMarked σ ∈ bgDList ∧ bgSheet (bgMarked σ) = σ ∧
    (bgMarked σ).t = false ∧ ∃ p r m, bgDStep (bgMarked σ) false p r = some m := by
  have h := List.all_eq_true.1 bgCheckMarked_eq σ (bg_mem_sheets σ)
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.any_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, o, -, h4⟩ := h
  refine ⟨h1, h2, h3, o.1, o.2, Option.isSome_iff_exists.1 h4⟩

theorem bg_sync_core {s : BgState} (hs : s ∈ bgDList) (ht : s.t = false)
    (pr : List (Bool × Bool)) (s' : BgState) (hl : pr.length = 4)
    (h : bgDRun s (List.zip [false, true, false, false] pr) = some s')
    (hz : ∃ p r m, bgDStep s' false p r = some m) : s' = bgMarked (bgSheet s') := by
  have hc := List.all_eq_true.1 bgCheckSync_eq s hs
  rw [ht, Bool.false_or] at hc
  have hx := List.all_eq_true.1 hc (pr, s') ((bg_mem_dPaths _ s pr s' (by simp [hl])).1 h)
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at hx
  rcases hx with hx | hx
  · obtain ⟨p, r, m, hm⟩ := hz
    have := hx (p, r) (bg_mem_outPairs _)
    simp [hm] at this
  · exact hx

theorem bg_mem_succIdx {S : List ℕ} {z : Bool} {j : ℕ} (hj : j ∈ bgSuccIdx S z) :
    ∃ i ∈ S, ∃ o : Bool × Bool, ∃ m, bgDStep (bgDList.getD i bgZero) z o.1 o.2 = some m ∧
      bgDIdx m = j := by
  unfold bgSuccIdx at hj
  simp only [List.mem_filter, List.contains_iff_mem, List.mem_flatMap, List.mem_filterMap,
    Option.map_eq_some_iff] at hj
  obtain ⟨-, i, hi, o, -, m, hm, hmj⟩ := hj
  exact ⟨i, hi, o, m, hm, hmj⟩

theorem bg_conf_path : ∀ (u : List Bool) (c : List ℕ × Bool), c ∈ bgConfs →
    bgLegalB (c.2 :: u) = true → ∃ i ∈ c.1, ∃ pr : List (Bool × Bool), ∃ s',
      pr.length = u.length ∧ bgDRun (bgDList.getD i bgZero) (List.zip u pr) = some s' := by
  have hC := bgCheckConfs_eq
  unfold bgCheckConfs at hC
  rw [Bool.and_eq_true] at hC
  intro u
  induction u with
  | nil =>
    intro c hc _
    have h := List.all_eq_true.1 hC.2 c hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
    obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ h.1.1
    exact ⟨i, hi, [], _, rfl, rfl⟩
  | cons z u ih =>
    intro c hc hleg
    have h := List.all_eq_true.1 hC.2 c hc
    simp only [Bool.and_eq_true] at h
    have hz := List.all_eq_true.1 h.2 z (bg_mem_bool z)
    simp only [bgLegalB, Bool.and_eq_true, Bool.not_eq_true'] at hleg
    rw [hleg.1, Bool.false_or, List.contains_iff_mem] at hz
    obtain ⟨j, hj, pr, s', hl, hrun⟩ := ih _ hz hleg.2
    obtain ⟨i, hi, o, m, hm, rfl⟩ := bg_mem_succIdx hj
    have hmD := (bgDStep_spec hm).2
    rw [bg_getD_idx hmD] at hrun
    refine ⟨i, hi, o :: pr, s', by simp [hl], ?_⟩
    simp only [List.zip_cons_cons, bgDRun, hm, Option.bind_some]
    exact hrun

theorem bgLegalB_append_false : ∀ w : List Bool, bgLegalB (w ++ [false]) = bgLegalB w
  | [] => rfl
  | [a] => by cases a <;> rfl
  | a :: b :: w => by
    have := bgLegalB_append_false (b :: w)
    show (!(a && b) && bgLegalB ((b :: w) ++ [false])) = (!(a && b) && bgLegalB (b :: w))
    rw [this]

theorem bg_take_zip {α β : Type} (l : List α) (l' : List β) (i : ℕ) :
    (List.zip l l').take i = List.zip (l.take i) (l'.take i) := by
  simp only [List.zip_eq_zipWith, List.take_zipWith]

theorem bg_drop_zip {α β : Type} (l : List α) (l' : List β) (i : ℕ) :
    (List.zip l l').drop i = List.zip (l.drop i) (l'.drop i) := by
  simp only [List.zip_eq_zipWith, List.drop_zipWith]

theorem bg_take_drop_eq {α : Type} (l : List α) (n : ℕ) :
    l = l.take n ++ l.drop n := (List.take_append_drop n l).symm

/-- Paper: Lemma `cllt:bgsync`, part (4): a path between marked states exists, is unique,
and has the recurrence as final sheet. -/
theorem bg_sync_four (σ : ZMod 5) (w : List Bool) (hw : BgMarkSegment w) :
    (∃! pr : List (Bool × Bool), pr.length = w.length ∧
        ∃ σ', bgDRun (bgMarked σ) (List.zip w pr) = some (bgMarked σ')) ∧
      ∀ (pr : List (Bool × Bool)) (σ' : ZMod 5), pr.length = w.length →
        bgDRun (bgMarked σ) (List.zip w pr) = some (bgMarked σ') → σ' = bgSheetRec σ w := by
  obtain ⟨hleg, hev, h4, hhead, hlast⟩ := hw
  obtain ⟨hmD, hmS, hmT, -⟩ := bg_marked_spec σ
  -- the final sheet
  have hsheet : ∀ (pr : List (Bool × Bool)) (σ' : ZMod 5), pr.length = w.length →
      bgDRun (bgMarked σ) (List.zip w pr) = some (bgMarked σ') → σ' = bgSheetRec σ w := by
    intro pr σ' hl h
    have h1 := bg_sheet_run _ _ _ (bg_dRun_run _ _ _ h)
    rw [(bg_marked_spec σ').2.1, hmS, List.map_fst_zip (by omega)] at h1
    exact h1
  refine ⟨?_, hsheet⟩
  rcases w with _ | ⟨z₀, w'⟩
  · simp at h4
  simp only [List.head?_cons, Option.some.injEq] at hhead
  subst hhead
  -- existence via the subset construction
  have hc₀ := bgCheckConfs_eq
  unfold bgCheckConfs at hc₀
  rw [Bool.and_eq_true] at hc₀
  have hc := List.all_eq_true.1 hc₀.1 σ (bg_mem_sheets σ)
  rw [List.contains_iff_mem] at hc
  have hleg' : bgLegalB (false :: (w' ++ [false])) = true := by
    rw [← List.cons_append, bgLegalB_append_false]; exact hleg
  obtain ⟨i, hi, pr, s', hl, hrun⟩ := bg_conf_path (w' ++ [false]) _ hc hleg'
  obtain ⟨j, hj, o, m, hm, rfl⟩ := bg_mem_succIdx hi
  simp only [List.mem_singleton] at hj
  subst hj
  rw [bg_getD_idx hmD] at hm
  have hmD' := (bgDStep_spec hm).2
  rw [bg_getD_idx hmD'] at hrun
  -- the full path on `w ++ [0]`
  set W := false :: w' with hW
  set PR := o :: pr with hPR
  have hPRl : PR.length = W.length + 1 := by simp [hPR, hW, hl]
  have hfull : bgDRun (bgMarked σ) (List.zip (W ++ [false]) PR) = some s' := by
    simp only [hW, hPR, List.cons_append, List.zip_cons_cons, bgDRun, hm, Option.bind_some]
    exact hrun
  rw [bg_take_drop_eq PR W.length, List.zip_append (by simp [hPRl]), bgDRun_append] at hfull
  cases h₁ : bgDRun (bgMarked σ) (List.zip W (PR.take W.length)) with
  | none => rw [h₁] at hfull; simp at hfull
  | some s₁ =>
  rw [h₁, Option.bind_some] at hfull
  have hdl : (PR.drop W.length).length = 1 := by simp [hPRl]
  obtain ⟨⟨p', r'⟩, hd1⟩ : ∃ x, PR.drop W.length = [x] := List.length_eq_one_iff.1 hdl
  rw [hd1] at hfull
  simp only [List.zip_cons_cons, List.zip_nil_left, bgDRun] at hfull
  have hzero : ∃ p r m, bgDStep s₁ false p r = some m := by
    cases hst : bgDStep s₁ false p' r' with
    | none => rw [hst] at hfull; simp at hfull
    | some m' => exact ⟨p', r', m', hst⟩
  -- the synchronization at the last four letters
  have hWl : W.length = (W.length - 4) + 4 := by omega
  set prW := PR.take W.length with hprW
  have hprWl : prW.length = W.length := by simp [hprW, hPRl]
  have hsplitW := bg_take_drop_eq W (W.length - 4)
  have hsplitP := bg_take_drop_eq prW (W.length - 4)
  rw [hlast] at hsplitW
  have h₁' := h₁
  rw [hsplitW, hsplitP, List.zip_append (by simp [hprWl]), bgDRun_append] at h₁'
  cases h₀ : bgDRun (bgMarked σ) (List.zip (W.take (W.length - 4)) (prW.take (W.length - 4)))
    with
  | none => rw [h₀] at h₁'; simp at h₁'
  | some s₀ =>
  rw [h₀, Option.bind_some] at h₁'
  have hs₀D := bg_dRun_mem _ _ _ hmD h₀
  have hs₀t : s₀.t = false := by
    have := (bg_t_run _ _ _ (bg_dRun_run _ _ _ h₀)).2
    rw [hmT] at this
    apply this
    rw [List.length_zip]
    simp only [List.length_take, hprWl, min_self]
    obtain ⟨q, hq⟩ := hev
    exact ⟨q - 2, by omega⟩
  have hs₁ := bg_sync_core hs₀D hs₀t _ s₁ (by simp [hprWl]; omega) h₁' hzero
  have h₁m : bgDRun (bgMarked σ) (List.zip W prW) = some (bgMarked (bgSheet s₁)) :=
    h₁.trans (congrArg some hs₁)
  refine ⟨prW, ⟨hprWl, bgSheet s₁, h₁m⟩, ?_⟩
  -- uniqueness
  rintro pr₂ ⟨hl₂, σ₂, h₂⟩
  have e₂ := hsheet pr₂ σ₂ hl₂ h₂
  have e₁ := hsheet prW (bgSheet s₁) hprWl h₁m
  have hend : bgMarked σ₂ = s₁ := by rw [e₂, ← e₁]; exact hs₁.symm
  rw [hend] at h₂
  have hs₁D := bg_dRun_mem _ _ _ hmD h₁
  exact bgTransUnique_holds _ hmD _ hs₁D W pr₂ prW hl₂ hprWl (bg_dRun_run _ _ _ h₂)
    (bg_dRun_run _ _ _ h₁)

theorem bg_sheet_zero : bgSheet bgZero = 0 := by
  unfold bgSheet bgZero; simp

/-- Paper: Lemma `cllt:bgsync`, part (3): at every marked cut of an accepting path the state
is the marked state of the sheet given by the recurrence. -/
theorem bg_sync_three (zs ps rs : List Bool) (d0 : Bool) (hacc : BgAccepts zs ps rs d0) (k : ℕ)
    (hk : BgMarkedCut zs k) :
    bgRun bgZero ((bgTriples zs ps rs).take (zs.length - k)) =
      some (bgMarked (bgSheetRec 0 (zs.take (zs.length - k)))) := by
  obtain ⟨hev, hk2, hkl, hcut⟩ := hk
  have hacc' := hacc
  obtain ⟨hpl, hrl, s, hrun, hterm⟩ := hacc'
  set N := zs.length with hN
  set T := bgTriples zs ps rs with hT
  have hTl : T.length = N := by
    simp only [hT, bgTriples, List.length_zip, hpl, hrl, min_self, ← hN]
  -- `N` is even
  have hNev : Even N := by
    have h1 := (bg_t_run _ _ _ hrun).1
    have ht : s.t = false := by
      unfold bgTerminal at hterm
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hterm
      exact hterm.1.1.1.1.1
    rw [hTl] at h1
    exact h1 (by rw [ht]; rfl)
  set j := N - (k + 4) with hj
  have hjk : j + 4 = N - k := by omega
  -- the states at the three cuts
  obtain ⟨s₀, hs₀D, h₀⟩ := bgTransTrim_holds.2.2.2.2.2 zs ps rs d0 hacc j (by omega)
  obtain ⟨s₁, hs₁D, h₁⟩ := bgTransTrim_holds.2.2.2.2.2 zs ps rs d0 hacc (N - k) (by omega)
  obtain ⟨s₂, hs₂D, h₂⟩ := bgTransTrim_holds.2.2.2.2.2 zs ps rs d0 hacc (N - k + 1) (by omega)
  -- the four letters `0100`
  have hcut4 : (zs.drop j).take 4 = [false, true, false, false] := by
    have : (zs.drop j).take 4 = ((zs.drop j).take 5).take 4 := by
      rw [List.take_take]; rfl
    rw [this, hcut]; rfl
  have hcut1 : ((zs.drop j).drop 4).take 1 = [false] := by
    have : ((zs.drop j).drop 4).take 1 = ((zs.drop j).take 5).drop 4 := by
      rw [List.drop_take]
    rw [this, hcut]; rfl
  have hseg : (T.drop j).take 4 =
      List.zip [false, true, false, false] (((ps.zip rs).drop j).take 4) := by
    rw [hT, bgTriples, bg_drop_zip, bg_take_zip, hcut4]
  have hseg1 : (T.drop (N - k)).take 1 = List.zip [false] (((ps.zip rs).drop (N - k)).take 1) := by
    rw [hT, bgTriples, bg_drop_zip, bg_take_zip, ← hjk, ← List.drop_drop, hcut1]
  -- the run from `s₀` to `s₁` stays in `D`
  have h01 : bgRun s₀ ((T.drop j).take 4) = some s₁ := by
    have := h₁
    rw [← hjk, List.take_add, bgRun_append, h₀, Option.bind_some] at this
    exact this
  rw [hseg] at h01
  have h01D := bg_run_dRun _ _ _ hs₀D hs₁D h01
  have h12 : bgRun s₁ ((T.drop (N - k)).take 1) = some s₂ := by
    have := h₂
    rw [List.take_add, bgRun_append, h₁, Option.bind_some] at this
    exact this
  rw [hseg1] at h12
  have hzero : ∃ p r m, bgDStep s₁ false p r = some m := by
    have hl1 : (((ps.zip rs).drop (N - k)).take 1).length = 1 := by
      simp [List.length_zip, hpl, hrl]; omega
    obtain ⟨⟨p, r⟩, hx⟩ := List.length_eq_one_iff.1 hl1
    rw [hx] at h12
    simp only [List.zip_cons_cons, List.zip_nil_left, bgRun] at h12
    cases hst : bgStep s₁ false p r with
    | none => rw [hst] at h12; simp at h12
    | some m =>
      rw [hst, Option.bind_some] at h12
      simp only [Option.some.injEq] at h12
      subst h12
      exact ⟨p, r, m, bgDStep_of_step hst hs₂D⟩
  have hs₀t : s₀.t = false := by
    have := (bg_t_run _ _ _ h₀).2
    rw [show bgZero.t = false from rfl] at this
    apply this
    rw [List.length_take, hTl, min_eq_left (by omega)]
    obtain ⟨q, hq⟩ := hNev
    obtain ⟨q', hq'⟩ := hev
    exact ⟨q - q' - 2, by omega⟩
  have hs₁ := bg_sync_core hs₀D hs₀t _ s₁ (by simp [List.length_zip, hpl, hrl]; omega) h01D
    hzero
  have hsh := bg_sheet_run _ _ _ h₁
  simp only [bgTriples] at hsh
  rw [bg_sheet_zero, bg_take_zip, List.map_fst_zip (by
    simp [List.length_zip, hpl, hrl])] at hsh
  rw [h₁, hs₁, hsh]

/-- Paper: Lemma `cllt:bgsync`. -/
theorem bergmanSync_holds : BergmanSyncStatement := by
  refine ⟨fun σ => bg_marked_spec σ, fun s hs ht pr s' hl h hz => bg_sync_core hs ht pr s' hl h hz,
    bg_sync_three, bg_sync_four⟩

/-- Paper: `cllt:bgmark`, the table after Lemma `cllt:bgsync`. -/
theorem bgShortWord_holds : BgShortWordStatement := by
  intro row hrow σ
  have h := List.all_eq_true.1 bgCheckShort_eq row hrow
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hlen, h⟩ := h
  have h := List.all_eq_true.1 h σ (bg_mem_sheets σ)
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
  obtain ⟨hne, hall⟩ := h
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
    rw [List.mem_filter, decide_eq_true_eq] at hx
    have hxl := bg_dPaths_length _ _ _ hx.1
    refine ⟨x.1, bgSheet x.2, by rw [hxl, hlen], ?_⟩
    rw [← hx.2]
    exact (bg_mem_dPaths _ _ x.1 x.2 hxl).2 hx.1
  · intro pr σ' hl hrun
    have hmem := (bg_mem_dPaths _ _ pr _ (by rw [hl, hlen])).1 hrun
    have hσ' := (bg_marked_spec σ').2.1
    have hx := List.all_eq_true.1 hall (pr, bgMarked σ') (by
      rw [List.mem_filter, decide_eq_true_eq]
      exact ⟨hmem, by rw [hσ']⟩)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
    rw [hσ'] at hx
    exact hx

end GelfondSarnak.LocalLaws
