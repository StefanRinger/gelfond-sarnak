import GelfondSarnak.LocalLaws.BergmanTrimCheck
import GelfondSarnak.LocalLaws.BergmanStatements

/-!
# The trimmed transducer (Section `cllt:bgtrans`)

Paper, `pisot-laws.tex`, Section `cllt:bgtrans`: "Trim to states reachable from zero and
admitting a path to a terminal state. [...] This gives `|R| = 4053`, `|D| = 46` with `69` edges
inside `D`." The finite calculation is checked by the kernel on the generated certificates of
`BergmanCertR.lean` (`decide +kernel`, in `BergmanTrimCheck.lean`):

* `bgRTree`: the 4053 reachable states with BFS depth and parent data (closure under all
  steps, parents, strictly increasing codes);
* `bgDTree`, `bgDWitness`: the codes of `D` and, for each state of `D`, a word to a terminal
  state; the dead set `R ∖ D` is closed and contains no terminal state.

Main result: `bgTransTrim_holds : BgTransTrimStatement`.
-/

set_option autoImplicit false

namespace GelfondSarnak.LocalLaws

/-! ## Soundness -/

/-- The reachable states are the states of `bgRTree`. -/
theorem bg_reachable_iff (s : BgState) : BgReachable s ↔ s ∈ bgTreeStates bgRTree :=
  bg_reachable_iff_of_checks bgRTree bgCheckClosed_R bgCheckParents_R bgZero_in_R s

theorem bg_D_found {s : BgState} (hs : s ∈ bgDList) :
    (bgDTree.find (bgCode s)).isSome = true ∧ s ∈ bgTreeStates bgRTree := by
  have h := bgCheckDTree_eq
  unfold bgCheckDTree at h
  rw [Bool.and_eq_true] at h
  have h0 := List.all_eq_true.1 h.1 s hs
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h0
  obtain ⟨⟨h1, h2⟩, h3⟩ := h0
  refine ⟨h1, ?_⟩
  obtain ⟨⟨d, a⟩, hf⟩ := Option.isSome_iff_exists.1 h2
  exact List.mem_map.2 ⟨_, BgTree.find_mem hf, h3⟩

theorem bg_DTree_sound {k d a : ℕ} (h : bgDTree.find k = some (d, a)) : bgDecode k ∈ bgDList := by
  have hc := bgCheckDTree_eq
  unfold bgCheckDTree at hc
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  exact hc.2 _ (BgTree.find_mem h)

theorem bg_D_reachable {s : BgState} (hs : s ∈ bgDList) : BgReachable s :=
  (bg_reachable_iff s).2 (bg_D_found hs).2

theorem bg_D_coreachable {s : BgState} (hs : s ∈ bgDList) : BgCoReachable s := by
  have h := bgCheckWitness_eq
  unfold bgCheckWitness at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hlen, hall⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hs
  have hi' : i < bgDWitness.length := by rw [hlen]; exact hi
  have hlz : i < (List.zip bgDList bgDWitness).length := by simp [List.length_zip, hi, hi']
  have hmem := List.getElem_mem hlz
  rw [List.getElem_zip] at hmem
  have hc := hall _ hmem
  simp only at hc
  split at hc
  · next s' hr => exact ⟨_, s', _, hr, hc⟩
  · simp at hc

/-- Runs from the dead set stay in the dead set. -/
theorem bg_dead_run : ∀ (w : List (Bool × Bool × Bool)) (s s' : BgState),
    s ∈ bgTreeStates bgRTree → s ∉ bgDList → bgRun s w = some s' →
      s' ∈ bgTreeStates bgRTree ∧ s' ∉ bgDList ∧ ∀ d0, bgTerminal s' d0 = false := by
  have hdead := bgCheckDead_eq
  unfold bgCheckDead at hdead
  have hcodes := bgCheckCodes_R
  unfold bgCheckCodes at hcodes
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcodes
  -- the local property of a dead state
  have hloc : ∀ s, s ∈ bgTreeStates bgRTree → s ∉ bgDList →
      (∀ d0, bgTerminal s d0 = false) ∧ ∀ z p r s', bgStep s z p r = some s' → s' ∉ bgDList := by
    intro s hs hsD
    unfold bgTreeStates at hs
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs
    have h := List.all_eq_true.1 hdead x hx
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨⟨d, a⟩, hf⟩ := Option.isSome_iff_exists.1 h
      exact absurd (bg_DTree_sound hf) hsD
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨⟨h0, h1⟩, h2⟩ := h
      refine ⟨fun d0 => by cases d0 <;> assumption, fun z p r s' hst hs'D => ?_⟩
      have h3 := List.all_eq_true.1 h2 (z, p, r) (by
        simp only [bgAllTriples]; cases z <;> cases p <;> cases r <;> simp)
      simp only [hst] at h3
      have hf := (bg_D_found hs'D).1
      rw [Option.isNone_iff_eq_none] at h3
      rw [h3] at hf
      simp at hf
  intro w
  induction w with
  | nil =>
    intro s s' hs hsD h
    simp only [bgRun, Option.some.injEq] at h
    subst h
    exact ⟨hs, hsD, (hloc _ hs hsD).1⟩
  | cons x w ih =>
    intro s s' hs hsD h
    obtain ⟨z, p, r⟩ := x
    rw [bgRun_cons] at h
    cases hst : bgStep s z p r with
    | none => rw [hst] at h; simp at h
    | some m =>
      rw [hst] at h
      exact ih m s' (bg_closed_sound bgRTree bgCheckClosed_R hs hst)
        ((hloc s hs hsD).2 z p r m hst) h

theorem bg_mem_D_iff (s : BgState) : s ∈ bgDList ↔ BgReachable s ∧ BgCoReachable s := by
  constructor
  · intro hs; exact ⟨bg_D_reachable hs, bg_D_coreachable hs⟩
  · rintro ⟨hr, ⟨w, s', d0, hw, ht⟩⟩
    by_contra hsD
    have h := bg_dead_run w s s' ((bg_reachable_iff s).1 hr) hsD hw
    rw [h.2.2 d0] at ht
    exact absurd ht (by simp)

theorem bg_reachable_ncard : {s : BgState | BgReachable s}.ncard = 4053 := by
  have hset : {s : BgState | BgReachable s} = ↑(bgTreeStates bgRTree).toFinset := by
    ext s
    simp only [Set.mem_setOf_eq, List.coe_toFinset]
    exact bg_reachable_iff s
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup
    (bg_treeStates_nodup bgRTree bgCheckCodes_R)]
  unfold bgTreeStates
  rw [List.length_map, bgR_length]

/-- Paper: `cllt:bgtrans` and the proof of `cllt:bgsync` (trimming): `D` is the set of
reachable and co-reachable states, `|R| = 4053`, `|D| = 46`, `69` edges inside `D`, and accepting
paths stay in `D`. -/
theorem bgTransTrim_holds : BgTransTrimStatement := by
  refine ⟨bg_mem_D_iff, bgDList_nodup, bgDList_length, bgDEdges_length, bg_reachable_ncard, ?_⟩
  intro zs ps rs d0 hacc k _
  obtain ⟨-, -, s, hrun, hterm⟩ := hacc
  have hsplit := bgRun_append bgZero ((bgTriples zs ps rs).take k) ((bgTriples zs ps rs).drop k)
  rw [List.take_append_drop, hrun] at hsplit
  cases hk : bgRun bgZero ((bgTriples zs ps rs).take k) with
  | none => rw [hk] at hsplit; simp at hsplit
  | some m =>
    rw [hk] at hsplit
    simp only [Option.bind_some] at hsplit
    refine ⟨m, (bg_mem_D_iff m).2 ⟨⟨_, hk⟩, ⟨_, s, d0, hsplit.symm, hterm⟩⟩, rfl⟩

end GelfondSarnak.LocalLaws
