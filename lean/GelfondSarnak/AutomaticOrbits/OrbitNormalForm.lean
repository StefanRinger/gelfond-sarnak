import GelfondSarnak.AutomaticOrbits.Statements

/-!
# The least-significant-first normal form (`AutNormalFormStatement`)

Paper, Appendix `integer-automata.tex`, §`b:automatic-structure`, first paragraph: "all states of
`𝒮` are reachable from `ι`, and high zero padding does not change the output, including at the
empty word. Every automatic sequence admits this convention. Indeed, in a
most-significant-digit presentation first add a start state ignoring leading zeros. Read
backwards by storing a transformation `B` of that state set, initially the identity, and
updating `B ← B ∘ δ_d`. Output `o(B(ι))`. ... Remove unreachable states afterwards."

* `msdLift`: the most-significant-first automaton with a fresh start state ignoring leading zeros
  (`Option S`, the fresh state is `none`).
* `transformAutomaton`: the least-significant-first automaton on transformations `B`, with
  `B ← B ∘ δ_d`; its output `o(B(⋆))` is invariant under a zero step at every state.
* `lastNonzeroAutomaton`: for a least-significant-first presentation (not treated explicitly in
  the paper) the pair (current state, state after the last nonzero digit); its output is the
  output at the second coordinate, again zero-step invariant at every state.
* `autNormalForm_holds : AutNormalFormStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open Classical
open GelfondSarnak.Automata

namespace NormalForm

variable {q : ℕ} {S : Type}

/-- The canonical digits of a nonzero natural number: lowest digit first. -/
theorem lsdDigits_of_ne_zero (hq : 2 ≤ q) {n : ℕ} (hn : n ≠ 0) :
    lsdDigits hq n = ⟨n % q, Nat.mod_lt _ (by omega)⟩ :: lsdDigits hq (n / q) := by
  rw [lsdDigits, dif_neg hn]

/-! ### Least-significant-first presentations -/

/-- The pair automaton (current state, state after the last nonzero digit). -/
def lastNonzeroAutomaton (M : Automaton q S) : Automaton q (S × S) where
  initial := (M.initial, M.initial)
  step d x := if d.val = 0 then (M.step d x.1, x.2) else (M.step d x.1, M.step d x.1)

theorem lastNonzero_run_fst (M : Automaton q S) (w : List (Fin q)) (x : S × S) :
    ((lastNonzeroAutomaton M).run w x).1 = M.run w x.1 := by
  induction w generalizing x with
  | nil => rfl
  | cons d w ih =>
      rw [Automaton.run_cons, Automaton.run_cons, ih]
      congr 1
      simp only [lastNonzeroAutomaton]
      split_ifs <;> rfl

theorem lastNonzero_run_snd (M : Automaton q S) (hq : 2 ≤ q) (n : ℕ) (hn : n ≠ 0)
    (x : S × S) :
    ((lastNonzeroAutomaton M).run (lsdDigits hq n) x).2 = M.run (lsdDigits hq n) x.1 := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    rw [lsdDigits_of_ne_zero hq hn, Automaton.run_cons, Automaton.run_cons]
    by_cases hdiv : n / q = 0
    · have hlt : n < q := by
        by_contra h
        push Not at h
        have : 1 ≤ n / q := (Nat.one_le_div_iff (by omega)).mpr h
        omega
      have hmod : n % q = n := Nat.mod_eq_of_lt hlt
      rw [hdiv, lsdDigits_zero, Automaton.run_nil, Automaton.run_nil]
      simp only [lastNonzeroAutomaton, hmod, hn, if_false]
    · rw [ih (n / q) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega)) hdiv]
      congr 1
      simp only [lastNonzeroAutomaton]
      split_ifs <;> rfl

theorem lastNonzero_lsdOutput (M : Automaton q S) (hq : 2 ≤ q) (o : S → ℂ) (n : ℕ) :
    (lastNonzeroAutomaton M).lsdOutput hq (fun x => o x.2) n = M.lsdOutput hq o n := by
  unfold Automaton.lsdOutput
  by_cases hn : n = 0
  · subst hn
    simp [lastNonzeroAutomaton]
  · show o ((lastNonzeroAutomaton M).run (lsdDigits hq n) (M.initial, M.initial)).2 = _
    rw [lastNonzero_run_snd M hq n hn]

theorem lastNonzero_zero_invariant (M : Automaton q S) (hq : 2 ≤ q) (o : S → ℂ)
    (x : S × S) :
    (fun y : S × S => o y.2) ((lastNonzeroAutomaton M).step ⟨0, by omega⟩ x) = o x.2 := by
  simp [lastNonzeroAutomaton]

/-! ### Most-significant-first presentations -/

/-- The most-significant-first automaton with a fresh start state `none` ignoring leading
zeros. -/
def msdLift (M : Automaton q S) : Automaton q (Option S) where
  initial := none
  step d x := match x with
    | none => if d.val = 0 then none else some (M.step d M.initial)
    | some s => some (M.step d s)

/-- The output of the lifted automaton: the fresh start state reads like `ι`. -/
def msdLiftOut (M : Automaton q S) (o : S → ℂ) : Option S → ℂ
  | none => o M.initial
  | some s => o s

/-- Reading the reversed canonical digits from the fresh start state. -/
theorem msdLift_run_reverse (M : Automaton q S) (hq : 2 ≤ q) (n : ℕ) :
    (msdLift M).run (lsdDigits hq n).reverse none =
      if n = 0 then none else some (M.msdState hq n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst hn
      simp
    · rw [if_neg hn, lsdDigits_of_ne_zero hq hn, List.reverse_cons, Automaton.run_append,
        ih (n / q) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega)),
        M.msdState_of_ne_zero hq hn, Automaton.run_singleton]
      by_cases hdiv : n / q = 0
      · have hlt : n < q := by
          by_contra h
          push Not at h
          have : 1 ≤ n / q := (Nat.one_le_div_iff (by omega)).mpr h
          omega
        have hmod : n % q = n := Nat.mod_eq_of_lt hlt
        rw [if_pos hdiv, hdiv, M.msdState_zero]
        simp only [msdLift, hmod, hn, if_false]
      · rw [if_neg hdiv]
        rfl

/-- The least-significant-first automaton on transformations: `B ← B ∘ δ_d`. -/
def transformAutomaton (M : Automaton q S) : Automaton q (Option S → Option S) where
  initial := id
  step d B := B ∘ (msdLift M).step d

theorem transform_run (M : Automaton q S) (w : List (Fin q)) (B : Option S → Option S)
    (x : Option S) :
    (transformAutomaton M).run w B x = B ((msdLift M).run w.reverse x) := by
  induction w generalizing B x with
  | nil => rfl
  | cons d w ih =>
      rw [Automaton.run_cons, ih, List.reverse_cons, Automaton.run_append,
        Automaton.run_singleton]
      rfl

/-- The output `o(B(⋆))` of a transformation. -/
def transformOut (M : Automaton q S) (o : S → ℂ) (B : Option S → Option S) : ℂ :=
  msdLiftOut M o (B none)

theorem transform_lsdOutput (M : Automaton q S) (hq : 2 ≤ q) (o : S → ℂ) (n : ℕ) :
    (transformAutomaton M).lsdOutput hq (transformOut M o) n = M.msdOutput hq o n := by
  unfold Automaton.lsdOutput transformOut Automaton.msdOutput
  rw [transform_run, msdLift_run_reverse]
  by_cases hn : n = 0
  · subst hn
    simp [transformAutomaton, msdLiftOut]
  · rw [if_neg hn]
    rfl

theorem transform_zero_invariant (M : Automaton q S) (hq : 2 ≤ q) (o : S → ℂ)
    (B : Option S → Option S) :
    transformOut M o ((transformAutomaton M).step ⟨0, by omega⟩ B) = transformOut M o B := by
  simp [transformOut, transformAutomaton, msdLift]

/-! ### Removal of unreachable states -/

theorem reachablePart_lsdOutput {T : Type} (M : Automaton q T) (hq : 2 ≤ q) (o : T → ℂ)
    (n : ℕ) :
    M.reachablePart.lsdOutput hq (fun s => o s.val) n = M.lsdOutput hq o n := by
  unfold Automaton.lsdOutput
  show o (M.reachablePart.run (lsdDigits hq n) M.reachablePart.initial).val = _
  rw [M.reachablePart_run_val]
  rfl

theorem reachablePart_reachable {T : Type} (M : Automaton q T) (s : {t : T // M.Reachable t}) :
    M.reachablePart.Reachable s := by
  obtain ⟨w, hw⟩ := s.property
  refine ⟨w, Subtype.ext ?_⟩
  rw [M.reachablePart_run_val]
  exact hw

/-- Restricting a zero-step invariant output to the reachable states. -/
theorem normalForm_of_lsd {T : Type} [Fintype T] (M : Automaton q T) (hq : 2 ≤ q)
    (o : T → ℂ) (hzero : ∀ s, o (M.step ⟨0, by omega⟩ s) = o s) (a : ℕ → ℂ)
    (ha : ∀ n, M.lsdOutput hq o n = a n) :
    ∃ (S' : Type) (_ : Fintype S') (_ : DecidableEq S') (M' : Automaton q S')
      (o' : S' → ℂ), (∀ s : S', M'.Reachable s) ∧
        (∀ s : S', o' (M'.step ⟨0, by omega⟩ s) = o' s) ∧ ∀ n : ℕ, M'.lsdOutput hq o' n = a n := by
  refine ⟨{t : T // M.Reachable t}, inferInstance, inferInstance, M.reachablePart,
    fun s => o s.val, reachablePart_reachable M, fun s => hzero s.val, fun n => ?_⟩
  rw [reachablePart_lsdOutput]
  exact ha n

end NormalForm

open NormalForm

/-- Paper: §`b:automatic-structure` ("Every automatic sequence admits this convention"): every
automatic sequence, read in either direction, is the least-significant-first output of an
automaton in the same base with all states reachable and an output invariant under a zero step
at every state. -/
theorem autNormalForm_holds : AutNormalFormStatement := by
  intro p
  have hq := p.q_ge_two
  cases hdir : p.dir with
  | lowFirst =>
      refine normalForm_of_lsd (lastNonzeroAutomaton p.machine) hq (fun x => p.out x.2)
        (lastNonzero_zero_invariant p.machine hq p.out) p.seq (fun n => ?_)
      rw [lastNonzero_lsdOutput]
      unfold AutPres.seq
      rw [hdir]
  | highFirst =>
      refine normalForm_of_lsd (transformAutomaton p.machine) hq (transformOut p.machine p.out)
        (transform_zero_invariant p.machine hq p.out) p.seq (fun n => ?_)
      rw [transform_lsdOutput]
      unfold AutPres.seq
      rw [hdir]

end GelfondSarnak.AutomaticOrbits
