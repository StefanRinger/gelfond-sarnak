import GelfondSarnak.PisotNumeration.CXStmtSystems

/-!
# Digit words of Ostrowski expansions

Paper, Appendix `pisot.tex`, proof of Corollary `c:ostrowski-automata` ("Canonical uniqueness
gives exactly one integer label for every accepted address, including the zero and top
conventions"), with Section `c:frames` ("In the resulting high-first presentation add an initial
state ignoring leading zeros").

Combinatorics of the words read by the automaton.

* `cxostSeg A D n m`: the high-first word `D(n+m−1) ⋯ D(n)` of a digit function `D` on
  `[n, n+m)`; `cxostSeg_add` (concatenation), `cxostSeg_congr`, `cxostSeg_zero`.
* `cxostDrop w`: deletion of leading zeros; `cxostDrop_seg_eq`: the canonical word of a digit
  function supported below `H₀` does not depend on the height `H ≥ H₀`.
* `cxost_ostWord_eq`: the canonical Ostrowski word `cxstmtOstWord a A v` is
  `cxostDrop (cxostSeg A (d(v)) 0 (v+1))`.
* `cxost_high_seg`: the high-first machine ignoring leading zeros (`creadHigh`, `c:frames`)
  returns, on any padded digit word, the output of the original reading convention on the
  canonical word.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Automata GelfondSarnak.Pisot

variable {A : ℕ}

/-- The high-first word `D(n+m−1) ⋯ D(n)` of the digit function `D` on `[n, n+m)`. -/
def cxostSeg (A : ℕ) (D : ℕ → ℕ) (n : ℕ) : ℕ → List (Fin (A + 1))
  | 0 => []
  | m + 1 => digitLetter A (D (n + m)) :: cxostSeg A D n m

theorem cxostSeg_length (D : ℕ → ℕ) (n : ℕ) : ∀ m, (cxostSeg A D n m).length = m
  | 0 => rfl
  | m + 1 => by rw [cxostSeg, List.length_cons, cxostSeg_length D n m]

theorem cxostSeg_add (D : ℕ → ℕ) (n m : ℕ) :
    ∀ k, cxostSeg A D n (m + k) = cxostSeg A D (n + m) k ++ cxostSeg A D n m
  | 0 => rfl
  | k + 1 => by
    rw [← add_assoc, cxostSeg, cxostSeg_add D n m k, cxostSeg, List.cons_append,
      show n + (m + k) = n + m + k by ring]

theorem cxostSeg_congr {D D' : ℕ → ℕ} {n n' : ℕ} :
    ∀ {m}, (∀ r < m, D (n + r) = D' (n' + r)) → cxostSeg A D n m = cxostSeg A D' n' m
  | 0, _ => rfl
  | m + 1, h => by
    rw [cxostSeg, cxostSeg, h m (by omega), cxostSeg_congr fun r hr => h r (by omega)]

theorem cxostSeg_zero {D : ℕ → ℕ} {n : ℕ} :
    ∀ {m}, (∀ r < m, D (n + r) = 0) → cxostSeg A D n m = List.replicate m 0
  | 0, _ => rfl
  | m + 1, h => by
    rw [cxostSeg, h m (by omega), cxostSeg_zero fun r hr => h r (by omega),
      List.replicate_succ]
    rfl

/-- Deletion of leading (high) zeros. -/
def cxostDrop (w : List (Fin (A + 1))) : List (Fin (A + 1)) :=
  w.dropWhile fun d => decide (d = 0)

theorem cxostDrop_replicate_append (w : List (Fin (A + 1))) :
    ∀ k, cxostDrop (List.replicate k 0 ++ w) = cxostDrop w
  | 0 => rfl
  | k + 1 => by
    rw [List.replicate_succ, List.cons_append]
    unfold cxostDrop
    rw [List.dropWhile_cons_of_pos (by simp)]
    exact cxostDrop_replicate_append w k

/-- The canonical word of a digit function supported below `H₀` read at a height `H ≥ H₀`. -/
theorem cxostDrop_seg_stable {D : ℕ → ℕ} {H₀ H : ℕ} (hs : ∀ j, H₀ ≤ j → D j = 0)
    (hH : H₀ ≤ H) : cxostDrop (cxostSeg A D 0 H) = cxostDrop (cxostSeg A D 0 H₀) := by
  obtain ⟨k, rfl⟩ : ∃ k, H = H₀ + k := ⟨H - H₀, by omega⟩
  rw [cxostSeg_add, cxostSeg_zero (fun r _ => hs _ (by omega)), cxostDrop_replicate_append]

theorem cxostDrop_seg_eq {D : ℕ → ℕ} {H₀ H H' : ℕ} (hs : ∀ j, H₀ ≤ j → D j = 0)
    (hH : H₀ ≤ H) (hH' : H₀ ≤ H') :
    cxostDrop (cxostSeg A D 0 H) = cxostDrop (cxostSeg A D 0 H') := by
  rw [cxostDrop_seg_stable hs hH, cxostDrop_seg_stable hs hH']

theorem cxostDrop_noLead : ∀ w : List (Fin (A + 1)), CReadNoLeadZero (cxostDrop w)
  | [] => fun d hd => by simp [cxostDrop] at hd
  | e :: w => by
    by_cases he : e = 0
    · unfold cxostDrop
      rw [List.dropWhile_cons_of_pos (by simp [he])]
      exact cxostDrop_noLead w
    · unfold cxostDrop
      rw [List.dropWhile_cons_of_neg (by simp [he])]
      intro d hd
      simp only [List.head?_cons, Option.some.injEq] at hd
      rw [← hd]; exact he

/-- The added initial state of `creadSkip` ignores leading zeros. -/
theorem cxost_skip_drop {T : Type} (B : Automaton (A + 1) T) :
    ∀ w : List (Fin (A + 1)), (creadSkip B).run w none = (creadSkip B).run (cxostDrop w) none
  | [] => rfl
  | e :: w => by
    by_cases he : e = 0
    · unfold cxostDrop
      rw [List.dropWhile_cons_of_pos (by simp [he]), Automaton.run_cons]
      have : (creadSkip B).step e none = none := by simp [creadSkip, he]
      rw [this]
      exact cxost_skip_drop B w
    · unfold cxostDrop
      rw [List.dropWhile_cons_of_neg (by simp [he])]

theorem cxost_foldl_run {S : Type} (M : Automaton (A + 1) S) :
    ∀ (w : List (Fin (A + 1))) (s : S), w.foldl (fun s e => M.step e s) s = M.run w s
  | [], _ => rfl
  | e :: w, s => cxost_foldl_run M w (M.step e s)

/-- The reading `cxstmtRead` is the run of the oriented word. -/
theorem cxost_read_run {S : Type} (δ : Fin (A + 1) → S → S) (s₀ : S) (dir : CReadDir)
    (w : List (Fin (A + 1))) :
    cxstmtRead δ s₀ dir w = (⟨s₀, δ⟩ : Automaton (A + 1) S).run (creadOriented dir w) s₀ := by
  cases dir with
  | highFirst =>
    exact cxost_foldl_run (⟨s₀, δ⟩ : Automaton (A + 1) S) w s₀
  | lowFirst =>
    change w.foldr δ s₀ = (⟨s₀, δ⟩ : Automaton (A + 1) S).run w.reverse s₀
    induction w with
    | nil => rfl
    | cons e w ih =>
      rw [List.foldr_cons, ih, List.reverse_cons, Automaton.run_append]
      rfl

theorem cxost_creadOutput {S : Type} (δ : Fin (A + 1) → S → S) (s₀ : S) (dir : CReadDir)
    (o : S → ℂ) (w : List (Fin (A + 1))) :
    creadOutput (⟨s₀, δ⟩ : Automaton (A + 1) S) o dir none w = o (cxstmtRead δ s₀ dir w) := by
  unfold creadOutput
  by_cases hw : w = []
  · subst hw
    cases dir <;> rfl
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hw), cxost_read_run]

/-- Paper: c:frames. The high-first machine ignoring leading zeros returns, on the digit word
of a digit function supported below `H₀` at any height `H ≥ H₀`, the output of the original
reading convention on the canonical word. -/
theorem cxost_high_seg {S : Type} (δ : Fin (A + 1) → S → S) (s₀ : S) (dir : CReadDir)
    (o : S → ℂ) {D : ℕ → ℕ} {H₀ H : ℕ} (hs : ∀ j, H₀ ≤ j → D j = 0) (hH : H₀ ≤ H) :
    creadHighOut (⟨s₀, δ⟩ : Automaton (A + 1) S) o none
        ((creadHigh (⟨s₀, δ⟩ : Automaton (A + 1) S) dir).run (cxostSeg A D 0 H) none) =
      o (cxstmtRead δ s₀ dir (cxostDrop (cxostSeg A D 0 H₀))) := by
  have h1 := cread_high_spec (⟨s₀, δ⟩ : Automaton (A + 1) S) o dir none
    (cxostDrop_noLead (cxostSeg A D 0 H₀)) 0
  rw [List.replicate_zero, List.nil_append] at h1
  unfold creadHigh at h1 ⊢
  rw [cxost_skip_drop, cxostDrop_seg_stable hs hH]
  change creadHighOut _ o none ((creadSkip _).run (cxostDrop (cxostSeg A D 0 H₀))
    (creadSkip (creadTrans (⟨s₀, δ⟩ : Automaton (A + 1) S) dir)).initial) = _
  rw [h1, cxost_creadOutput]

/-- The list form of the canonical word `cxstmtOstWord`. -/
theorem cxost_range_map (D : ℕ → ℕ) :
    ∀ v, (List.range (v + 1)).map (fun j => digitLetter A (D (v - j))) = cxostSeg A D 0 (v + 1)
  | 0 => by simp [cxostSeg]
  | v + 1 => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, cxostSeg]
    congr 1
    · simp
    · rw [← cxost_range_map D v]
      congr 1
      funext j
      simp only [Function.comp_apply, Nat.succ_eq_add_one]
      congr 2
      omega

/-- The canonical Ostrowski word `d_v(v) ⋯ d_0(v)` with leading zeros deleted. -/
theorem cxost_ostWord_eq (a : ℕ → ℕ) (A v : ℕ) :
    cxstmtOstWord a A v = cxostDrop (cxostSeg A (fun j => COst.digit a j v) 0 (v + 1)) := by
  unfold cxstmtOstWord cxostDrop
  rw [cxost_range_map (fun j => COst.digit a j v) v]

end GelfondSarnak.PisotNumeration
