import GelfondSarnak.PisotNumeration.CNegSAlg
import GelfondSarnak.PisotNumeration.CQuadRem
import GelfondSarnak.PisotNumeration.CReadDigits

/-!
# Full-preperiod readings and the statement of `c:full-shift-coding`

Paper, Appendix `pisot.tex`, Section `c:full-finite-state`, Lemma `c:full-shift-coding`
("Finite-state closure under fixed input shifts") and the reading convention of Theorem
`c:full-automata` ("On the genuine greedy word from its highest digit through the first periodic
entry, read a fixed deterministic finite automaton, in either direction. The digit alphabet may
include the sign of the index, a radix marker, and the entry state `C(v)`.").

## Objects

* `CXFscLetter β = Option (Fin (⌊β⌋₊ + 1))`: the full alphabet, digits `some d` and the radix
  marker `none`. The sign of the index is the side of the radix marker (a finite-state reading
  recovers it from the marker and conversely), so it needs no separate label.
* `cxfscWord β v`: the complete preperiodic word of `v` (Lemma `c:preperiod-entry`): the genuine
  nonnegative digits `e_{M(v)−1}(v), …, e_0(v)` (high first, no leading zero), the radix, and the
  negative digits `e_{−1}(v), …, e_{−j(v)}(v)` down to the first periodic entry; the entry state
  `C(v) = r_{−j(v)}(v)` is the remainder below the last letter. This is literally
  `cxstmtFullWord` (`CXFscBridge.lean`).
* `cxfscRead δ s₀ dir w`: the state of the machine `(δ, s₀)` after reading `w` high first
  (`foldl`) or low first (`foldr`); this is `cxstmtRead`
* `cxfscFullSeq β δ s₀ dir o v = o (state after the complete word of v) (C(v))`: the
  full-preperiod finite-state reading, with the entry state as a terminal symbol and
  an arbitrary output type.
* `CXFscIsFull β dir a`: `a` is such a reading with a finite state set, in the direction `dir`.

## Statements

* `CXFscLengthStatement`: `M(v) = log_β v + O(1)` and `j(v) = ν^{−1} log_β v + O(1)`.
* `CXFscShiftCodingStatement`: a fixed finite tuple of full-preperiod readings of `v + j_i`
  (each in its own direction) is a full-preperiod reading of `v`, in either direction.

Both are proved in `CXFscMain.lean` (`cxfsc_length_holds`, `cxfsc_shiftCoding_holds`).

## Reading conventions (pure automaton constructions, `c:full-automata`)

* `cxfsc_read_toHigh`: every reading direction is a high-first reading of the transformation
  machine ("Storing finite state transformations reverses readings");
* `cxfsc_high_toDir`: every high-first reading is a reading in any prescribed direction;
* `cxfsc_read_pi`: finite products of machines read componentwise;
* `cxfsc_word_split`: the high-first reading of the complete word factors through the positive
  word, the radix and the negative word (the split `T_+`, `T_−` of the proof of
  `c:full-automata`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

/-- The full alphabet of complete preperiodic words: digits `some d`, `d ≤ ⌊β⌋`, and the radix
marker `none`. -/
abbrev CXFscLetter (β : ℝ) : Type := Option (Fin (⌊β⌋₊ + 1))

/-- The state of the machine `(δ, s₀)` after reading the word `l` in the direction `dir`
(high first: `foldl`; low first: `foldr`). -/
def cxfscRead {α S : Type} (δ : α → S → S) (s₀ : S) : CReadDir → List α → S
  | .highFirst, l => l.foldl (fun s e => δ e s) s₀
  | .lowFirst, l => l.foldr δ s₀

/-- The digit letters of a digit list. -/
def cxfscLett (β : ℝ) (l : List ℕ) : List (CXFscLetter β) :=
  l.map fun d => some (digitLetter ⌊β⌋₊ d)

/-- Paper: c:preperiod-entry, c:full-automata. The complete preperiodic word of `v`: the
genuine nonnegative digits (high first, no leading zero), the radix marker, and the negative
digits `e_{−1}(v), …, e_{−j(v)}(v)` down to the first periodic entry. -/
def cxfscWord (β : ℝ) (v : ℕ) : List (CXFscLetter β) :=
  (creadWord β (v : ℝ)).map (fun d => some (digitLetter ⌊β⌋₊ d)) ++
    none :: (List.range (ccharEntryIndex β (v : ℝ))).map
      fun i => some (digitLetter ⌊β⌋₊ (ccharNegDigit β (v : ℝ) i))

/-- Paper: c:full-automata, c:full-shift-coding (the reading `CXFullSeq`). The output of a
machine `(δ, s₀)` on the full alphabet, read in the direction `dir` on the complete preperiodic
word of `v`, with the entry state `C(v)` as a terminal symbol of the output `o`. -/
def cxfscFullSeq (β : ℝ) {S X : Type} (δ : CXFscLetter β → S → S) (s₀ : S) (dir : CReadDir)
    (o : S → ℝ → X) (v : ℕ) : X :=
  o (cxfscRead δ s₀ dir (cxfscWord β v)) (ccharEntryState β (v : ℝ))

/-- Paper: c:full-automata. `a` is a full-preperiod finite-state output read in the
direction `dir`: a finite machine on the complete preperiodic word with the entry state as a
terminal symbol. -/
def CXFscIsFull (β : ℝ) (dir : CReadDir) {X : Type} (a : ℕ → X) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (δ : CXFscLetter β → S → S) (s₀ : S)
    (o : S → ℝ → X), a = cxfscFullSeq β δ s₀ dir o

/-- Paper: c:full-shift-coding, first display: `M(v) = log_β v + O(1)` (`M(v)` one plus the
highest nonzero index, `topPlace`) and `j(v) = ν^{−1} log_β v + O(1)` for every nonintegral
Pisot number. -/
def CXFscLengthStatement : Prop :=
  ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
    ∃ C : ℝ, ∀ v : ℕ, 1 ≤ v →
      |(topPlace β (v : ℝ) : ℝ) - Real.logb β v| ≤ C ∧
        |(ccharEntryIndex β (v : ℝ) : ℝ) - Real.logb β v / csampNu β| ≤ C

/-- Paper: c:full-shift-coding (coding part): for a nonintegral Pisot number, a fixed finite
tuple of full-preperiod finite-state outputs `a_i`, each read in its own direction, evaluated at
`v + j_i` for fixed nonnegative integers `j_i`, is one full-preperiod finite-state output on the
complete word of `v`, in either direction. -/
def CXFscShiftCodingStatement : Prop :=
  ∀ (β : ℝ), IsPisot β → (∀ m : ℤ, β ≠ m) →
    ∀ (ι X : Type) [Fintype ι] (a : ι → ℕ → X) (dir₀ : ι → CReadDir),
      (∀ i, CXFscIsFull β (dir₀ i) (a i)) →
      ∀ (j : ι → ℕ) (dir : CReadDir), CXFscIsFull β dir (fun v i => a i (v + j i))

/-! ### Reading conventions -/

section Read

variable {α S : Type}

theorem cxfsc_foldl_comp (δ : α → S → S) (w : List α) (T : S → S) :
    w.foldl (fun (T : S → S) e => δ e ∘ T) T = w.foldl (fun s e => δ e s) ∘ T := by
  induction w generalizing T with
  | nil => rfl
  | cons e w ih =>
    simp only [List.foldl_cons]
    rw [ih]
    funext s
    rfl

theorem cxfsc_foldl_rcomp (δ : α → S → S) (w : List α) (T : S → S) :
    w.foldl (fun (T : S → S) e => T ∘ δ e) T = T ∘ fun s => w.foldr δ s := by
  induction w generalizing T with
  | nil => rfl
  | cons e w ih =>
    simp only [List.foldl_cons, List.foldr_cons]
    rw [ih]
    funext s
    rfl

theorem cxfsc_foldr_rcomp (δ : α → S → S) (w : List α) :
    w.foldr (fun e (T : S → S) => T ∘ δ e) id = fun s => w.foldl (fun s e => δ e s) s := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    simp only [List.foldr_cons, List.foldl_cons]
    rw [ih]
    rfl

/-- Paper, c:full-automata ("Storing finite state transformations reverses readings"): a
reading in either direction is the evaluation of a high-first reading of the transformation
machine on `S → S`. -/
theorem cxfsc_read_toHigh (δ : α → S → S) (s₀ : S) (dir : CReadDir) :
    ∃ δ' : α → (S → S) → (S → S), ∀ w : List α,
      cxfscRead δ s₀ dir w = (w.foldl (fun T e => δ' e T) id) s₀ := by
  cases dir with
  | highFirst =>
    refine ⟨fun e T => δ e ∘ T, fun w => ?_⟩
    rw [cxfsc_foldl_comp]
    rfl
  | lowFirst =>
    refine ⟨fun e T => T ∘ δ e, fun w => ?_⟩
    rw [cxfsc_foldl_rcomp]
    rfl

/-- A high-first reading is a reading in any prescribed direction (of the transformation
machine when the direction is low first). -/
theorem cxfsc_high_toDir (δ : α → S → S) (s₀ : S) (dir : CReadDir) :
    ∃ (δ' : α → (S → S) → (S → S)) (T₀ : S → S), ∀ w : List α,
      cxfscRead δ' T₀ dir w s₀ = w.foldl (fun s e => δ e s) s₀ := by
  cases dir with
  | highFirst =>
    refine ⟨fun e T => δ e ∘ T, id, fun w => ?_⟩
    change (w.foldl (fun (T : S → S) e => δ e ∘ T) id) s₀ = _
    rw [cxfsc_foldl_comp]
    rfl
  | lowFirst =>
    refine ⟨fun e T => T ∘ δ e, id, fun w => ?_⟩
    change (w.foldr (fun e (T : S → S) => T ∘ δ e) id) s₀ = _
    rw [cxfsc_foldr_rcomp]

/-- Finite products of machines read componentwise. -/
theorem cxfsc_read_pi {ι : Type} {T : ι → Type} (δ : ∀ i, α → T i → T i) (t₀ : ∀ i, T i)
    (dir : CReadDir) (w : List α) :
    cxfscRead (fun e (t : ∀ i, T i) i => δ i e (t i)) t₀ dir w =
      fun i => cxfscRead (δ i) (t₀ i) dir w := by
  cases dir with
  | highFirst =>
    change w.foldl _ t₀ = fun i => w.foldl _ (t₀ i)
    induction w generalizing t₀ with
    | nil => rfl
    | cons e w ih => exact ih _
  | lowFirst =>
    change w.foldr _ t₀ = fun i => w.foldr _ (t₀ i)
    induction w with
    | nil => rfl
    | cons e w ih =>
      simp only [List.foldr_cons]
      rw [ih]

end Read

/-- Paper, proof of c:full-automata ("Split the negative and nonnegative letters into
machines"): the high-first reading of the complete word is the negative reading after the radix
step after the positive reading. -/
theorem cxfsc_word_split (β : ℝ) {S : Type} (δ : CXFscLetter β → S → S) (s₀ : S) (v : ℕ) :
    cxfscRead δ s₀ .highFirst (cxfscWord β v) =
      ((List.range (ccharEntryIndex β (v : ℝ))).map
          fun i => some (digitLetter ⌊β⌋₊ (ccharNegDigit β (v : ℝ) i))).foldl
        (fun s e => δ e s)
        (δ none (((creadWord β (v : ℝ)).map (fun d => some (digitLetter ⌊β⌋₊ d))).foldl
          (fun s e => δ e s) s₀)) := by
  simp only [cxfscRead, cxfscWord, List.foldl_append, List.foldl_cons]

end GelfondSarnak.PisotNumeration
