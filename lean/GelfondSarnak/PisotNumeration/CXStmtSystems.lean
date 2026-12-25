import GelfondSarnak.PisotNumeration.CXStmtAddr
import GelfondSarnak.PisotNumeration.CRankStatement
import GelfondSarnak.PisotNumeration.CQuadStatement
import GelfondSarnak.PisotNumeration.COstDefs
import GelfondSarnak.Morphic.PairStatements

/-!
# The systems and their sequences

Paper, Main Theorem `master:C` (ii) (`sections/pisot.tex`): "Let `a(v)` be a fixed finite-state
output, read in either direction, on positive genuine Pisot digits, on the trace-rank systems
(eq:main-trace-ranks), on an eventually periodic Ostrowski system, or on a complete finite
quadratic-unit expansion. The finite-preperiod reading, with the entry state as a terminal
symbol, has the same conclusion. High zero padding is suppressed, and a value at zero may be
prescribed. [...] The same conclusions hold for morphic words whose reachable output lengths
have an exact eventual trace expression in one Pisot number."

An automaton on an alphabet `α` is a finite state set `S`, an initial state `s₀`, transitions
`δ : α → S → S` and a direction (`cxstmtRead`); the value at zero is prescribed by
`cxstmtPrescribe`. For each system this file defines the sequence and a predicate
`CXStmtIs… a` ("`a` is a sequence of this system"), with the norm `N` of the base where
master:C (iii) needs it.

* Positive genuine digits (case 1 of `c:finite-state-orbit`): `CXStmtIsDigits a N`, the sequences
  `creadSeq β c A o dir z`.
* Regular trace-address systems (case 3): `CXStmtIsAddr a N` (`CXStmtAdrHyp`, `CXStmtAddr.lean`).
* Trace-rank systems (case 2, eq:main-trace-ranks, c:rank-trace): `cxstmtRankWord β m v` is the
  digit word of the rank object `crankObjOf β m v` with leading zeros deleted;
  `cxstmtRankSeq` reads it and sees the terminal cap and the copy ("with its terminal cap and
  copy available to the automaton"). `CXStmtIsRank a N`.
* Eventually periodic Ostrowski systems (c:ostrowski-automata): `cxstmtOstWord a A v`, the
  canonical Ostrowski word `d_v(v) ⋯ d_0(v)` with leading zeros deleted, on the alphabet
  `{0, …, A}` (`a_i ≤ A`); `CXStmtEventuallyPeriodic a`; `CXStmtIsOst a`. The base of the
  reduction is a quadratic unit, so `N = 1` in master:C (iii).
* Full words (c:full-automata): `cxstmtFullWord β v` is the genuine positive word, the radix
  letter `none`, and the negative digits `e_{−1}, …, e_{−j(v)}` through the entry depth
  `j(v) = ccharEntryIndex β v` (Lemma `c:preperiod-entry`; the digit at the entry depth is
  included). `cxstmtPreSeq` sees the entry state `C(v) = ccharEntryState β v` as a terminal
  symbol; `CXStmtIsPre a` for every nonintegral Pisot `β`.
* Complete finite quadratic-unit expansions (c:quadratic-finiteness, c:full-automata,
  "Quadratic units"): `cxstmtQuadSeq q` reads `cxstmtFullWord q.β v`; the expansion is finite,
  so the entry state is `0` and the word is the complete expansion. `CXStmtIsQuad a`; `N = 1`.
* Morphic words (c:pisot-morphic): `cxstmtMorReachable P b` (letters occurring in some
  `σ^k(a_*)`), `CXStmtMorTrace P β` (exact eventual traces `|πσ^i(b)| = Tr(c_b β^i)` on the
  reachable letters), `CXStmtIsMorphic a N` (`a = P.word`), and `CXStmtIsMorphicPrim a N` with
  a primitive substitution (for the prime limits of c:pisot-morphic).

## Decisions (documented)

* The morphic clause is stated for one *nonintegral* Pisot number, as in Corollary
  `c:pisot-morphic` (the main text says "one Pisot number"; the integral case gives automatic
  sequences, Theorem B, and is not part of this statement).
* The exact trace expression is required only on the reachable letters (the main-text wording),
  not on all letters as in `Morphic.MorphicPresentation.LengthRelation`.
* All inputs are nonnegative, so no sign letter occurs in the full words.

This file contains only definitions.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata

/-! ### Positive genuine digits and trace addresses -/

/-- Paper: master:C (ii), positive genuine Pisot digits (case 1 of c:finite-state-orbit): `a`
is a finite-state output on the genuine greedy digits of `v/c`, `β` a nonintegral Pisot number
with `N = N_β`, `c ∈ ℚ(β)_{>0}`. -/
def CXStmtIsDigits (a : ℕ → ℂ) (N : ℕ) : Prop :=
  ∃ β : ℝ, IsPisot β ∧ (∀ m : ℤ, β ≠ m) ∧ N = cfprmNβ β ∧ ∃ c : Fld β, 0 < (c : ℝ) ∧
  ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (A : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ)
    (dir : CReadDir) (z : Option ℂ), a = creadSeq β (c : ℝ) A o dir z

/-- Paper: c:finite-state-orbit, case 3: `a` is a finite-state output on the addresses of a
regular trace-address system in a nonintegral Pisot base `β` (`N = N_β`), with a prescribed
value at zero. -/
def CXStmtIsAddr (a : ℕ → ℂ) (N : ℕ) : Prop :=
  ∃ β : ℝ, IsPisot β ∧ (∀ m : ℤ, β ≠ m) ∧ N = cfprmNβ β ∧
  ∃ (L : Type) (A : AddressSystem L) (S : Type) (_ : Fintype S) (_ : DecidableEq S) (s₀ : S)
    (δ : A.E → S → S) (dir : CReadDir) (out : S → A.V → ℤ → ℂ) (a' : ℕ → ℂ) (z : Option ℂ),
    CXStmtAdrHyp β A s₀ δ dir out a' ∧ a = cxstmtPrescribe a' z

/-! ### Trace-rank systems -/

/-- The digit word of the rank object of `v`, as letters, with leading zeros deleted. -/
def cxstmtRankWord (β : ℝ) (m : ℝ → ℕ) (v : ℕ) : List (Fin (⌊β⌋₊ + 1)) :=
  ((crankObjOf β m v).1.map (digitLetter ⌊β⌋₊)).dropWhile fun d => decide (d = 0)

/-- Paper: c:finite-state-orbit, case 2: the output of an automaton reading the rank digits
of `v` in either direction (leading zeros deleted), with the terminal cap and the copy of the
rank object available to the output. -/
def cxstmtRankSeq (β : ℝ) (m : ℝ → ℕ) {S : Type} (δ : Fin (⌊β⌋₊ + 1) → S → S) (s₀ : S)
    (dir : CReadDir) (o : S → ℝ → ℕ → ℂ) (v : ℕ) : ℂ :=
  o (cxstmtRead δ s₀ dir (cxstmtRankWord β m v)) (crankObjOf β m v).2.1 (crankObjOf β m v).2.2

/-- Paper: master:C (ii), the trace-rank systems eq:main-trace-ranks (c:ranks, c:rank-trace):
`β` a nonintegral Pisot number (`N = N_β`), positive multiplicities at the reachable caps,
`G_i = Tr(cβ^i)` for `i ≥ i₀` with `c ∈ ℚ(β)_{>0}`, and `a` a finite-state output on the rank
objects with a prescribed value at zero. -/
def CXStmtIsRank (a : ℕ → ℂ) (N : ℕ) : Prop :=
  ∃ (β : ℝ) (hβ : IsPisot β), (∀ n : ℤ, (n : ℝ) ≠ β) ∧ N = cfprmNβ β ∧
  ∃ m : ℝ → ℕ, (∀ y ∈ caps β, 0 < m y) ∧ ∃ c : Fld β, 0 < (c : ℝ) ∧
    @CRankTrace β ⟨hβ.1⟩ m c ∧
  ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (δ : Fin (⌊β⌋₊ + 1) → S → S) (s₀ : S)
    (dir : CReadDir) (o : S → ℝ → ℕ → ℂ) (z : Option ℂ),
    a = cxstmtPrescribe (cxstmtRankSeq β m δ s₀ dir o) z

/-! ### Eventually periodic Ostrowski systems -/

/-- The partial quotients `a_i` (`i ≥ 1`) are eventually periodic. -/
def CXStmtEventuallyPeriodic (a : ℕ → ℕ) : Prop :=
  ∃ p N : ℕ, 1 ≤ p ∧ ∀ i, N ≤ i → a (i + p) = a i

/-- The canonical Ostrowski word `d_v(v) ⋯ d_0(v)` of `v` (high first), as letters of
`{0, …, A}`, with leading zeros deleted. -/
def cxstmtOstWord (a : ℕ → ℕ) (A v : ℕ) : List (Fin (A + 1)) :=
  ((List.range (v + 1)).map fun j => digitLetter A (COst.digit a (v - j) v)).dropWhile
    fun d => decide (d = 0)

/-- Paper: c:ostrowski-automata: the output of an automaton reading the canonical Ostrowski
word of `v` in either direction. -/
def cxstmtOstSeq (a : ℕ → ℕ) (A : ℕ) {S : Type} (δ : Fin (A + 1) → S → S) (s₀ : S)
    (dir : CReadDir) (o : S → ℂ) (v : ℕ) : ℂ :=
  o (cxstmtRead δ s₀ dir (cxstmtOstWord a A v))

/-- Paper: master:C (ii), an eventually periodic Ostrowski system: `α = [0; a_1, a_2, …]` with
`1 ≤ a_i ≤ A` eventually periodic, and `a` a finite-state output on the canonical Ostrowski
words with a prescribed value at zero. -/
def CXStmtIsOst (u : ℕ → ℂ) : Prop :=
  ∃ (a : ℕ → ℕ) (A : ℕ), COst.Bounded a A ∧ CXStmtEventuallyPeriodic a ∧
  ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (δ : Fin (A + 1) → S → S) (s₀ : S)
    (dir : CReadDir) (o : S → ℂ) (z : Option ℂ),
    u = cxstmtPrescribe (cxstmtOstSeq a A δ s₀ dir o) z

/-! ### Full words: preperiod readings and complete quadratic-unit expansions -/

/-- Paper: c:full-automata. The full word of `v` through the entry depth: the genuine positive
digits (high first), the radix letter `none`, and the negative digits `e_{−1}, …, e_{−j(v)}`. -/
def cxstmtFullWord (β : ℝ) (v : ℕ) : List (Option (Fin (⌊β⌋₊ + 1))) :=
  (creadWord β (v : ℝ)).map (fun d => some (digitLetter ⌊β⌋₊ d)) ++
    none :: (List.range (ccharEntryIndex β (v : ℝ))).map
      fun i => some (digitLetter ⌊β⌋₊ (ccharNegDigit β (v : ℝ) i))

/-- Paper: c:full-automata: the output of an automaton reading the full word of `v` in either
direction, with the entry state `C(v)` as a terminal symbol. -/
def cxstmtPreSeq (β : ℝ) {S : Type} (δ : Option (Fin (⌊β⌋₊ + 1)) → S → S) (s₀ : S)
    (dir : CReadDir) (o : S → ℝ → ℂ) (v : ℕ) : ℂ :=
  o (cxstmtRead δ s₀ dir (cxstmtFullWord β v)) (ccharEntryState β (v : ℝ))

/-- Paper: master:C (ii), the finite-preperiod readings with the entry state as a terminal
symbol (c:full-automata), for any nonintegral Pisot number `β`, with a prescribed value at
zero. -/
def CXStmtIsPre (a : ℕ → ℂ) : Prop :=
  ∃ β : ℝ, IsPisot β ∧ (∀ m : ℤ, β ≠ m) ∧
  ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (δ : Option (Fin (⌊β⌋₊ + 1)) → S → S)
    (s₀ : S) (dir : CReadDir) (o : S → ℝ → ℂ) (z : Option ℂ),
    a = cxstmtPrescribe (cxstmtPreSeq β δ s₀ dir o) z

/-- Paper: c:full-automata ("Quadratic units"): the output of an automaton reading the
complete finite expansion of `v` in the quadratic unit `q.β` (positive word, radix, negative
word) in either direction. -/
def cxstmtQuadSeq (q : CQuadData) {S : Type} (δ : Option (Fin (⌊q.β⌋₊ + 1)) → S → S) (s₀ : S)
    (dir : CReadDir) (o : S → ℂ) (v : ℕ) : ℂ :=
  o (cxstmtRead δ s₀ dir (cxstmtFullWord q.β v))

/-- Paper: master:C (ii), a complete finite quadratic-unit expansion (c:quadratic-units,
c:quadratic-finiteness): a finite-state output on the complete expansions in a quadratic unit,
with a prescribed value at zero. -/
def CXStmtIsQuad (a : ℕ → ℂ) : Prop :=
  ∃ q : CQuadData, ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S)
    (δ : Option (Fin (⌊q.β⌋₊ + 1)) → S → S) (s₀ : S) (dir : CReadDir) (o : S → ℂ)
    (z : Option ℂ), a = cxstmtPrescribe (cxstmtQuadSeq q δ s₀ dir o) z

/-! ### Morphic words -/

/-- A letter is reachable: it occurs in some source iterate `σ^k(a_*)`. -/
def cxstmtMorReachable (P : Morphic.MorphicPresentation) (b : P.Letter) : Prop :=
  ∃ k : ℕ, b ∈ P.iter k

/-- Paper: master:C (ii) ("reachable output lengths have an exact eventual trace expression
in one Pisot number") and c:pisot-morphic: `|πσ^i(b)| = Tr(c_b β^i)` for all `i ≥ i₀` and all
reachable letters `b`, with `c_b ∈ ℚ(β)`. -/
def CXStmtMorTrace (P : Morphic.MorphicPresentation) (β : ℝ) : Prop :=
  ∃ (i0 : ℕ) (c : P.Letter → Fld β), ∀ b, cxstmtMorReachable P b → ∀ i, i0 ≤ i →
    (((P.tile i b).length : ℤ) : ℚ) = Algebra.trace ℚ (Fld β) (c b * gen β ^ i)

/-- Paper: master:C (ii), last sentence, and c:pisot-morphic: `a` is the morphic word
`π σ^∞(a_*)` (possibly erasing, infinite output) of a presentation whose reachable output
lengths have exact eventual traces in one nonintegral Pisot number `β` (`N = N_β`). -/
def CXStmtIsMorphic (a : ℕ → ℂ) (N : ℕ) : Prop :=
  ∃ (P : Morphic.MorphicPresentation) (β : ℝ), IsPisot β ∧ (∀ n : ℤ, (n : ℝ) ≠ β) ∧
    N = cfprmNβ β ∧ CXStmtMorTrace P β ∧ a = P.word

/-- Paper: c:pisot-morphic, prime limits: as `CXStmtIsMorphic`, with a primitive
substitution. -/
def CXStmtIsMorphicPrim (a : ℕ → ℂ) (N : ℕ) : Prop :=
  ∃ (P : Morphic.MorphicPresentation) (β : ℝ), IsPisot β ∧ (∀ n : ℤ, (n : ℝ) ≠ β) ∧
    N = cfprmNβ β ∧ CXStmtMorTrace P β ∧ P.Primitive ∧ a = P.word

end GelfondSarnak.PisotNumeration
