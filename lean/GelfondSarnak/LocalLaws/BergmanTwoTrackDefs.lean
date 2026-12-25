import GelfondSarnak.LocalLaws.BergmanStatements

/-!
# Synchronous two-track readings of the Bergman expansion (reading B)

Paper, Theorem `cllt:bg`, last paragraph: "The same holds for any finite-state reading of the
two finite halves with high zero padding suppressed", and its proof in `cllt:bgtrans`: "Any
finite-state test on the pair of padded halves may now be included in the graph, by storing its
states or transition maps, including the effects of deleting initial zeros separately."

`BergmanOrbitStatement` (reading A, `BgFullReading`) covers deterministic readings of the
complete expansion word. This file states the synchronous two-track reading (reading B):

* `bgPairWordH v H`: the pairs `(d_i(v), d_{−i}(v))` (as `Bool`) for `i = H, H − 1, …, 1`;
* `bgTwoTrackWord v`: the pair of halves padded to a common length, with the common high zero
  pairs suppressed (computed at `H = 2v + 8`, beyond the support of the expansion);
* `bgTwoTrackSeq`: the output of a deterministic automaton reading `bgTwoTrackWord v` in either
  direction, with the central digit `d₀(v)` available at the start (`s₀ : Bool → S`) and at the end
  (`o : S → Bool → ℂ`);
* `BgTwoTrackReading a`: `a` is such an output, with a prescribed value at zero;
* `BgTwoTrackStatement`: every such `a` has the conclusions of `c:finite-state-orbit` on the
  one-sided orbit closure and on the two-sided language system with its continuous factors;
* `bgSeqWord v`, `BgSequentialReading`, `BgSequentialStatement`: the example of the paper ("a
  reading of the positive half followed by the central digit and the negative half in reverse
  order"), the word `w₊ · d₀ · reverse(w₋)` read sequentially in either direction, with the high
  zeros of each half suppressed separately;
* `BergmanOrbitBStatement`: readings A and B and the sequential readings together.

The sequential readings are two-track readings (proof: flags and transition maps, as in the
paper).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration

/-- The pairs `(d_i(v), d_{−i}(v))` for `i = H, H − 1, …, 1` (high first). -/
def bgPairWordH (v H : ℕ) : List (Bool × Bool) := List.zip (bgPWord v H) (bgRWord v H)

/-- Paper: `cllt:bg`, last paragraph: the two finite halves of the Bergman expansion of `v`,
padded to a common length, as a word of pairs `(d_i, d_{−i})`, `i` decreasing, with the common
high zero padding suppressed. -/
def bgTwoTrackWord (v : ℕ) : List (Bool × Bool) :=
  (bgPairWordH v (2 * v + 8)).dropWhile fun c => decide (c = (false, false))

/-- The central digit `d₀(v)` as a `Bool`. -/
def bgCentral (v : ℕ) : Bool := decide (bgDigit v 0 = 1)

/-- Paper: `cllt:bg`, last paragraph: the output of a deterministic automaton reading the
two-track word in direction `dir`, with the central digit available at the start and at the
end. -/
def bgTwoTrackSeq {S : Type} (δ : Bool × Bool → S → S) (s₀ : Bool → S) (dir : CReadDir)
    (o : S → Bool → ℂ) (v : ℕ) : ℂ :=
  o (cxstmtRead δ (s₀ (bgCentral v)) dir (bgTwoTrackWord v)) (bgCentral v)

/-- Paper: `cllt:bg`, last paragraph ("any finite-state reading of the two finite halves with
high zero padding suppressed"; proof: "any finite-state test on the pair of padded halves"): a
synchronous two-track reading, with a prescribed value at zero. -/
def BgTwoTrackReading (a : ℕ → ℂ) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (δ : Bool × Bool → S → S) (s₀ : Bool → S)
    (dir : CReadDir) (o : S → Bool → ℂ) (z : Option ℂ),
    a = cxstmtPrescribe (bgTwoTrackSeq δ s₀ dir o) z

/-- Paper: `cllt:bg`, last paragraph, reading B: every synchronous two-track reading has the
fixed-cylinder power bounds and the qualitative orthogonality of `c:finite-state-orbit`, on the
one-sided orbit closure and on the two-sided language system with its continuous factors. -/
def BgTwoTrackStatement : Prop :=
  ∀ a : ℕ → ℂ, BgTwoTrackReading a → CXStmtPartTwoConcl a ∧ CXStmtTwoSidedConcl a

/-! ## The sequential reading of the example of the paper -/

/-- The positive half `d_h ⋯ d_1` of the Bergman expansion of `v` (high first), with its high
zeros suppressed. -/
def bgPosHalf (v : ℕ) : List Bool := (bgPWord v (2 * v + 8)).dropWhile fun b => !b

/-- The negative half `d_{−K} ⋯ d_{−1}` of the Bergman expansion of `v` (deepest first, the order
of the transducer track `r_H ⋯ r_1`), with its high zero padding suppressed. -/
def bgNegHalf (v : ℕ) : List Bool := (bgRWord v (2 * v + 8)).dropWhile fun b => !b

/-- Paper: `cllt:bgtrans` ("a reading of the positive half followed by the central digit and
the negative half in reverse order"): the word `w₊ · d₀ · reverse(w₋)`, i.e.
`d_h ⋯ d_1 d_0 d_{−1} ⋯ d_{−K}`, each letter tagged with its part (`0` positive half, `1` central
digit, `2` negative half). -/
def bgSeqWord (v : ℕ) : List (Fin 3 × Bool) :=
  (bgPosHalf v).map (fun b => ((0 : Fin 3), b)) ++ [((1 : Fin 3), bgCentral v)] ++
    (bgNegHalf v).reverse.map fun b => ((2 : Fin 3), b)

/-- Paper: `cllt:bg`, last paragraph, sequential reading: the output of a deterministic
automaton reading `w₊ · d₀ · reverse(w₋)` in either direction, with the high zeros of each half
suppressed separately, with a prescribed value at zero. -/
def BgSequentialReading (a : ℕ → ℂ) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (δ : Fin 3 × Bool → S → S) (s₀ : S)
    (dir : CReadDir) (o : S → ℂ) (z : Option ℂ),
    a = cxstmtPrescribe (fun v => o (cxstmtRead δ s₀ dir (bgSeqWord v))) z

/-- Paper: `cllt:bg`, last paragraph, for the sequential readings. -/
def BgSequentialStatement : Prop :=
  ∀ a : ℕ → ℂ, BgSequentialReading a → CXStmtPartTwoConcl a ∧ CXStmtTwoSidedConcl a

/-- Paper: `cllt:bg`, last paragraph: reading A (complete expansion word), reading B
(synchronous two-track readings) and the sequential readings of the example. -/
def BergmanOrbitBStatement : Prop :=
  BergmanOrbitStatement ∧ BgTwoTrackStatement ∧ BgSequentialStatement

end GelfondSarnak.LocalLaws
