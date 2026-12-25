import GelfondSarnak.PisotNumeration.CQuadStatement
import GelfondSarnak.PisotNumeration.CQuadRem
import GelfondSarnak.PisotNumeration.CXStmtMaster
import GelfondSarnak.LocalLaws.FibStatements
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Data.Nat.Fib.Zeckendorf
import Mathlib.Data.Int.Fib.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Definitions for the complete Bergman digit sum

Paper, Appendix `pisot-laws.tex`, Sections `cllt:bergman-statement` to
`cllt:bgcentral`. This file contains the definitions used in the statements of
`BergmanStatements.lean`. All names carry the prefix `bg`/`Bg`/`bergman` (the
namespace `GelfondSarnak.LocalLaws` is shared with the other laws).

## Contents

* §1 The golden ratio as quadratic-unit data (`bgQuad`), the greedy digits `bgDigit v i`
  (`d₀ = e₀`, `p_i = e_i`, `r_i = e_{−i}`), the digit sum `bergmanSum` (`S_φ`, zero at negative
  arguments; this is `cquadS φ` of `c:quadratic-character`), the samples, `L₀ = s log_φ X`,
  the constants `μ_* = 1 − √5/5`, `v_* = 1/2 − 7√5/50` (Section `cllt:bgmodel`).
* §2 The finite transducer with two carries (Section `cllt:bgtrans`): states
  `(t, i₀, j₀, k₀, a, b, c, d)`, the update with the carry bounds, the terminal condition
  (cllt:terminal), runs, accepting paths, the padded Zeckendorf input, the trimmed state list
  `bgDList` (46 states, lexicographic order of the paper), word-matrix entries.
* §3 The synchronizing word modulo five (Section `cllt:bgmark`): the sheet `ev X`, the sheet
  recurrence, marked cuts, the marked states, compatible segments, the four short words.
* §4 The primitive pair graph and the stationary chain (Section `cllt:bgmodel`): the 19 even
  states, the 46 pair edges (with both triples), the Perron vector, the stationary row, the
  laws of the centred pair-cost sum `Z_m^*`, the binary golden chain.
* §5 The central comparison (Section `cllt:bgcentral`): `w = ⌈(log L)^7⌉`, the central pairs,
  the sample moments of `Z`.
* §6 Circle digits (Lemma `cllt:fibonacci-cells`): `bgCircleDigit` is the circle digit
  `fibCircDigit`, and the bottom-window products.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration GelfondSarnak.Targets Real MeasureTheory

/-! ## §1 Golden digits, the Bergman sum and the samples -/

/-- Paper: `cllt:bergman-statement`. The golden ratio `φ = (1+√5)/2` as data of Section
`c:quadratic-units` (`β² − aβ + σ = 0` with `a = 1`, `σ = −1`). -/
def bgQuad : CQuadData where
  β := goldenRatio
  a := 1
  σ := -1
  hσ := Or.inr rfl
  root := by
    have h := Real.goldenRatio_sq
    push_cast
    linarith
  one_lt := Real.one_lt_goldenRatio

/-- Paper: `cllt:bergman-statement`. The greedy golden digit `e_i(v)` of `v ≥ 0` at the place
`i ∈ ℤ` (`cqDig`): in the notation of the paper `d₀ = e₀(v)`, `p_i = e_i(v)` and
`r_i = e_{−i}(v)` for `i ≥ 1`, so that `v = d₀ + ∑_{i ≥ 1} (p_i φ^i + r_i φ^{−i})`. -/
def bgDigit (v : ℕ) (i : ℤ) : ℕ := cqDig goldenRatio v i

/-- Paper: `cllt:bergman-statement`. The complete Bergman digit sum `S_φ(v)`, the number of
ones in the finite greedy expansion of `v`, with `S_φ(0) = 0` and the value zero ("cost zero")
at negative arguments. This is the score `S` of Theorem `c:quadratic-character` for `β = φ`. -/
def bergmanSum (v : ℤ) : ℤ := cquadS goldenRatio v

/-- `S_φ(P(n))` for an integer-valued `P` (`intEval P n = ⌊P(n)⌋ = P(n)`). -/
def bgScore (P : Polynomial ℚ) (n : ℕ) : ℤ := bergmanSum (intEval P n)

/-- Paper: `cllt:bg`. The sample: the positive integers `n ≤ X` (`primes = false`) or the
primes `p ≤ X` (`primes = true`). -/
def bgSample (primes : Bool) (X : ℝ) : Finset ℕ :=
  if primes then (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime else Finset.Icc 1 ⌊X⌋₊

/-- Paper: `cllt:bg`. The sample size `B_X = ⌊X⌋` or `π(X)`. -/
def bgSampleSize (primes : Bool) (X : ℝ) : ℝ := ((bgSample primes X).card : ℝ)

/-- Paper: `cllt:bg`. `L₀ = s log_φ X`, `s = deg P`. -/
def bgL (P : Polynomial ℚ) (X : ℝ) : ℝ := (P.natDegree : ℝ) * Real.logb goldenRatio X

/-- The exponential sum `∑_n e(θ S_φ(P(n)))` over the sample. -/
def bgExpSum (P : Polynomial ℚ) (primes : Bool) (X θ : ℝ) : ℂ :=
  ∑ n ∈ bgSample primes X, eR (θ * (bgScore P n : ℝ))

/-- The number of sample points with `S_φ(P(n)) ≡ a (mod m)`. -/
def bgResidueCount (P : Polynomial ℚ) (primes : Bool) (X : ℝ) (m : ℕ) (a : ℤ) : ℝ :=
  (((bgSample primes X).filter fun n => bgScore P n ≡ a [ZMOD (m : ℤ)]).card : ℝ)

/-- The number of sample points with `S_φ(P(n)) = j`. -/
def bgValueCount (P : Polynomial ℚ) (primes : Bool) (X : ℝ) (j : ℤ) : ℝ :=
  (((bgSample primes X).filter fun n => bgScore P n = j).card : ℝ)

/-- Paper: `cllt:bgmodel`. `μ_* = ½(log λ)'(0) = 1 − √5/5`. -/
def bgMu : ℝ := 1 - √5 / 5

/-- Paper: `cllt:bgmodel`. `v_* = ½(log λ)''(0) = 1/2 − 7√5/50`. -/
def bgVar : ℝ := 1 / 2 - 7 * √5 / 50

/-- The Gaussian density `exp(−(j − μ_*L)²/(2v_*L))/√(2πv_*L)` of part (iii) of `cllt:bg`. -/
def bgGauss (L : ℝ) (j : ℤ) : ℝ :=
  Real.exp (-((j : ℝ) - bgMu * L) ^ 2 / (2 * bgVar * L)) / Real.sqrt (2 * Real.pi * bgVar * L)

/-- Paper: `cllt:bg`, last paragraph: the sequence `v ↦ S_φ(v) mod m`, with values
`0, …, m − 1` in `ℂ`. -/
def bgModSeq (m : ℕ) (v : ℕ) : ℂ := ((bergmanSum v % (m : ℤ) : ℤ) : ℂ)

/-- Paper: `cllt:bg`, last paragraph: "a finite-state reading of the two finite halves with
high zero padding suppressed": the output of a fixed deterministic automaton reading, in either
direction, the complete finite golden expansion of `v` (positive half with leading zeros
deleted, radix letter, negative half through its last nonzero digit, `cxstmtFullWord φ v`),
with an optional prescribed value at zero. This is the class `CXStmtIsQuad` of master:C (ii)
for the quadratic unit `φ`. -/
def BgFullReading (a : ℕ → ℂ) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S)
    (δ : Option (Fin (⌊bgQuad.β⌋₊ + 1)) → S → S) (s₀ : S) (dir : CReadDir) (o : S → ℂ)
    (z : Option ℂ), a = cxstmtPrescribe (cxstmtQuadSeq bgQuad δ s₀ dir o) z

/-! ## §2 The finite transducer with two carries (Section `cllt:bgtrans`) -/

/-- Paper: `cllt:bgtrans`. A state `(t, i₀, j₀, k₀, a, b, c, d)`: `t` is the parity of the
next position (`true` = odd), `(i₀, j₀, k₀)` is the previous triple `(z, p, r)`, and
`X = a + bφ`, `Y = c + dφ` are the two carries. -/
structure BgState where
  t : Bool
  i0 : Bool
  j0 : Bool
  k0 : Bool
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq, Repr

/-- The initial state: all coordinates zero. -/
def bgZero : BgState := ⟨false, false, false, false, 0, 0, 0, 0⟩

/-- A binary digit as an integer. -/
def bgBit (x : Bool) : ℤ := if x then 1 else 0

/-- Paper: `cllt:bgtrans`, the carry bounds `|a| ≤ 22`, `|b| ≤ 10`, `|20a + 32b| ≤ 240`,
`|20a − 12b| ≤ 200`. -/
def bgCarryBound (a b : ℤ) : Bool :=
  decide (|a| ≤ 22 ∧ |b| ≤ 10 ∧ |20 * a + 32 * b| ≤ 240 ∧ |20 * a - 12 * b| ≤ 200)

/-- Paper: `cllt:bgtrans`. Reading the triple `(z, p, r)`: with `e = (−1)^t r`,
`(X, Y) ↦ (φX + √5 p − z, φY + √5 e − z)`, in coordinates
`(b − p − z, a + b + 2p, d − e − z, c + d + 2e)`; consecutive ones on a track and states
outside the carry bounds are disallowed; the parity and the previous triple are updated. -/
def bgStep (s : BgState) (z p r : Bool) : Option BgState :=
  if (s.i0 && z) || (s.j0 && p) || (s.k0 && r) then none
  else
    let e : ℤ := if s.t then -bgBit r else bgBit r
    let a' := s.b - bgBit p - bgBit z
    let b' := s.a + s.b + 2 * bgBit p
    let c' := s.d - e - bgBit z
    let d' := s.c + s.d + 2 * e
    if bgCarryBound a' b' && bgCarryBound c' d' then some ⟨!s.t, z, p, r, a', b', c', d'⟩
    else none

/-- Paper: `cllt:bgtrans`, (cllt:terminal). The terminal condition with central digit `d₀`:
`t = i₀ = 0`, `d₀` compatible with `j₀, k₀`, and `φX − (φY)' + √5 d₀ = 0`, i.e.
`b − c − 2d − d₀ = a + b + c + d + 2d₀ = 0`. -/
def bgTerminal (s : BgState) (d0 : Bool) : Bool :=
  !s.t && !s.i0 && !(d0 && s.j0) && !(d0 && s.k0) &&
    decide (s.b - s.c - 2 * s.d - bgBit d0 = 0) &&
    decide (s.a + s.b + s.c + s.d + 2 * bgBit d0 = 0)

/-- Running the transducer on a word of triples `(z, p, r)`, read high to low. -/
def bgRun : BgState → List (Bool × Bool × Bool) → Option BgState
  | s, [] => some s
  | s, (z, p, r) :: w => (bgStep s z p r).bind fun s' => bgRun s' w

/-- The word of triples of an input track `zs` and output tracks `ps`, `rs`. -/
def bgTriples (zs ps rs : List Bool) : List (Bool × Bool × Bool) := List.zip zs (List.zip ps rs)

/-- Paper: `cllt:bgtrans`. An accepting path for the input word `zs = z_H ⋯ z_1` with output
tracks `ps = p_H ⋯ p_1`, `rs = r_H ⋯ r_1` and central digit `d₀`. -/
def BgAccepts (zs ps rs : List Bool) (d0 : Bool) : Prop :=
  ps.length = zs.length ∧ rs.length = zs.length ∧
    ∃ s, bgRun bgZero (bgTriples zs ps rs) = some s ∧ bgTerminal s d0 = true

/-- The edge cost `p + r` summed along output tracks, plus the terminal cost `d₀`. -/
def bgPathCost (ps rs : List Bool) (d0 : Bool) : ℕ :=
  ps.count true + rs.count true + (if d0 then 1 else 0)

/-- The Zeckendorf digit `z_i(n)` (`n = ∑_{i ≥ 2} z_i F_i`, Mathlib's `Nat.zeckendorf`). -/
def bgZeck (n i : ℕ) : Bool := decide (i ∈ Nat.zeckendorf n)

/-- Paper: `cllt:bgtrans`. The padded input word `z_H z_{H−1} ⋯ z_1` of `n` (`z_1 = 0`). -/
def bgZeckWord (n H : ℕ) : List Bool := (List.range H).map fun j => bgZeck n (H - j)

/-- The positive output track `p_H ⋯ p_1` of the Bergman expansion of `v`. -/
def bgPWord (v H : ℕ) : List Bool :=
  (List.range H).map fun j => decide (bgDigit v ((H - j : ℕ) : ℤ) = 1)

/-- The negative output track `r_H ⋯ r_1` of the Bergman expansion of `v`. -/
def bgRWord (v H : ℕ) : List Bool :=
  (List.range H).map fun j => decide (bgDigit v (-((H - j : ℕ) : ℤ)) = 1)

/-- Paper: `cllt:bgtrans`, `cllt:bgmark`. The trimmed state set `D` (states reachable from
zero and admitting a path to a terminal state), numbered lexicographically from zero as in the
paper (coordinate order `(t, i₀, j₀, k₀, a, b, c, d)`, `false < true`). -/
def bgDList : List BgState :=
  [⟨false, false, false, false, 0, -1, 0, -1⟩,
    ⟨false, false, false, false, 0, 0, 0, 0⟩,
    ⟨false, false, false, false, 1, -2, 1, -2⟩,
    ⟨false, false, false, false, 1, -1, 1, -1⟩,
    ⟨false, false, false, false, 2, -1, 2, -1⟩,
    ⟨false, false, false, true, -1, 0, 2, -1⟩,
    ⟨false, false, false, true, -1, 1, 2, 0⟩,
    ⟨false, false, false, true, 0, -1, 3, -2⟩,
    ⟨false, false, false, true, 0, 0, 3, -1⟩,
    ⟨false, false, true, false, -2, 1, 1, 0⟩,
    ⟨false, false, true, false, -1, 0, 2, -1⟩,
    ⟨false, false, true, false, -1, 1, 2, 0⟩,
    ⟨false, true, false, false, -1, 0, -1, 0⟩,
    ⟨false, true, false, false, 0, -1, 0, -1⟩,
    ⟨false, true, false, false, 0, 0, 0, 0⟩,
    ⟨false, true, false, true, -2, 0, 1, -1⟩,
    ⟨false, true, false, true, -2, 1, 1, 0⟩,
    ⟨false, true, false, true, -1, 0, 2, -1⟩,
    ⟨false, true, true, false, -3, 2, 0, 1⟩,
    ⟨false, true, true, false, -2, 1, 1, 0⟩,
    ⟨true, false, false, false, -1, 0, -1, 0⟩,
    ⟨true, false, false, false, -1, 1, -1, 1⟩,
    ⟨true, false, false, false, 0, -1, -1, 1⟩,
    ⟨true, false, false, false, 0, 0, -1, 2⟩,
    ⟨true, false, false, false, 0, 0, 0, 0⟩,
    ⟨true, false, false, false, 1, -1, 0, 1⟩,
    ⟨true, false, false, false, 2, -1, 1, 1⟩,
    ⟨true, false, false, true, -1, 0, -2, 2⟩,
    ⟨true, false, false, true, 0, -1, -1, 1⟩,
    ⟨true, false, true, false, -2, 1, -2, 1⟩,
    ⟨true, false, true, false, -1, 0, -1, 0⟩,
    ⟨true, false, true, false, -1, 1, -1, 1⟩,
    ⟨true, false, true, true, -3, 1, -3, 1⟩,
    ⟨true, false, true, true, -2, 1, -2, 1⟩,
    ⟨true, false, true, true, -1, 1, -1, 1⟩,
    ⟨true, true, false, false, -2, 1, -2, 1⟩,
    ⟨true, true, false, false, -1, 0, -2, 2⟩,
    ⟨true, true, false, false, -1, 0, -1, 0⟩,
    ⟨true, true, false, false, 0, -1, -1, 1⟩,
    ⟨true, true, false, false, 0, 0, -1, 2⟩,
    ⟨true, true, false, true, -2, 0, -3, 2⟩,
    ⟨true, true, false, true, -1, 0, -2, 2⟩,
    ⟨true, true, true, false, -3, 1, -3, 1⟩,
    ⟨true, true, true, false, -2, 1, -2, 1⟩,
    ⟨true, true, true, true, -3, 1, -3, 1⟩,
    ⟨true, true, true, true, -3, 2, -3, 2⟩]

/-- A state is reachable from zero. -/
def BgReachable (s : BgState) : Prop := ∃ w, bgRun bgZero w = some s

/-- A state admits a path to a terminal state. -/
def BgCoReachable (s : BgState) : Prop :=
  ∃ w s' d0, bgRun s w = some s' ∧ bgTerminal s' d0 = true

/-- All eight triples `(z, p, r)`. -/
def bgAllTriples : List (Bool × Bool × Bool) :=
  [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
    (true, false, false), (true, false, true), (true, true, false), (true, true, true)]

/-- The edges inside `D`: pairs (state, triple) whose successor lies in `D`. -/
def bgDEdges : List (BgState × (Bool × Bool × Bool)) :=
  (bgDList.product bgAllTriples).filter fun st =>
    match bgStep st.1 st.2.1 st.2.2.1 st.2.2.2 with
    | some s' => decide (s' ∈ bgDList)
    | none => false

/-- One step inside the trimmed graph `D`. -/
def bgDStep (s : BgState) (z p r : Bool) : Option BgState :=
  match bgStep s z p r with
  | some s' => if s' ∈ bgDList then some s' else none
  | none => none

/-- A run inside the trimmed graph `D`. -/
def bgDRun : BgState → List (Bool × Bool × Bool) → Option BgState
  | s, [] => some s
  | s, (z, p, r) :: w => (bgDStep s z p r).bind fun s' => bgDRun s' w

/-- Paper: `cllt:bgtrans` ("a fixed entry of a word matrix, weighted by `e(θ)` to the path
cost"). The `(s, s')` entry of the matrix of the input word `zs` (high to low) in the trimmed
graph, with weight `e(θ(p + r))` per edge. -/
def bgWordEntry (θ : ℝ) : BgState → BgState → List Bool → ℂ
  | s, s', [] => if s = s' then 1 else 0
  | s, s', z :: zs =>
    ∑ p : Bool, ∑ r : Bool,
      match bgDStep s z p r with
      | some m => eR (θ * ((bgBit p + bgBit r : ℤ) : ℝ)) * bgWordEntry θ m s' zs
      | none => 0

/-! ## §3 The synchronizing word modulo five (Section `cllt:bgmark`) -/

/-- Paper: `cllt:bgmark`. The sheet `ev X ∈ 𝔽₅` of a state, `ev : ℤ[φ] → 𝔽₅`, `φ ↦ 3`. -/
def bgSheet (s : BgState) : ZMod 5 := ((s.a + 3 * s.b : ℤ) : ZMod 5)

/-- Paper: `cllt:bgmark`. The sheet recurrence `s ↦ 3s − z` along an input word. -/
def bgSheetRec : ZMod 5 → List Bool → ZMod 5
  | σ, [] => σ
  | σ, z :: w => bgSheetRec (3 * σ - ((bgBit z : ℤ) : ZMod 5)) w

/-- No two adjacent ones. -/
def bgLegalB : List Bool → Bool
  | a :: b :: w => !(a && b) && bgLegalB (b :: w)
  | _ => true

/-- Paper: `cllt:bgmark`. The five marked states, indexed by their sheets: the states
`1, 9, 0, 3, 5` of `D` "(in order of sheets `0, …, 4`)". -/
def bgMarked (σ : ZMod 5) : BgState :=
  if σ = 0 then ⟨false, false, false, false, 0, 0, 0, 0⟩
  else if σ = 1 then ⟨false, false, true, false, -2, 1, 1, 0⟩
  else if σ = 2 then ⟨false, false, false, false, 0, -1, 0, -1⟩
  else if σ = 3 then ⟨false, false, false, false, 1, -1, 1, -1⟩
  else ⟨false, false, false, true, -1, 0, 2, -1⟩

/-- Paper: `cllt:bgmark`. A marked cut of the input word `zs = z_H ⋯ z_1` before the even
index `k ≥ 2`: `z_{k+4} ⋯ z_k = 01000` (the digit `z_k` has not yet been read). The cut lies
after the first `H − k` letters of `zs`. -/
def BgMarkedCut (zs : List Bool) (k : ℕ) : Prop :=
  Even k ∧ 2 ≤ k ∧ k + 4 ≤ zs.length ∧
    (zs.drop (zs.length - (k + 4))).take 5 = [false, true, false, false, false]

/-- Paper: `cllt:bgsync`. A legal input segment `z_k ⋯ z_{k'+1}` between two marked cuts
before the even indices `k > k'`, compatible with both marks: legal, of even length `≥ 4`, first
digit `z_k = 0`, last four digits `z_{k'+4} ⋯ z_{k'+1} = 0100`. -/
def BgMarkSegment (w : List Bool) : Prop :=
  bgLegalB w = true ∧ Even w.length ∧ 4 ≤ w.length ∧ w.head? = some false ∧
    w.drop (w.length - 4) = [false, true, false, false]

/-- The cost `∑ (p + r)` of an output word of pairs. -/
def bgPairWordCost (pr : List (Bool × Bool)) : ℕ :=
  (pr.map fun x => (if x.1 then 1 else 0) + (if x.2 then 1 else 0)).sum

/-- Paper: `cllt:bgmark`, the table after Lemma `cllt:bgsync`: the segment `0w00100` between
the cuts before `k` and `k − 10` (`|w| = 4`). -/
def bgShortSegment (w : List Bool) : List Bool := false :: w ++ [false, false, true, false, false]

/-- The four short words of the table and their rows (final sheets and costs, indexed by the
initial sheet `0, …, 4`). -/
def bgShortTable : List (List Bool × List (ZMod 5) × List ℕ) :=
  [([false, false, false, false], [1, 0, 4, 3, 2], [2, 4, 7, 6, 5]),
    ([false, true, false, true], [1, 0, 4, 3, 2], [5, 4, 7, 7, 5]),
    ([false, false, true, false], [2, 1, 0, 4, 3], [4, 4, 6, 7, 7]),
    ([true, false, false, true], [2, 1, 0, 4, 3], [5, 5, 6, 7, 5])]

/-! ## §4 The primitive pair graph and the stationary chain (Section `cllt:bgmodel`) -/

/-- Paper: `cllt:bgmodel`. The 19 even states `S = {0, …, 19} ∖ {2}` of `D`; the vertex
`k : Fin 19` is the state with index `[0,1,3,4,…,19][k]` of `bgDList`. -/
def bgPairState : Fin 19 → BgState :=
  ![⟨false, false, false, false, 0, -1, 0, -1⟩, ⟨false, false, false, false, 0, 0, 0, 0⟩,
    ⟨false, false, false, false, 1, -1, 1, -1⟩, ⟨false, false, false, false, 2, -1, 2, -1⟩,
    ⟨false, false, false, true, -1, 0, 2, -1⟩, ⟨false, false, false, true, -1, 1, 2, 0⟩,
    ⟨false, false, false, true, 0, -1, 3, -2⟩, ⟨false, false, false, true, 0, 0, 3, -1⟩,
    ⟨false, false, true, false, -2, 1, 1, 0⟩, ⟨false, false, true, false, -1, 0, 2, -1⟩,
    ⟨false, false, true, false, -1, 1, 2, 0⟩, ⟨false, true, false, false, -1, 0, -1, 0⟩,
    ⟨false, true, false, false, 0, -1, 0, -1⟩, ⟨false, true, false, false, 0, 0, 0, 0⟩,
    ⟨false, true, false, true, -2, 0, 1, -1⟩, ⟨false, true, false, true, -2, 1, 1, 0⟩,
    ⟨false, true, false, true, -1, 0, 2, -1⟩, ⟨false, true, true, false, -3, 2, 0, 1⟩,
    ⟨false, true, true, false, -2, 1, 1, 0⟩]

/-- Paper: `cllt:bgmodel`. A pair edge: a path of length two `u → m → v` in `D` between
vertices of the pair graph, given by its two triples `(z₁, p₁, r₁)`, `(z₂, p₂, r₂)`. -/
structure BgPairEdge where
  u : Fin 19
  v : Fin 19
  z₁ : Bool
  p₁ : Bool
  r₁ : Bool
  z₂ : Bool
  p₂ : Bool
  r₂ : Bool
  deriving DecidableEq, Repr

/-- The cost `p + r + p̃ + r̃` of a pair edge (the exponent of its monomial in `T(t)`). -/
def BgPairEdge.cost (e : BgPairEdge) : ℕ :=
  (if e.p₁ then 1 else 0) + (if e.r₁ then 1 else 0) + (if e.p₂ then 1 else 0) +
    (if e.r₂ then 1 else 0)

/-- Paper: `cllt:bgmodel`, "Exact finite certificate": the 46 pair edges, with both triples
(the table of the paper lists `T_{uv}(t)`; vertices here are numbered `0, …, 18`). -/
def bgPairEdges : List BgPairEdge :=
  [⟨0, 2, false, true, true, false, false, false⟩, ⟨0, 12, false, true, true, true, false, false⟩,
    ⟨1, 1, false, false, false, false, false, false⟩,
    ⟨1, 11, false, false, false, true, false, false⟩,
    ⟨1, 0, true, false, false, false, false, false⟩, ⟨1, 10, true, false, true, false, true, false⟩,
    ⟨2, 0, false, false, false, false, false, false⟩,
    ⟨2, 10, false, false, true, false, true, false⟩,
    ⟨2, 18, false, false, true, true, true, false⟩, ⟨2, 9, true, false, true, false, true, false⟩,
    ⟨2, 3, true, true, true, false, false, false⟩, ⟨3, 13, false, false, false, true, false, false⟩,
    ⟨3, 2, true, false, false, false, false, false⟩, ⟨4, 8, false, false, false, false, true, false⟩,
    ⟨4, 13, false, true, false, true, false, false⟩, ⟨4, 2, true, true, false, false, false, false⟩,
    ⟨5, 7, true, false, false, false, false, true⟩, ⟨6, 2, false, true, false, false, false, false⟩,
    ⟨6, 12, false, true, false, true, false, false⟩, ⟨7, 7, false, false, false, false, false, true⟩,
    ⟨7, 16, false, false, false, true, false, true⟩, ⟨7, 6, true, false, false, false, false, true⟩,
    ⟨7, 10, true, false, false, false, true, false⟩, ⟨8, 4, false, false, false, false, false, true⟩,
    ⟨8, 14, false, false, false, true, false, true⟩, ⟨8, 17, false, false, false, true, true, false⟩,
    ⟨8, 8, true, false, false, false, true, false⟩, ⟨9, 8, false, false, false, false, true, false⟩,
    ⟨10, 7, true, false, false, false, false, true⟩, ⟨11, 8, false, false, true, false, true, false⟩,
    ⟨11, 13, false, true, true, true, false, false⟩,
    ⟨12, 2, false, true, true, false, false, false⟩,
    ⟨12, 12, false, true, true, true, false, false⟩,
    ⟨13, 1, false, false, false, false, false, false⟩,
    ⟨13, 11, false, false, false, true, false, false⟩,
    ⟨14, 0, false, true, false, false, false, false⟩,
    ⟨15, 4, false, false, false, false, false, true⟩,
    ⟨15, 14, false, false, false, true, false, true⟩,
    ⟨15, 17, false, false, false, true, true, false⟩,
    ⟨16, 8, false, false, false, false, true, false⟩,
    ⟨16, 13, false, true, false, true, false, false⟩,
    ⟨17, 5, false, false, false, false, false, true⟩,
    ⟨17, 15, false, false, false, true, false, true⟩,
    ⟨18, 4, false, false, false, false, false, true⟩,
    ⟨18, 14, false, false, false, true, false, true⟩,
    ⟨18, 17, false, false, false, true, true, false⟩]

/-- Paper: `cllt:bgmodel`. The pair matrix `T(t)` over `ℤ[t]`: one term `t^{p+r+p̃+r̃}` for
each pair edge. -/
def bgPairMatrix : Matrix (Fin 19) (Fin 19) (Polynomial ℤ) := fun u v =>
  ((bgPairEdges.filter fun e => e.u = u ∧ e.v = v).map fun e => Polynomial.X ^ e.cost).sum

/-- `T(1)`: the number of pair edges `u → v`. -/
def bgPairCount : Matrix (Fin 19) (Fin 19) ℕ := fun u v =>
  (bgPairEdges.filter fun e => e.u = u ∧ e.v = v).length

/-- Paper: `cllt:bgmodel`. The cubic `f(x, t) = x³ − (1 + t)²x² + 2(t³ + t)x − t⁴` as a
polynomial in `x` over `ℤ[t]`. -/
def bgCubic : Polynomial (Polynomial ℤ) :=
  let t : Polynomial (Polynomial ℤ) := Polynomial.C Polynomial.X
  Polynomial.X ^ 3 - (1 + t) ^ 2 * Polynomial.X ^ 2 + 2 * (t ^ 3 + t) * Polynomial.X - t ^ 4

/-- The real cubic `f(x, t)`. -/
def bgCubicR (x t : ℝ) : ℝ := x ^ 3 - (1 + t) ^ 2 * x ^ 2 + 2 * (t ^ 3 + t) * x - t ^ 4

/-- Paper: `cllt:bgmodel`. A positive right Perron vector `b` of `T(1)` (eigenvalue
`λ = φ²`), in the vertex order of `bgPairState`. -/
def bgPerron : Fin 19 → ℝ :=
  ![1, goldenRatio, goldenRatio, 1, goldenRatio, goldenRatio - 1, 1, goldenRatio, goldenRatio,
    goldenRatio - 1, goldenRatio - 1, 1, 1, 1, 2 - goldenRatio, 1, 1, goldenRatio - 1, 1]

/-- Paper: `cllt:bgmodel`. The edge probability `b_v/(λ b_u)` of a pair edge `u → v`,
`λ = φ²`. -/
def bgEdgeProb (e : BgPairEdge) : ℝ := bgPerron e.v / (goldenRatio ^ 2 * bgPerron e.u)

/-- Paper: `cllt:bgmodel`. The stationary row `π` of the pair chain (exact values in
`ℚ(√5)`). -/
def bgStat : Fin 19 → ℝ :=
  ![-1/5 + 3/25 * √5, 1/10 - 1/50 * √5, 1/10 + 1/50 * √5, -1/10 + 3/50 * √5, 1/25 * √5,
    -3/10 + 7/50 * √5, 1/5 - 2/25 * √5, 1/25 * √5, 1/10 + 1/50 * √5, 1/5 - 2/25 * √5,
    2/5 - 4/25 * √5, -1/10 + 3/50 * √5, 1/10 - 1/50 * √5, 1/10 - 1/50 * √5, 1/5 - 2/25 * √5,
    1/5 - 2/25 * √5, 1/5 - 2/25 * √5, -1/10 + 3/50 * √5, -1/10 + 3/50 * √5]

/-- The joint mass of (current vertex, accumulated pair cost) after `m` pair steps of the
stationary chain. -/
def bgChainMass : ℕ → Fin 19 → ℕ → ℝ
  | 0, v, c => if c = 0 then bgStat v else 0
  | m + 1, v, c =>
    (bgPairEdges.map fun e =>
      if e.v = v ∧ e.cost ≤ c then bgChainMass m e.u (c - e.cost) * bgEdgeProb e else 0).sum

/-- Paper: `cllt:bgmodel`. `E f(Z_m^*)` for the centred sum `Z_m^* = ∑_{k ≤ m} (g_k − 2μ_*)`
of `m` pair costs of the stationary chain. -/
def bgModelExpect (m : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ v : Fin 19, ∑ c ∈ Finset.range (4 * m + 1),
    bgChainMass m v c * f ((c : ℝ) - 2 * bgMu * m)

/-- `E F(Z_m^*)` for complex `F`. -/
def bgModelExpectC (m : ℕ) (F : ℝ → ℂ) : ℂ :=
  ∑ v : Fin 19, ∑ c ∈ Finset.range (4 * m + 1),
    (bgChainMass m v c : ℂ) * F ((c : ℝ) - 2 * bgMu * m)

/-- `E (Z_m^*)^j`. -/
def bgModelMoment (m j : ℕ) : ℝ := bgModelExpect m fun z => z ^ j

/-- Paper: `cllt:bgmodel`, `a:markov-moments`. The Markov mean `μ = ∑_u π_u ∑_{e : u → v}
p(e) g(e)` of the pair cost. -/
def bgPairMean : ℝ := (bgPairEdges.map fun e => bgStat e.u * bgEdgeProb e * e.cost).sum

/-- `a_u = ∑_{e : u → v} p(e) g(e)`. -/
def bgPairRowMean (u : Fin 19) : ℝ :=
  ((bgPairEdges.filter fun e => e.u = u).map fun e => bgEdgeProb e * e.cost).sum

/-- `∑_{e : u → v} p(e) h_v`. -/
def bgPairRowAvg (h : Fin 19 → ℝ) (u : Fin 19) : ℝ :=
  ((bgPairEdges.filter fun e => e.u = u).map fun e => bgEdgeProb e * h e.v).sum

/-- Paper: `a:markov-moments`, (a:markov-variance) for the pair chain with a given solution
`h` of the Poisson equation. -/
def bgPairVarWith (h : Fin 19 → ℝ) : ℝ :=
  (bgPairEdges.map fun e =>
    bgStat e.u * bgEdgeProb e * ((e.cost : ℝ) - bgPairMean + h e.v - h e.u) ^ 2).sum

/-- The weight of the pair paths from `u` whose input digits read the pair word `w`
(`(z₁, z₂)` per pair edge, high to low). -/
def bgPairPathWeight : Fin 19 → List (Bool × Bool) → ℝ
  | _, [] => 1
  | u, (z, z') :: w =>
    ((bgPairEdges.filter fun e => e.u = u ∧ e.z₁ = z ∧ e.z₂ = z').map fun e =>
      bgEdgeProb e * bgPairPathWeight e.v w).sum

/-- Paper: `cllt:bgmodel`, "Projection of the chain": the stationary binary chain in
descending order, `P₀₀ = 1/φ`, `P₀₁ = 1/φ²`, `P₁₀ = 1`, `P₁₁ = 0`. -/
def bgBinTrans (x y : Bool) : ℝ :=
  match x, y with
  | false, false => 1 / goldenRatio
  | false, true => 1 / goldenRatio ^ 2
  | true, false => 1
  | true, true => 0

/-- The stationary probability of a digit of the binary chain: `φ²/(1+φ²)` and `1/(1+φ²)`. -/
def bgBinStat (x : Bool) : ℝ := if x then 1 / (1 + goldenRatio ^ 2) else goldenRatio ^ 2 / (1 + goldenRatio ^ 2)

/-- The probability of the cylinder "preceding digit `x`, then the word `w`" under the
stationary binary chain. -/
def bgBinProb (x : Bool) (w : List Bool) : ℝ :=
  bgBinStat x * ((List.zip (x :: w) w).map fun yz => bgBinTrans yz.1 yz.2).prod

/-! ## §5 The central comparison (Section `cllt:bgcentral`) -/

/-- Paper: `cllt:bgcentral`. `w = ⌈(log L)^7⌉`. -/
def bgW (L : ℝ) : ℕ := ⌈Real.log L ^ 7⌉₊

/-- Paper: `cllt:bgcentral`. The first indices `i` (even) of the pairs `(i, i − 1)` with both
indices between `w` and `L − w`. -/
def bgCentralPairs (L : ℝ) : Finset ℕ :=
  (Finset.range (⌊L⌋₊ + 1)).filter fun i => Even i ∧ bgW L + 1 ≤ i ∧ (i : ℝ) ≤ L - bgW L

/-- Paper: `cllt:bgcentral`. The pair cost `p_i + r_i + p_{i−1} + r_{i−1}` of `v` at the pair
with first index `i`. -/
def bgPairCostAt (v : ℕ) (i : ℕ) : ℕ :=
  bgDigit v i + bgDigit v (-(i : ℤ)) + bgDigit v ((i : ℤ) - 1) + bgDigit v (-((i : ℤ) - 1))

/-- Paper: `cllt:bgcompare`. `Z = ∑` of the `m` central pair costs of `P(n)`, centred by
`2μ_*m` (zero input for negative `P(n)`). -/
def bgCentralZ (P : Polynomial ℚ) (X : ℝ) (n : ℕ) : ℝ :=
  ((bgCentralPairs (bgL P X)).sum fun i => (bgPairCostAt (intEval P n).toNat i : ℝ)) -
    2 * bgMu * (bgCentralPairs (bgL P X)).card

/-- Paper: `cllt:bgcompare`. The sample moment `E_X Z^j`. -/
def bgSampleMoment (P : Polynomial ℚ) (primes : Bool) (X : ℝ) (j : ℕ) : ℝ :=
  (∑ n ∈ bgSample primes X, bgCentralZ P X n ^ j) / bgSampleSize primes X

/-! ## §6 Circle digits and the bottom window (Section `cllt:bgtransfer`) -/

open Classical in

/-- Paper: `cllt:fibonacci-cells`. The circle digit `δ_i(x)`, `i ≥ 2`: the circle digit
`fibCircDigit` (`FibStatements.lean`, right-continuous reading of the arcs), as a Boolean. -/
def bgCircleDigit (x : ℝ) (i : ℕ) : Bool := decide (fibCircDigit i x = 1)

/-- Paper: `cllt:bgtransfer`. The circle word `z_{W−1} ⋯ z_2` of `x` (high to low). -/
def bgCircleWord (W : ℕ) (x : ℝ) : List Bool :=
  (List.range (W - 2)).map fun j => bgCircleDigit x (W - 1 - j)

/-- Paper: `cllt:bgtransfer`. `B_c(x) = ∏_{0 ≤ j < r} H_j(x + c_j)`, `c₀ = 0`, with the fixed
entries `ent j = (s_j, s'_j)` of the word matrices on `z_{W−1} ⋯ z_2` and frequencies `θ_j`. -/
def bgCubeB (W : ℕ) {r : ℕ} (ent : Fin r → BgState × BgState) (θ : Fin r → ℝ)
    (c : Fin r → ℝ) (x : ℝ) : ℂ :=
  ∏ j : Fin r, bgWordEntry (θ j) (ent j).1 (ent j).2
    (bgCircleWord W (x + if j.val = 0 then 0 else c j))

/-- The `d`-cube product `∏_{I ⊆ {1,…,d−1}} 𝒞^{|I|} B_c(x₀ + ∑_{i ∈ I} x_i)` (`𝒞` complex
conjugation). -/
def bgCubeProd (W : ℕ) {r : ℕ} (ent : Fin r → BgState × BgState) (θ : Fin r → ℝ)
    (c : Fin r → ℝ) (d : ℕ) (x₀ : ℝ) (x : Fin (d - 1) → ℝ) : ℂ :=
  ∏ I : Finset (Fin (d - 1)),
    (if I.card % 2 = 0 then id else starRingEnd ℂ)
      (bgCubeB W ent θ c (x₀ + ∑ i ∈ I, x i))

end GelfondSarnak.LocalLaws
