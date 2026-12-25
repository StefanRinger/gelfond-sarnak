import GelfondSarnak.PisotNumeration.CCharCaseB
import GelfondSarnak.Pisot.Caps

/-!
# Theorem `c:rank-character` (rank characters): the statement

Paper, Appendix `pisot.tex`, Section `c:ranks` ("Integer ranks in the legal language"),
the trace hypothesis `c:rank-trace` and Theorem `c:rank-character` ("Rank characters").

## Definitions (Section `c:ranks`)

"At each reachable cap `a` fix a positive integer multiplicity `m(a)`. Order legal words of
length `i` lexicographically, then order their copies `0 ≤ b < m(a)` at the terminal cap. Let
`G_i` count these objects from initial cap one. [...] Every nonnegative integer `v` therefore has
a unique rank object up to leading zeros. Write its digits `d_i(v)`, terminal cap `a(v)` and copy
`b(v)`." For a fixed integer terminal table `b_*(a, b)`,
`z_G(v) = b_*(a(v), b(v)) + ∑_i d_i(v)`.

* `crankDigits β a`: the legal digits `0 ≤ j < βa` at the cap `a`;
* `crankObjs β m a i`: the list of rank objects of length `i` from the cap `a` in their order:
  a rank object is a high-first legal word, its terminal cap and its copy number; the list is
  ordered lexicographically by the word (highest digit first) and then by the copy;
* `crankG β m i = G_i`, the number of objects of length `i` from the cap one;
* `crankObjOf β m v`: the rank object of `v ≥ 0`, the `v`-th object (counted from `0`) of
  length `v + 1` from the cap one (`G_{v+1} > v`, and leading zeros do not change the object up
  to leading zeros, see `CRankObj.lean`);
* `crankScore β m b_* v = z_G(v)` (zero for negative inputs, "initially negative inputs are
  omitted", as for `pisotScore`).

The cap step `a ↦ min(1, βa − j)` and the reachable caps `caps β` are those of Section
`c:geometry` (`Pisot/Caps.lean`).

## The statement

`CRankTrace β m c` is (c:rank-trace): `G_i = Tr(cβ^i)` for all `i ≥ i₀`, with `c ∈ ℚ(β)`.
`CRankStatement` is Theorem `c:rank-character`: under (c:rank-trace) with `c > 0` the bound
(c:pisot-character-bound) holds for `z_G` with the same obstruction `D = |f(1)|` and the same
quantifiers (`CCharScoreBound`, the estimate of master:C (i) for an integer score). The only
hypothesis of the statement is Barge's weak finiteness (`WeakFiniteness`). Its proof
`crank_character` (`CRankMain.lean`) reduces it to the case-(P) bound for the same `c`; the
statement is `rankCharacter_holds` in `PisotNumeration/MasterCRowAssembly.lean`. The supplementary
sentence of the theorem ("its residue-word law is the formula of Corollary
`c:preperiod-residue`") is not part of this statement.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

/-- A rank object of the legal language: a high-first digit word, its terminal cap and a copy
number at that cap. -/
abbrev CRankObj : Type := List ℕ × ℝ × ℕ

/-- The legal digits at the cap `a`: the digits `0 ≤ j < βa`. -/
def crankDigits (β a : ℝ) : List ℕ := List.range ⌈β * a⌉₊

/-- Paper: c:ranks. The rank objects of length `i` from the cap `a`, in their order: the legal
words of length `i` from `a` lexicographically (highest digit first), and for each word its copies
`0 ≤ b < m(a')` at its terminal cap `a'`. -/
def crankObjs (β : ℝ) (m : ℝ → ℕ) : ℝ → ℕ → List CRankObj
  | a, 0 => (List.range (m a)).map fun b => ([], a, b)
  | a, i + 1 => (crankDigits β a).flatMap fun j =>
      (crankObjs β m (capStep β a j) i).map fun o => (j :: o.1, o.2)

/-- Paper: c:ranks. `G_i`, the number of rank objects of length `i` from the cap one. -/
def crankG (β : ℝ) (m : ℝ → ℕ) (i : ℕ) : ℕ := (crankObjs β m 1 i).length

/-- Paper: c:ranks. The rank object of `v ≥ 0`: the object of rank `v` (the `v`-th object,
counted from `0`) of length `v + 1` from the cap one. -/
def crankObjOf (β : ℝ) (m : ℝ → ℕ) (v : ℕ) : CRankObj :=
  (crankObjs β m 1 (v + 1)).getD v ([], 1, 0)

/-- The score of a rank object: `b_*(a, b) + ∑_i d_i`. -/
def crankObjScore (bstar : ℝ → ℕ → ℤ) (o : CRankObj) : ℤ :=
  bstar o.2.1 o.2.2 + (o.1.sum : ℤ)

/-- Paper: c:ranks. The rank score `z_G(v) = b_*(a(v), b(v)) + ∑_i d_i(v)` for `v ≥ 0`, and `0`
for negative inputs. -/
def crankScore (β : ℝ) (m : ℝ → ℕ) (bstar : ℝ → ℕ → ℤ) (v : ℤ) : ℤ :=
  if 0 ≤ v then crankObjScore bstar (crankObjOf β m v.toNat) else 0

/-- Paper: c:rank-trace. `G_i = Tr(cβ^i)` for all `i ≥ i₀`, `c ∈ ℚ(β)`. -/
def CRankTrace (β : ℝ) [Fact (IsIntegral ℤ β)] (m : ℝ → ℕ) (c : Fld β) : Prop :=
  ∃ i₀ : ℕ, ∀ i : ℕ, i₀ ≤ i →
    (crankG β m i : ℝ) = ((Algebra.trace ℚ (Fld β) (c * gen β ^ i) : ℚ) : ℝ)

/-- Paper: c:rank-character (Theorem "Rank characters"). Under Barge's weak finiteness, for a
nonintegral Pisot number `β`, positive multiplicities `m(a)` at the reachable caps, an integer
terminal table `b_*`, and `c ∈ ℚ(β)`, `c > 0`, with (c:rank-trace) `G_i = Tr(cβ^i)` (`i ≥ i₀`):
for every integer-valued `P` of degree `s ≥ 1` with positive leading coefficient, every finite
nonempty `S` (a singleton if `s = 1`) and every twist degree `k`, the rank score `z_G` satisfies
(c:pisot-character-bound) with the obstruction `D = |f_β(1)|`. -/
def CRankStatement : Prop :=
  WeakFiniteness → ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
    ∀ (m : ℝ → ℕ), (∀ a ∈ caps β, 0 < m a) → ∀ (bstar : ℝ → ℕ → ℤ) (c : Fld β),
    0 < (c : ℝ) → CRankTrace β m c →
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∀ S : Finset ℕ, S.Nonempty → (P.natDegree = 1 → S.card = 1) → ∀ k : ℕ,
      CCharScoreBound (crankScore β m bstar) (resonanceD β) P S k

end GelfondSarnak.PisotNumeration
