import GelfondSarnak.PisotNumeration.CXFtbStatement
import GelfondSarnak.PisotNumeration.CSmp4Grid
import GelfondSarnak.PisotNumeration.CTorStatement

/-!
# The bad negative grid cells of the quantitative table law (statement)

Paper, Appendix `pisot.tex`, proof of Theorem `c:full-automata`, paragraph "Quantitative
evaluation of the tables" (case (B)), the frozen negative index: the remainder at the deep
depth `JW` is decoded from the frozen index and the half-open grid cell of the negative upper
coordinate at depth `(J − 1)W` (Lemma `c:window-reading` (b), grid of denominator `⌈Q^{10}⌉`,
`Q = β^W`). The decoding fails only when that cell is one of the bad cells of
`c:window-reading` (b). `CXFtuBadCells` says that along `v(n) = P(n) + b`, on a dyadic block
`[Y, 2Y)` and at a depth with `Y^δ ≤ ρ^{(J−1)W} Y^s ≤ Y^{4δ}`, this happens for
`O(Y(Q^{−c} + Y^{−c}))` inputs, uniformly in `b ≥ 0`.

The statement is proved as `cxftc_badCells_holds` in `PisotNumeration/CXFtcMain.lean` and enters the assembly
`cxftbOrbitSum_of_resets`. Its hypotheses are `WeakFiniteness` (through
`c:window-reading`) and `CNegativeFrequency` (the lower bound for the negative frequencies in
the cell count).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

open Classical in
/-- Paper: c:full-automata ("Quantitative evaluation of the tables"), with c:window-reading (b)
and c:negative-frequency: the bad negative grid cells. For every `δ ∈ (0, 1/16]` there are
`κ, c > 0` and `C`, and for every large width `W` a grid denominator
`R ≤ 2(β^W)^{10}` together with a reading `read` and a set `bad` of grid cells, such that
(i) outside `bad` the top `W` letters of every depth-`2W` coding of a point of the cell are
`read g`, and (ii) for `β^W ≤ Y^κ` and `Y^δ ≤ ρ^{(J−1)W} Y^s ≤ Y^{4δ}` the number of
`n ∈ [⌈Y⌉, ⌈2Y⌉)` whose negative upper coordinate `cnegPt β ((J−1)W) (P(n) + b)` lies in a bad
cell is at most `C·Y·((β^W)^{−c} + Y^{−c})`, uniformly in `b ≥ 0`. -/
def CXFtuBadCells : Prop :=
  WeakFiniteness → CNegativeFrequency →
  ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 16 →
  ∃ (κ c C : ℝ), 0 < κ ∧ 0 < c ∧ ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W →
    ∃ (R : ℕ) (hR : 0 < R), (R : ℝ) ≤ 2 * ((β : ℝ) ^ W) ^ (10 : ℝ) ∧
    ∃ (read : (Fin (dimP β) → Fin R) → List ℕ) (bad : Set (Fin (dimP β) → Fin R)),
      (∀ g ∉ bad, ∀ q ∈ ctorCell R g, ∀ κ' : CTorCoding β q (2 * W), κ'.word.drop W = read g) ∧
      ∀ Y : ℝ, 1 ≤ Y → (β : ℝ) ^ W ≤ Y ^ κ → ∀ J : ℕ, 1 ≤ J →
        Y ^ δ ≤ csampRho β ^ ((J - 1) * W) * Y ^ P.natDegree →
        csampRho β ^ ((J - 1) * W) * Y ^ P.natDegree ≤ Y ^ (4 * δ) →
        ∀ b : ℕ, ((((Ico ⌈Y⌉₊ ⌈2 * Y⌉₊).filter fun n =>
            csmp4GridIdx R hR (cnegPt β ((J - 1) * W)
              ((((intEval P n).toNat + b : ℕ)) : ℝ)) ∈ bad).card : ℕ) : ℝ) ≤
          C * Y * (((β : ℝ) ^ W) ^ (-c) + Y ^ (-c))

end GelfondSarnak.PisotNumeration
