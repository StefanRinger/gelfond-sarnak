import GelfondSarnak.PisotNumeration.CXFtbStatement

/-!
# The two negative reset counts of the quantitative table law (statements)

Paper, Appendix `pisot.tex`, proof of Theorem `c:full-automata`, paragraph "Quantitative
evaluation of the tables" (case (B): `d ≥ 3` or `N_β > 1`), with Lemma `c:marker-failure`
transported to the negative places and Lemma `c:negative-frequency` for the negative rows.

Two failure counts along `v(n) = P(n) + b` enter the assembly of `CXFtbOrbitSum`:

* `CXFtuCentralResetFail`: the inputs without a *central* negative reset, i.e. without the
  reset word `ρ_− = 0^{g₀}z` of the negative frame at the places `−(j + |ρ_−|), …, −(j + 1)` for
  some `j ∈ [A₄w, (A₄+1)w]`, number `O(XH^{−c})` on `n ≤ 2X`, `H = β^w ≤ X^κ`, uniformly in
  `b ≥ 0` (box trials at the negative depths, Weyl differencing of the phases
  `e(v · cnegFreq(k, m₀))`, the lower bound of `c:negative-frequency`).
* `CXFtuDeepResetFail`: on a dyadic block `[Y, 2Y)` and at a depth `K` with
  `Y^δ ≤ ρ^K Y^s ≤ Y^{2δ}` (`ρ = max_{σ ≠ 1}|β_σ|`, `s = deg P`), the inputs without a *deep*
  negative reset at a depth `m ∈ [K, K + w]` number `O(Y(H^{−c} + Y^{−c}))`, uniformly in
  `b ≥ 0` (the same trials, with the first-derivative test in place of Weyl differencing: the
  phases are slowly varying, `|φ|Y^s ≍ Y^{δ}`).

Both are proved, as `cxftr_central_holds` in `PisotNumeration/CXFtrCentral.lean` and `cxftr_deep_holds` in
`PisotNumeration/CXFtrDeep.lean`, and enter the assembly `cxftbOrbitSum_of_resets`. Their hypotheses are
`WeakFiniteness` and `CNegativeFrequency`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata

open Classical in
/-- Paper: c:full-automata ("Quantitative evaluation of the tables"), with c:marker-failure at
the negative places and c:negative-frequency: the failure of a central negative reset. There is
a band index `A₄` such that the number of `n ≤ 2X` for which the reset word `ρ_−` of the
negative frame does not occur at the negative places `−(j + |ρ_−|), …, −(j + 1)` of
`v = P(n) + b` for any `j ∈ [A₄w, (A₄+1)w]` is `O(XH^{−c})`, `H = β^w ≤ X^κ`, uniformly in
`b ≥ 0`. -/
def CXFtuCentralResetFail : Prop :=
  WeakFiniteness → CNegativeFrequency →
  ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
    (3 ≤ dimP β ∨ 1 < cTermNβ β) →
  ∀ (S : Type) [Fintype S] [DecidableEq S] (M : Automaton (⌊β⌋₊ + 1) S)
    (Fr : PisotFrame (lowFirst M) β) (P : Polynomial ℚ), IntegerValued P → 1 ≤ P.natDegree →
    0 < P.leadingCoeff → (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
  ∃ (A₄ : ℕ) (κ c C : ℝ), 0 < κ ∧ 0 < c ∧ ∃ w₀ : ℕ, ∀ w : ℕ, w₀ ≤ w →
    ∀ X : ℝ, 1 ≤ X → β ^ w ≤ X ^ κ → ∀ b : ℕ,
      ((((Finset.Icc 1 ⌊2 * X⌋₊).filter fun n =>
          ¬ ∃ j ∈ Finset.Icc (A₄ * w) ((A₄ + 1) * w),
            cxftbNegLFAt β ((intEval P n).toNat + b) j (cTermRho Fr).length =
              toLetters β (cTermRho Fr)).card : ℕ) : ℝ) ≤ C * X * (β ^ w) ^ (-c)

open Classical in
/-- Paper: c:full-automata ("Quantitative evaluation of the tables": "a deep negative terminal
reset at depth `m ∈ [K, K + w)` with `K = J·w`"), with c:marker-failure at the negative places
and c:negative-frequency: the failure of a deep negative reset. For every `0 < δ ≤ 1/4` there is
`κ > 0` such that on a dyadic block `[Y, 2Y)` with `H = β^w ≤ Y^κ` and at every depth `K` with
`Y^δ ≤ ρ^K Y^s ≤ Y^{2δ}`, the number of `n ∈ [Y, 2Y)` for which the reset word `ρ_−` of the
negative frame does not occur at the negative places `−(m + |ρ_−|), …, −(m + 1)` of
`v = P(n) + b` for any `m ∈ [K, K + w]` is `O(Y(H^{−c} + Y^{−c}))`, uniformly in `b ≥ 0`. -/
def CXFtuDeepResetFail : Prop :=
  WeakFiniteness → CNegativeFrequency →
  ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
    (3 ≤ dimP β ∨ 1 < cTermNβ β) →
  ∀ (S : Type) [Fintype S] [DecidableEq S] (M : Automaton (⌊β⌋₊ + 1) S)
    (Fr : PisotFrame (lowFirst M) β) (P : Polynomial ℚ), IntegerValued P → 1 ≤ P.natDegree →
    0 < P.leadingCoeff → (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
  ∃ (κ c C : ℝ), 0 < κ ∧ 0 < c ∧ ∃ w₀ : ℕ, ∀ w : ℕ, w₀ ≤ w →
    ∀ Y : ℝ, 1 ≤ Y → β ^ w ≤ Y ^ κ → ∀ K : ℕ,
      Y ^ δ ≤ csampRho β ^ K * Y ^ P.natDegree →
      csampRho β ^ K * Y ^ P.natDegree ≤ Y ^ (2 * δ) → ∀ b : ℕ,
      ((((Finset.Ico ⌈Y⌉₊ ⌈2 * Y⌉₊).filter fun n =>
          ¬ ∃ m ∈ Finset.Icc K (K + w),
            cxftbNegLFAt β ((intEval P n).toNat + b) m (cTermRho Fr).length =
              toLetters β (cTermRho Fr)).card : ℕ) : ℝ) ≤
        C * Y * ((β ^ w) ^ (-c) + Y ^ (-c))

end GelfondSarnak.PisotNumeration
