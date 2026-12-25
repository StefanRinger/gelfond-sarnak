import GelfondSarnak.PisotNumeration.CFLocStatement
import GelfondSarnak.Pisot.Represent
import GelfondSarnak.Targets.Common
import GelfondSarnak.Morphic.Statements

/-!
# The centred finite-state comparison: statements

Paper, Appendix `pisot.tex`, Section `c:finite-state`, Proposition
`c:finite-state-comparison` ("Centred finite-state comparison").

## The objects (the paragraph before the proposition)

Fix a low-to-high machine `Nm` on the digit letters with a frame `Fr` (Section `c:frames`), and
`c ∈ ℚ(β)`, `c > 0`. At a cut `L` a *bounded lower rule* (`CFCmpRule`) chooses its starting
state and a bounded output table, using the integer remainder `R_L(v)` of
(`c:pisot-lower-elimination`) (`clocRem β c D₁ L v`, `D₁ c ∈ 𝒪`) and the lower words of `(v + τ_a)/c`
below `L` for finitely many fixed translates `τ_a` (`cfcmpLowerWords`). (The optional scalar of
modulus at most one and the finite table label of the paper are absorbed into the table: a table
chosen by a lower label is the table-valued function of the lower data, bounded by one.)

The machine is run on the actual greedy word of `v/c` from `L` upwards, with the fixed
high-zero convention: the low-first word of the places `L, …, T − 1`,
`T = max(L, topPlace(v/c)) + g₀ + |Q|` (`cfcmpTop`, `cfcmpWord`; all digits above
`topPlace(v/c)` are zero, so the word ends with `g₀ + |Q|` zeros, as in Master D's
`termHeight`). Its output is `F_L(v)` (`cfcmpF`), and its terminal `K`-orbit expectation
`F̄_L^{orb}(v)` (`cfcmpOrb`) is the orbit expectation of Lemma `c:frame-projection`
(`PisotFrame.orbitAvg`) at the terminal image `Q·w` of the word.

These are the objects of `cTermFinal`, `cTermOrbitOut` with `Nm = lowFirst M`, the
starting state `id` and the terminal cut `W₁ = T`.

## The statements

* `CFCmpStatement β`: the power estimate: there are `ζ, η > 0` such that, uniformly for
  `0 ≤ L ≤ ζ log_β X`, `b ≥ 0`, bounded lower rules, intervals and arithmetic progressions in
  `[1, X]` (`ProgressionCut`), real twists `Q₀` of degree `≤ k` and the five weights,
  `|∑_{n ∈ I ∩ 𝒫} h(n) e(Q₀(n)) (F_L − F̄_L^{orb})(P(n) + b)| ≤ C X^{1−η}`.
  The paper states it for `I ⊂ [X, 2X)`; intervals in `[1, X]` are equivalent by dyadic
  splitting and are what `c:finite-state-orbit` uses.
* `CFCmpQualStatement β`: the `o(X)` clause: if `L = o(log X)` uniformly, the corresponding
  estimate is `o(X)` for every bounded multiplicative weight `u` (multiplicative on coprime
  arguments), uniformly under a fixed bound on `|u|`. In `ε`–`δ` form: for every `B` and `ε' > 0`
  there are `δ > 0` and `X₀` with `|∑ …| ≤ ε' X` for `X ≥ X₀`, `L ≤ δ log_β X`, `|u| ≤ B`.

`P` is integer valued, of degree `≥ 1` with positive leading coefficient (a constant `P` is
treated separately in `c:finite-state-orbit`). The machine, the frame, `P`, the twist degree,
the translates and `D₁` are fixed before the constants.

This file contains only definitions.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata GelfondSarnak.Targets

variable {β : ℝ}

/-- Paper, c:finite-state: a lower rule at the cut `L`. Given the lower words of the fixed
translates and the integer remainder, it chooses the starting state of the machine at `L` and
the output table. -/
structure CFCmpRule (nτ : ℕ) (Q : Type) where
  start : (Fin nτ → List ℕ) → ℤ → Q
  tab : (Fin nτ → List ℕ) → ℤ → Q → ℂ

/-- A bounded lower rule: its tables are bounded by one. -/
def CFCmpRule.Bounded {nτ : ℕ} {Q : Type} (R : CFCmpRule nτ Q) : Prop :=
  ∀ ws z q, ‖R.tab ws z q‖ ≤ 1

variable (β) in
/-- The terminal cut of the fixed high-zero convention: `T = max(L, topPlace(x)) + g₀ + |Q|`. -/
def cfcmpTop (Q : Type) [Fintype Q] (x : ℝ) (L : ℕ) : ℕ :=
  max L (topPlace β x) + g0 β + Fintype.card Q

variable (β) in
/-- The low-first word of `x` from the cut `L` up to the terminal cut (places `L, …, T − 1`). -/
def cfcmpWord (Q : Type) [Fintype Q] (x : ℝ) (L : ℕ) : List (Dig β) :=
  toLetters β (digitsLF β x L (cfcmpTop β Q x L - L))

variable [Fact (IsIntegral ℤ β)]

/-- The lower words of `(v + τ_a)/c` below the cut `L` (places `L − 1, …, 0`, high first). -/
def cfcmpLowerWords (c : Fld β) {nτ : ℕ} (τ : Fin nτ → ℕ) (L : ℕ) (v : ℝ) :
    Fin nτ → List ℕ :=
  fun a => clocWord β ((v + (τ a : ℝ)) / (c : ℝ)) L L

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- Paper, c:finite-state: the output `F_L(v)` of the machine run on the actual word of `v/c`
from the cut `L` upwards, from the state chosen by the lower rule, read by its table. -/
def cfcmpF (c : Fld β) (Nm : Automaton (⌊β⌋₊ + 1) Q) {nτ : ℕ} (R : CFCmpRule nτ Q)
    (τ : Fin nτ → ℕ) (D₁ L : ℕ) (v : ℝ) : ℂ :=
  R.tab (cfcmpLowerWords c τ L v) (clocRem β c D₁ L v)
    (Nm.run (cfcmpWord β Q (v / (c : ℝ)) L)
      (R.start (cfcmpLowerWords c τ L v) (clocRem β c D₁ L v)))

/-- Paper, c:finite-state: the terminal `K`-orbit expectation `F̄_L^{orb}(v)` (Lemma
`c:frame-projection`) at the terminal image `Q·w` of the word `w` of `v/c` from `L`. -/
def cfcmpOrb (c : Fld β) {Nm : Automaton (⌊β⌋₊ + 1) Q} (Fr : PisotFrame Nm β) {nτ : ℕ}
    (R : CFCmpRule nτ Q) (τ : Fin nτ → ℕ) (D₁ L : ℕ) (v : ℝ) : ℂ :=
  Fr.orbitAvg (Nm.image Finset.univ (cfcmpWord β Q (v / (c : ℝ)) L))
    (R.tab (cfcmpLowerWords c τ L v) (clocRem β c D₁ L v))
    (Nm.run (cfcmpWord β Q (v / (c : ℝ)) L)
      (R.start (cfcmpLowerWords c τ L v) (clocRem β c D₁ L v)))

/-- The centred output `(F_L − F̄_L^{orb})(v)`. -/
def cfcmpDiff (c : Fld β) {Nm : Automaton (⌊β⌋₊ + 1) Q} (Fr : PisotFrame Nm β) {nτ : ℕ}
    (R : CFCmpRule nτ Q) (τ : Fin nτ → ℕ) (D₁ L : ℕ) (v : ℝ) : ℂ :=
  cfcmpF c Nm R τ D₁ L v - cfcmpOrb c Fr R τ D₁ L v

/-- The comparison summand `e(Q₀(n)) (F_L − F̄_L^{orb})(P(n) + b)` at `n`. -/
def cfcmpSummand (c : Fld β) {Nm : Automaton (⌊β⌋₊ + 1) Q} (Fr : PisotFrame Nm β) {nτ : ℕ}
    (R : CFCmpRule nτ Q) (τ : Fin nτ → ℕ) (D₁ L : ℕ) (P : Polynomial ℚ) (b : ℕ)
    (Q₀ : Polynomial ℝ) (n : ℕ) : ℂ :=
  eR (Q₀.eval (n : ℝ)) * cfcmpDiff c Fr R τ D₁ L (((intEval P n + b : ℤ) : ℝ))

variable (β) in
/-- Paper: c:finite-state-comparison (power estimate). For `c ∈ ℚ(β)`, `c > 0`, a low-first
machine `Nm` on the digits with a frame `Fr`, an integer-valued `P` of degree `≥ 1` with positive
leading coefficient, a twist degree `k`, fixed translates `τ` and a denominator `D₁` of `c`,
there are `ζ, η > 0` and `C` such that for `X ≥ 2`, every weight among the five standard
weights, every interval and progression in `[1, X]`, every cut `0 ≤ L ≤ ζ log_β X`, every shift
`b ≥ 0`, every bounded lower rule and every real twist `Q₀` of degree `≤ k`,
`|∑_{n} h(n) e(Q₀(n)) (F_L − F̄_L^{orb})(P(n) + b)| ≤ C X^{1−η}`. -/
def CFCmpStatement : Prop :=
  ∀ c : Fld β, 0 < (c : ℝ) →
  ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (Nm : Automaton (⌊β⌋₊ + 1) Q) (Fr : PisotFrame Nm β),
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
  ∀ (k nτ : ℕ) (τ : Fin nτ → ℕ) (D₁ : ℕ), 1 ≤ D₁ → IsIntegral ℤ ((D₁ : Fld β) * c) →
    ∃ ζ η C : ℝ, 0 < ζ ∧ 0 < η ∧
      ∀ X : ℝ, 2 ≤ X → ∀ (w : ArithmeticWeight) (cut : ProgressionCut),
        1 ≤ cut.lower → cut.upper ≤ X →
        ∀ L : ℕ, (L : ℝ) ≤ ζ * Real.logb β X → ∀ (b : ℕ) (R : CFCmpRule nτ Q), R.Bounded →
        ∀ Q₀ : Polynomial ℝ, Q₀.natDegree ≤ k →
          ‖∑ n ∈ cut.indices ⌊X⌋₊, (w.value n : ℂ) * cfcmpSummand c Fr R τ D₁ L P b Q₀ n‖ ≤
            C * X ^ (1 - η)

variable (β) in
/-- Paper: c:finite-state-comparison (the `o(X)` clause for bounded multiplicative weights).
Same data as `CFCmpStatement`. For every bound `B` and every `ε' > 0` there are `δ > 0` and
`X₀` such that for `X ≥ X₀`, every `u` multiplicative on coprime arguments with `|u| ≤ B`, every
interval and progression in `[1, X]`, every cut `L ≤ δ log_β X`, every shift, every bounded
lower rule and every twist of degree `≤ k`, `|∑_n u(n) e(Q₀(n)) (F_L − F̄_L^{orb})(P(n)+b)| ≤ ε'X`.
(This is "if `L = o(log X)` uniformly, the corresponding `o(X)` estimate holds for every
bounded multiplicative weight, uniformly under a fixed bound on its modulus".) -/
def CFCmpQualStatement : Prop :=
  ∀ c : Fld β, 0 < (c : ℝ) →
  ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (Nm : Automaton (⌊β⌋₊ + 1) Q) (Fr : PisotFrame Nm β),
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
  ∀ (k nτ : ℕ) (τ : Fin nτ → ℕ) (D₁ : ℕ), 1 ≤ D₁ → IsIntegral ℤ ((D₁ : Fld β) * c) →
  ∀ B ε' : ℝ, 0 < ε' →
    ∃ δ X₀ : ℝ, 0 < δ ∧
      ∀ X : ℝ, X₀ ≤ X → ∀ u : ℕ → ℂ, Morphic.CoprimeMultiplicative u → (∀ n, ‖u n‖ ≤ B) →
        ∀ cut : ProgressionCut, 1 ≤ cut.lower → cut.upper ≤ X →
        ∀ L : ℕ, (L : ℝ) ≤ δ * Real.logb β X → ∀ (b : ℕ) (R : CFCmpRule nτ Q), R.Bounded →
        ∀ Q₀ : Polynomial ℝ, Q₀.natDegree ≤ k →
          ‖∑ n ∈ cut.indices ⌊X⌋₊, u n * cfcmpSummand c Fr R τ D₁ L P b Q₀ n‖ ≤ ε' * X

end GelfondSarnak.PisotNumeration
