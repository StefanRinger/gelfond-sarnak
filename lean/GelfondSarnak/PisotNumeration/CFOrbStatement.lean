import GelfondSarnak.PisotNumeration.CReadDigits
import GelfondSarnak.Morphic.Statements
import Mathlib.Topology.Constructions

/-!
# Theorem `c:finite-state-orbit`, case 1: statements

Paper, Appendix `pisot.tex`, Theorem `c:finite-state-orbit` ("Finite-state polynomial orbit
orthogonality"), case 1: a finite-valued output `a(v)` of a fixed deterministic automaton, read
in either direction, on the genuine nonnegative greedy digits of `v/c` for a nonintegral Pisot
number `β` and a fixed positive `c ∈ ℚ(β)`; a prescribed value at zero and deletion of leading
zeros are allowed. This is the route to Master Theorem `master:C` (ii) (`sections/pisot.tex`)
for these sequences.

## Objects

* `creadSeq β c A o dir z` (`c:frames`): the sequence `a(v)`, the output `o` of the
  automaton `A` reading the genuine greedy word of `v/c` in the direction `dir`, with the
  optional prescribed value `z` at the empty word (the input `v = 0` when `c ≤ 1`).
* `cfOrbClosure a`: the one-sided orbit closure `X_a`, the closure of `{T^b a : b ≥ 0}` in
  `ℕ → ℂ` with the product topology (`T` the left shift `cfOrbShift`). Since `a` takes finitely
  many values, this is the usual orbit closure in the full shift on the value set.
* A cylinder `F` of width `h` is a readout `F(x) = Φ(x_0, …, x_{h−1})` (`cfOrbCyl Φ`); it is a
  locally constant function on `X_a`, and every locally constant function on `X_a` is one.
* `T^{P(n)}x` is `cfOrbShift (intEval P n).toNat x`; for `n ≥ 1` the integer `P(n)` is
  nonnegative.

## Statements

* `FiniteStateOrbitCase1`: the power estimate: for every fixed cylinder `F`, every
  integer-valued polynomial `P` nonnegative on positive integers (constant `P` included) and
  every twist degree `k` there are `η = η_F > 0` and `C` with
  `|∑_{n ∈ I ∩ 𝒫} u(n) e(Q₀(n)) F(T^{P(n)}x)| ≤ C X^{1−η}`
  uniformly in `x ∈ X_a`, `u ∈ {μ, λ}`, intervals `I ⊂ [1, X]`, arithmetic progressions `𝒫`
  (`Targets.ProgressionCut`) and real polynomials `Q₀` of degree `≤ k` (arbitrary real
  coefficients). The theorem uses Dirichlet GRH; `GRHDirichlet` is not part of this
  proposition but a hypothesis of its proof (`finiteStateOrbitCase1_holds`).
* `FiniteStateOrbitQualCase1`: the qualitative part: for every bounded multiplicative `u`
  (multiplicative on coprime arguments) with mean zero on every fixed progression
  (`Morphic.ProgressionAperiodic`) and every `F` continuous on `X_a`, the untwisted sums
  `X⁻¹ ∑_{n ∈ I} u(n) F(T^{P(n)}x)` tend to zero uniformly in `x ∈ X_a` and in the intervals
  `I = [m₁, m₂] ⊂ [1, X]`. No GRH.

This file contains only definitions.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata GelfondSarnak.Targets

/-- The left shift `T^m x = (x_{m+i})_{i ≥ 0}` on `ℕ → ℂ`. -/
def cfOrbShift (m : ℕ) (x : ℕ → ℂ) : ℕ → ℂ := fun i => x (m + i)

/-- Paper: c:finite-state-orbit. The one-sided orbit closure `X_a` of a sequence `a`: the
closure of its shift orbit `{T^b a : b ≥ 0}` in `ℕ → ℂ` (product topology). -/
def cfOrbClosure (a : ℕ → ℂ) : Set (ℕ → ℂ) :=
  closure (Set.range fun b : ℕ => cfOrbShift b a)

/-- A cylinder of width `h`: the readout `F(x) = Φ(x_0, …, x_{h−1})` of the first `h`
coordinates. -/
def cfOrbCyl {h : ℕ} (Φ : (Fin h → ℂ) → ℂ) (x : ℕ → ℂ) : ℂ := Φ fun j => x j

/-- Paper: c:finite-state-orbit, case 1 (the power estimate, for `u ∈ {μ, λ}`). Let `β` be a
nonintegral Pisot number, `c ∈ ℚ(β)` with `c > 0`, and let `a = creadSeq β c A o dir z` be the
output of a fixed automaton `A` (finite state set, output `o`) reading the genuine nonnegative
greedy digits of `v/c` in the direction `dir`, leading zeros deleted, with an optional
prescribed value `z` at zero. For every cylinder `F = Φ(x_0, …, x_{h−1})`, every integer-valued
`P ∈ ℚ[X]` nonnegative on the positive integers (a constant `P` is allowed) and every degree
`k` there are `η > 0` and `C` such that for `X ≥ 2`
`sup |∑_{n ∈ I ∩ 𝒫, n ≤ X} u(n) e(Q₀(n)) F(T^{P(n)}x)| ≤ C X^{1−η}`,
the supremum over `x ∈ X_a`, `u ∈ {μ, λ}`, intervals and arithmetic progressions in `[1, X]`
(`ProgressionCut`) and real polynomials `Q₀` of degree at most `k`. (Dirichlet GRH is used in
the proof; it is a hypothesis of `finiteStateOrbitCase1_holds`, not part of this statement.) -/
def FiniteStateOrbitCase1 : Prop :=
  ∀ β : ℝ, IsPisot β → (∀ m : ℤ, β ≠ m) →
  ∀ c : Fld β, 0 < (c : ℝ) →
  ∀ (S : Type) [Fintype S] [DecidableEq S] (A : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ)
    (dir : CReadDir) (z : Option ℂ),
  ∀ (h : ℕ) (Φ : (Fin h → ℂ) → ℂ),
  ∀ P : Polynomial ℚ, IntegerValued P → (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
  ∀ k : ℕ,
    ∃ η C : ℝ, 0 < η ∧
      ∀ X : ℝ, 2 ≤ X → ∀ x ∈ cfOrbClosure (creadSeq β (c : ℝ) A o dir z),
      ∀ u : ArithmeticWeight, (u = .moebius ∨ u = .liouville) →
      ∀ cut : ProgressionCut, cut.upper ≤ X →
      ∀ Q₀ : Polynomial ℝ, Q₀.natDegree ≤ k →
        ‖∑ n ∈ cut.indices ⌊X⌋₊, (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) *
            cfOrbCyl Φ (cfOrbShift (intEval P n).toNat x)‖ ≤ C * X ^ (1 - η)

/-- Paper: c:finite-state-orbit, case 1 (the qualitative part). Same sequences `a` and
polynomials `P`. For every bounded `u : ℕ → ℂ` that is multiplicative on coprime arguments and
has mean zero on every fixed progression (`Morphic.ProgressionAperiodic`), and every `F`
continuous on the orbit closure `X_a`, the untwisted normalized sums tend to zero uniformly over
`x ∈ X_a` and intervals: for every `ε > 0` there is `X₀` with
`|∑_{m₁ ≤ n ≤ m₂} u(n) F(T^{P(n)}x)| ≤ εX` for `X ≥ X₀`, `x ∈ X_a` and `1 ≤ m₁`, `m₂ ≤ X`. -/
def FiniteStateOrbitQualCase1 : Prop :=
  ∀ β : ℝ, IsPisot β → (∀ m : ℤ, β ≠ m) →
  ∀ c : Fld β, 0 < (c : ℝ) →
  ∀ (S : Type) [Fintype S] [DecidableEq S] (A : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ)
    (dir : CReadDir) (z : Option ℂ),
  ∀ P : Polynomial ℚ, IntegerValued P → (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
  ∀ u : ℕ → ℂ, Morphic.CoprimeMultiplicative u → Morphic.ProgressionAperiodic u →
  ∀ F : (ℕ → ℂ) → ℂ, ContinuousOn F (cfOrbClosure (creadSeq β (c : ℝ) A o dir z)) →
  ∀ ε : ℝ, 0 < ε →
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ x ∈ cfOrbClosure (creadSeq β (c : ℝ) A o dir z),
      ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
        ‖∑ n ∈ Finset.Icc m₁ m₂, u n * F (cfOrbShift (intEval P n).toNat x)‖ ≤ ε * X

end GelfondSarnak.PisotNumeration
