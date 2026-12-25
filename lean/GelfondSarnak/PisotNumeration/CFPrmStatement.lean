import GelfondSarnak.PisotNumeration.CReadDigits
import GelfondSarnak.PisotNumeration.CPrimDefs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Totient
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.Constructions

/-!
# Theorem `c:finite-state-primes`, case 1: statements

Paper, Appendix `pisot.tex`, Theorem `c:finite-state-primes` ("Prime limits of finite-state
cylinders"), for the sequences of case 1 of Theorem `c:finite-state-orbit`: a finite-valued
output `a(v)` of a fixed automaton, read in either direction, on the genuine nonnegative greedy
digits of `v/c` for a nonintegral Pisot number `β` and a fixed positive `c ∈ ℚ(β)` (a prescribed
value at zero and deletion of leading zeros allowed; `creadSeq`). This is the route to
Master Theorem `master:C` (iii) (`sections/pisot.tex`) for these sequences.

## Objects

* `cfprmCyl a Φ v = Φ(a(v), …, a(v + h − 1))`: the cylinder sequence `a₀(v) = F(T^v a)` of a
  cylinder `F` of width `h` with readout `Φ`.
* `cfprmMean f M r = b_{r,M}`: the ordinary progression mean, the limit of
  `Automata.progressionMean f M r Y` (sum over `0 ≤ v < Y`, `v ≡ r (M)`, divided by the actual
  number of such `v`), assumed to exist (`Automata.HasProgressionMean`).
* `cfprmNβ β = N_β = |Norm(β)|`.
* `cfprmCR f P M₀ N R b = C_R(b) = φ(T_R)⁻¹ ∑_{u mod T_R, (u, T_R) = 1} b_{P(u)+b mod M_R, M_R}`
  with `M_R = M₀N^R` and `T_R = s!M_R`, `s = deg P`. In the paper `M₀ = C_{β,c}D₀`, with `D₀` of
  Section `c:terminal` for the product machine reading `F` and `C_{β,c}` of Lemma `c:ray-tori`;
  the statement asserts the existence of such a positive integer `M₀` (the main text,
  `sections/pisot.tex`, eq:main-pisot-prime-constant: "the finite quotient supplies a fixed
  positive integer `M₀` and moduli `M_R = M₀N_β^R`").
* `cfprmSum f P b m₁ m₂ = ∑_{m₁ ≤ n ≤ m₂} Λ(n) a₀(P(n) + b)`.
* `cfprmPrimeAvg g X = π(X)⁻¹ ∑_{p ≤ X} g(p)`: the normalized prime average.
* `cfprmShift m x = T^m x`, `cfprmClosure a = X_a` (the closure of the shift orbit of `a` in
  `ℕ → ℂ`), `cfprmObs Φ x = Φ(x_0, …, x_{h−1})` (as in `cfOrbShift`,
  `cfOrbClosure`, `cfOrbCyl`).

## Statements

* `FiniteStatePrimesCylCase1`: for a fixed cylinder with `‖F‖_∞ ≤ 1` whose progression means
  exist, and nonconstant `P` nonnegative on positive integers, there is `M₀ ≥ 1` such that
  `C_R → C` uniformly in `b ≥ 0`; in a unit base (`N_β = 1`) every `C_R(b)` already equals
  `C(b)`; `sup_{b, I ⊂ [1,X]} |∑_{n ∈ I} Λ(n) a₀(P(n)+b) − |I|C(b)| ≪ X^{1−η}`; the normalized
  prime averages converge at a power rate, uniformly in `b`, to `C(b)`; and they extend to a
  continuous limit `Ψ` on `X_a` (with `Ψ(T^b a) = C(b)`), uniformly on the whole orbit closure,
  again with a power rate, for the von Mangoldt sums as well.
* `FiniteStatePrimesContCase1`: if the progression means exist for every cylinder, every
  observable continuous on `X_a` has a uniform prime limit at polynomial times, continuous on
  `X_a`; for a constant `P` the limit is `F(T^P x)` (master:C (iii)).
* `FiniteStatePrimesMeansCase1`: the progression-mean assumption holds when the sequence is the
  infinite output of a word morphism, possibly erasing, applied to a point of a primitive
  substitution subshift (Lemma `c:primitive-means`).
* `FiniteStatePrimesCase1`: the conjunction.

Dirichlet GRH (`GRHDirichlet`) is not part of these propositions; it is a hypothesis of their
proof (`CFPrmFinal.lean`). This file contains only definitions.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Filter Topology

/-- Paper, c:finite-state-primes: the cylinder sequence `a₀(v) = F(T^v a)`,
`F(x) = Φ(x_0, …, x_{h−1})`. -/
def cfprmCyl (a : ℕ → ℂ) {h : ℕ} (Φ : (Fin h → ℂ) → ℂ) (v : ℕ) : ℂ := Φ fun j => a (v + j)

/-- Paper, c:finite-state-primes: the ordinary progression mean `b_{r,M}` (the limit of the
progression averages; meaningful when `Automata.HasProgressionMean f M r`). -/
def cfprmMean (f : ℕ → ℂ) (M : ℕ) (r : ZMod M) : ℂ := limUnder atTop (progressionMean f M r)

/-- `N_β = |Norm(β)|`, the absolute value of the constant coefficient of the minimal
polynomial. -/
def cfprmNβ (β : ℝ) : ℕ := ((minpoly ℤ β).coeff 0).natAbs

/-- The modulus `M_R = M₀N^R`. -/
def cfprmM (M₀ N R : ℕ) : ℕ := M₀ * N ^ R

/-- The modulus `T_R = s!M_R`, `s = deg P`. -/
def cfprmT (P : Polynomial ℚ) (M₀ N R : ℕ) : ℕ := P.natDegree.factorial * cfprmM M₀ N R

/-- Paper, c:finite-state-primes: the reduced-class average
`C_R(b) = φ(T_R)⁻¹ ∑_{u mod T_R, (u, T_R) = 1} b_{P(u)+b mod M_R, M_R}`. -/
def cfprmCR (f : ℕ → ℂ) (P : Polynomial ℚ) (M₀ N R b : ℕ) : ℂ :=
  ((Nat.totient (cfprmT P M₀ N R) : ℕ) : ℂ)⁻¹ *
    ∑ u ∈ (Finset.range (cfprmT P M₀ N R)).filter (fun u => Nat.Coprime u (cfprmT P M₀ N R)),
      cfprmMean f (cfprmM M₀ N R) ((intEval P u + b : ℤ) : ZMod (cfprmM M₀ N R))

/-- The von Mangoldt sum `∑_{m₁ ≤ n ≤ m₂} Λ(n) f(P(n) + b)`. -/
def cfprmSum (f : ℕ → ℂ) (P : Polynomial ℚ) (b m₁ m₂ : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc m₁ m₂, (ArithmeticFunction.vonMangoldt n : ℂ) * f (intEval P n + b).toNat

/-- The normalized prime average `π(X)⁻¹ ∑_{p ≤ X} g(p)`. -/
def cfprmPrimeAvg (g : ℕ → ℂ) (X : ℝ) : ℂ :=
  ((((Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime).card : ℕ) : ℂ)⁻¹ *
    ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, g p

/-- The left shift `T^m x = (x_{m+i})_{i ≥ 0}` on `ℕ → ℂ`. -/
def cfprmShift (m : ℕ) (x : ℕ → ℂ) : ℕ → ℂ := fun i => x (m + i)

/-- The one-sided orbit closure `X_a`: the closure of `{T^b a : b ≥ 0}` in `ℕ → ℂ`. -/
def cfprmClosure (a : ℕ → ℂ) : Set (ℕ → ℂ) := closure (Set.range fun b : ℕ => cfprmShift b a)

/-- A cylinder readout `F(x) = Φ(x_0, …, x_{h−1})`. -/
def cfprmObs {h : ℕ} (Φ : (Fin h → ℂ) → ℂ) (x : ℕ → ℂ) : ℂ := Φ fun j => x j

/-- Paper: c:finite-state-primes, case 1, the cylinder part. Let `β` be a nonintegral Pisot
number, `c ∈ ℚ(β)` with `c > 0`, `a = creadSeq β c A o dir z` the output of a fixed automaton
reading the genuine greedy digits of `v/c` in either direction (leading zeros deleted, optional
value at zero), `F = Φ(x_0, …, x_{h−1})` a cylinder with `|Φ| ≤ 1` and `a₀(v) = F(T^v a)`, and
suppose the ordinary progression means `b_{r,M}` of `a₀` exist for every `M ≥ 1` and `r`. Let
`P` be integer valued of degree `s ≥ 1`, nonnegative on positive integers. Then there is
`M₀ ≥ 1` (`M_R = M₀N_β^R`, `T_R = s!M_R`) such that

1. `C_R(b) → C(b)` uniformly in `b ≥ 0`;
2. in a unit base (`N_β = 1`) the finite reduced-class average already equals `C(b)`;
3. `sup_{b ≥ 0, I ⊂ [1, X]} |∑_{n ∈ I} Λ(n) a₀(P(n) + b) − |I|C(b)| ≤ K X^{1−η}` (this part uses
   Dirichlet GRH in the proof);
4. the normalized prime averages `π(X)⁻¹ ∑_{p ≤ X} a₀(P(p) + b)` converge to `C(b)` at a power
   rate, uniformly in `b`;
5. they extend to a continuous limit `Ψ` on `X_a`, `Ψ(T^b a) = C(b)`, uniformly on the entire
   orbit closure: `π(X)⁻¹ ∑_{p ≤ X} F(T^{P(p)}x) → Ψ(x)` and
   `∑_{n ∈ I} Λ(n) F(T^{P(n)}x) = |I|Ψ(x) + O(X^{1−η})`, uniformly in `x ∈ X_a`. -/
def FiniteStatePrimesCylCase1 : Prop :=
  ∀ β : ℝ, IsPisot β → (∀ m : ℤ, β ≠ m) →
  ∀ c : Fld β, 0 < (c : ℝ) →
  ∀ (S : Type) [Fintype S] [DecidableEq S] (A : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ)
    (dir : CReadDir) (z : Option ℂ),
  ∀ (h : ℕ) (Φ : (Fin h → ℂ) → ℂ), (∀ u, ‖Φ u‖ ≤ 1) →
  (∀ M : ℕ, 1 ≤ M → ∀ r : ZMod M,
    HasProgressionMean (cfprmCyl (creadSeq β (c : ℝ) A o dir z) Φ) M r) →
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree →
    (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
  ∃ M₀ : ℕ, 0 < M₀ ∧ ∃ C : ℕ → ℂ,
    TendstoUniformly
      (fun R b => cfprmCR (cfprmCyl (creadSeq β (c : ℝ) A o dir z) Φ) P M₀ (cfprmNβ β) R b)
      C atTop ∧
    (cfprmNβ β = 1 → ∀ R b : ℕ,
      cfprmCR (cfprmCyl (creadSeq β (c : ℝ) A o dir z) Φ) P M₀ (cfprmNβ β) R b = C b) ∧
    (∃ η K : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X → ∀ b m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
      ‖cfprmSum (cfprmCyl (creadSeq β (c : ℝ) A o dir z) Φ) P b m₁ m₂ -
          ((Finset.Icc m₁ m₂).card : ℂ) * C b‖ ≤ K * X ^ (1 - η)) ∧
    (∃ η K : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X → ∀ b : ℕ,
      ‖cfprmPrimeAvg (fun p => cfprmCyl (creadSeq β (c : ℝ) A o dir z) Φ
          (intEval P p + b).toNat) X - C b‖ ≤ K * X ^ (-η)) ∧
    (∃ Ψ : (ℕ → ℂ) → ℂ, ContinuousOn Ψ (cfprmClosure (creadSeq β (c : ℝ) A o dir z)) ∧
      (∀ b : ℕ, Ψ (cfprmShift b (creadSeq β (c : ℝ) A o dir z)) = C b) ∧
      ∃ η K : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X →
        ∀ x ∈ cfprmClosure (creadSeq β (c : ℝ) A o dir z),
          ‖cfprmPrimeAvg (fun p => cfprmObs Φ (cfprmShift (intEval P p).toNat x)) X - Ψ x‖ ≤
              K * X ^ (-η) ∧
          ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
            ‖∑ n ∈ Finset.Icc m₁ m₂, (ArithmeticFunction.vonMangoldt n : ℂ) *
                cfprmObs Φ (cfprmShift (intEval P n).toNat x) -
              ((Finset.Icc m₁ m₂).card : ℂ) * Ψ x‖ ≤ K * X ^ (1 - η))

/-- Paper: c:finite-state-primes, case 1, continuous observables, with master:C (iii) for a
constant `P`. Same sequences `a`. If the ordinary progression means exist for every cylinder,
then for every integer-valued `P` nonnegative on positive integers and every `F` continuous on
`X_a`, the prime averages `π(X)⁻¹ ∑_{p ≤ X} F(T^{P(p)}x)` converge uniformly on `X_a` to a
function `Ψ` continuous on `X_a`; for constant `P` the limit is `F(T^P x)`. -/
def FiniteStatePrimesContCase1 : Prop :=
  ∀ β : ℝ, IsPisot β → (∀ m : ℤ, β ≠ m) →
  ∀ c : Fld β, 0 < (c : ℝ) →
  ∀ (S : Type) [Fintype S] [DecidableEq S] (A : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ)
    (dir : CReadDir) (z : Option ℂ),
  (∀ (h : ℕ) (Φ : (Fin h → ℂ) → ℂ) (M : ℕ), 1 ≤ M → ∀ r : ZMod M,
    HasProgressionMean (cfprmCyl (creadSeq β (c : ℝ) A o dir z) Φ) M r) →
  ∀ P : Polynomial ℚ, IntegerValued P → (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
  ∀ F : (ℕ → ℂ) → ℂ, ContinuousOn F (cfprmClosure (creadSeq β (c : ℝ) A o dir z)) →
  ∃ Ψ : (ℕ → ℂ) → ℂ, ContinuousOn Ψ (cfprmClosure (creadSeq β (c : ℝ) A o dir z)) ∧
    (P.natDegree = 0 → ∀ x ∈ cfprmClosure (creadSeq β (c : ℝ) A o dir z),
      Ψ x = F (cfprmShift (intEval P 1).toNat x)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      ∀ x ∈ cfprmClosure (creadSeq β (c : ℝ) A o dir z),
        ‖cfprmPrimeAvg (fun p => F (cfprmShift (intEval P p).toNat x)) X - Ψ x‖ ≤ ε

/-- Paper: c:finite-state-primes, last sentence, with Lemma `c:primitive-means`: the
progression-mean assumption holds when the sequence `a` of case 1 is the infinite output
`π(v)` of a word morphism `π`, possibly erasing letters (not empty on every letter), applied to
a point `v` of a primitive substitution subshift. -/
def FiniteStatePrimesMeansCase1 : Prop :=
  ∀ β : ℝ, IsPisot β → (∀ m : ℤ, β ≠ m) →
  ∀ c : Fld β, 0 < (c : ℝ) →
  ∀ (S : Type) [Fintype S] [DecidableEq S] (A : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ)
    (dir : CReadDir) (z : Option ℂ),
  ∀ (𝒜 : Type) [Fintype 𝒜] [DecidableEq 𝒜] (τ : 𝒜 → List 𝒜), CPrimPrimitive τ →
  ∀ π : 𝒜 → List ℂ, (∃ l, π l ≠ []) → ∀ v : ℕ → 𝒜, CPrimSubshift τ v →
    CPrimIsOutput π v (creadSeq β (c : ℝ) A o dir z) →
    ∀ (h : ℕ) (Φ : (Fin h → ℂ) → ℂ) (M : ℕ), 1 ≤ M → ∀ r : ZMod M,
      HasProgressionMean (cfprmCyl (creadSeq β (c : ℝ) A o dir z) Φ) M r

/-- Paper: c:finite-state-primes ("Prime limits of finite-state cylinders"), case 1 of
Theorem `c:finite-state-orbit` (genuine greedy digits of `v/c`), the route to master:C (iii):
the cylinder part, the continuous part and the progression-mean clause. -/
def FiniteStatePrimesCase1 : Prop :=
  FiniteStatePrimesCylCase1 ∧ FiniteStatePrimesContCase1 ∧ FiniteStatePrimesMeansCase1

end GelfondSarnak.PisotNumeration
