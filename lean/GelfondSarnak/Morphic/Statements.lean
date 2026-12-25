import GelfondSarnak.Morphic.Words
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.GCD
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Liouville

/-!
# The statements of Theorem D (Appendix E, `app:morphic`)

Arithmetic conventions (`master:D`) and the statements of `d:main`, `d:block`, `d:mobius` and
`master:D`. The propositions are proved in `GelfondSarnak.Morphic.Master`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology
open scoped BigOperators ComplexConjugate

/-- Multiplicativity on relatively prime positive arguments (Appendix E,
`master:D`: complete multiplicativity is never required). This is the same
proposition as `TwoPointCorrelations.Multiplicative` of the ordinary two-point
correlation manuscript (see `GelfondSarnak.MorphicInputs.OAI`). -/
def CoprimeMultiplicative (g : ℕ → ℂ) : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → g (m * n) = g m * g n

/-- A bounded arithmetic function. -/
def BoundedSeq (g : ℕ → ℂ) : Prop := ∃ C : ℝ, ∀ n, ‖g n‖ ≤ C

/-- The ordinary progression sum `∑_{1 ≤ n ≤ N, n ≡ a mod q} g(n)`. -/
def progressionSum (g : ℕ → ℂ) (q : ℕ) (a : ℤ) (N : ℕ) : ℂ :=
  ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD q]), g n

/-- Paper: master:D. A bounded `g` is progression-aperiodic if its
ordinary mean vanishes on every fixed progression:
`N⁻¹ ∑_{1 ≤ n ≤ N, n ≡ a (q)} g(n) → 0` for every fixed `q ≥ 1`, `a ∈ ℤ`. -/
def ProgressionAperiodic (g : ℕ → ℂ) : Prop :=
  BoundedSeq g ∧ ∀ q : ℕ, 1 ≤ q → ∀ a : ℤ,
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * progressionSum g q a N) atTop (𝓝 0)

/-- Paper: master:D. Uniform linear orthogonality, uniform in the point
`x ∈ X_w`, in the interval `I = [a,b] ⊆ [1,N]` with integer endpoints, and in an
additional nonnegative shift `s` of the orbit:
`sup_{x,s,I} |∑_{n∈I} g(n) F(T^{Dn+s} x)| = o(N)`. -/
def UniformLinearOrthogonality (P : MorphicPresentation) (D : ℕ)
    (F : C(P.OrbitClosure, ℂ)) (g : ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ (x : P.OrbitClosure) (s a b : ℕ),
    1 ≤ a → b ≤ N →
      ‖∑ n ∈ Finset.Icc a b, g n * F (P.orbitShift^[D * n + s] x)‖ ≤ ε * N

/-- The same uniform bound for an observable on a topological factor `(Y, S)`. -/
def FactorUniformLinearOrthogonality {Y : Type*} [TopologicalSpace Y] (S : Y → Y)
    (D : ℕ) (G : C(Y, ℂ)) (g : ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ (y : Y) (s a b : ℕ), 1 ≤ a → b ≤ N →
    ‖∑ n ∈ Finset.Icc a b, g n * G (S^[D * n + s] y)‖ ≤ ε * N

/-! ### Partitions into intervals

A partition of `[1,N]` into intervals is encoded by the finite set of left
endpoints; it contains `1` when `N ≥ 1`. The block with left endpoint `a` is
`[a, a⁺)`, where `a⁺` is the next left endpoint, or `N+1`. This is a bijective
encoding of partitions of `[1,N]` into intervals, and the number of intervals
is the cardinality of the set of left endpoints. -/

/-- The left endpoint following `a`, or `N + 1`. -/
def nextStart (S : Finset ℕ) (N a : ℕ) : ℕ :=
  if h : (S.filter (fun s => a < s)).Nonempty then (S.filter (fun s => a < s)).min' h
  else N + 1

/-- `S` is the set of left endpoints of a partition of `[1,N]` into intervals. -/
def IsIntervalPartitionStarts (S : Finset ℕ) (N : ℕ) : Prop :=
  S ⊆ Finset.Icc 1 N ∧ (1 ≤ N → 1 ∈ S)

/-- The block `[a, a⁺)` of the partition with left endpoint `a`. -/
def block (S : Finset ℕ) (N a : ℕ) : Finset ℕ := Finset.Ico a (nextStart S N a)

/-- Paper: d:two-point. Fixed-lag ordinary two-point correlations of the
array `b_N`: for every fixed `h ≥ 1`, `∑_{n ≤ N} b_N(n+h) conj(b_N(n)) = o(N)`. -/
def TwoPointCondition (b : ℕ → ℕ → ℂ) : Prop :=
  ∀ h : ℕ, 1 ≤ h → Tendsto (fun N : ℕ =>
    (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, b N (n + h) * conj (b N n)) atTop (𝓝 0)

/-- Paper: d:block-eq. For every sequence of partitions `𝓘_N` of `[1,N]` into
`J_N = o(N)` intervals,
`∑_{I=[a_I,b_I]∈𝓘_N} sup_x |∑_{n∈I} b_N(n) F(T^{D(n-a_I)} x)| = o(N)`.
The supremum over `x` on each block is expressed by an arbitrary choice
`x : ℕ → X_w` of one point per left endpoint, uniformly in the choice; this is
equivalent to the sum of the suprema. -/
def BlockOrthogonality (P : MorphicPresentation) (D : ℕ) (F : C(P.OrbitClosure, ℂ))
    (b : ℕ → ℕ → ℂ) : Prop :=
  ∀ starts : ℕ → Finset ℕ, (∀ N, IsIntervalPartitionStarts (starts N) N) →
    Tendsto (fun N : ℕ => ((starts N).card : ℝ) / N) atTop (𝓝 0) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ x : ℕ → P.OrbitClosure,
      ∑ a ∈ starts N, ‖∑ n ∈ block (starts N) N a,
          b N n * F (P.orbitShift^[D * (n - a)] (x a))‖ ≤ ε * N

/-- The Möbius function as a complex arithmetic function. -/
def mobiusC (n : ℕ) : ℂ := (ArithmeticFunction.moebius n : ℂ)

/-- The Liouville function as a complex arithmetic function. -/
def liouvilleC (n : ℕ) : ℂ := (ArithmeticFunction.liouville n : ℂ)

/-- Ordinary orthogonality `∑_{n ≤ N} u(n) m(n) = o(N)` of two sequences. -/
def SequenceOrthogonal (u m : ℕ → ℂ) : Prop :=
  Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, u n * m n) atTop (𝓝 0)

end

end GelfondSarnak.Morphic
