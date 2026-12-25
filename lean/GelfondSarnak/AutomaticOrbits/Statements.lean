import GelfondSarnak.PisotNumeration.CXStmtConcl
import GelfondSarnak.Automata.ArithmeticTestCriterion
import GelfondSarnak.Automata.AutomaticWordCounts
import GelfondSarnak.Automata.Primitive
import GelfondSarnak.Foundation.Defect
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Topology.Homeomorph.Defs

/-!
# Automatic sequences in integer bases: statements

Paper, `sections/integer.tex` §`b:automatic-statements` and
Appendix `appendices/integer-automata.tex`, `appendices/integer-fixed.tex`.

This file contains only definitions. The statements are proved in the other files of this directory
(`MainUnconditional.lean`, `AperiodicHolds.lean`, `NormalFinal.lean`, `CompareFinal.lean`, …).

## Objects

* `AutPres`: a presentation of an automatic sequence in the sense of the paper ("the output of a
  finite deterministic automaton on the usual representation of the argument, with one fixed
  direction of reading. The output alphabets are finite."): a base `q ≥ 2`, a finite state type,
  an automaton, a reading direction (`PisotNumeration.CReadDir`: `lowFirst` reads `Automata.lsdDigits`,
  `highFirst` is `Automaton.msdState`) and an output `State → ℂ`. No reachability, padding or
  normal-form condition is imposed. The output alphabet is the finite image of `out`.
* `AutPres.seq p : ℕ → ℂ`: the sequence. `tupleSeq pres`: the tuple `(a_1, …, a_t)`.
* `IsAutTupleImage a`: `a = ι ∘ (a_1, …, a_t)` for a finite tuple of automatic sequences in
  arbitrary bases (no coprimality, no independence) and an arbitrary encoding
  `ι : (Fin t → ℂ) → ℂ`. For `ι` injective on the finite joint alphabet the coordinatewise map
  `x ↦ ι ∘ x` is a shift-commuting homeomorphism from the tuple orbit closure `X_a`
  (`tupleOrbClosure`) onto `cfOrbClosure (ι ∘ a)` (statement `AutTupleEncodingStatement`), so
  continuous observables, cylinders, prefixes and the oscillation `osc_f` correspond exactly. A
  non-injective `ι` gives a factor of `X_a`; the statements for it follow from the injective case.
  Hence the forms of `PisotNumeration/CXStmtConcl.lean` (`CXStmtOrbQualW`, `CXStmtOrbQual`,
  `CXStmtOrbPower`, `CXStmtPrmCyl`, `CXStmtPrmCont`) state the paper's tuple theorems faithfully.
* `autStructuredMean F hq o y = V_A(y) = ν_y(A)`: the orbit mean of the structured law
  (`b:aut-decomposition`) of an LSD automaton with frame `F` and output row `o`.

## Main statements (Section 3)

* `AutomaticOrbitStatement`: Theorem `thm:automatic-orbit`.
* `AutomaticRateStatement`: Corollary `cor:automatic-rate`.
* `AutomaticPrimeStatement`: Theorem `thm:automatic-prime`.
* `AutomaticPrimeRateStatement`: Corollary `cor:automatic-prime-rate`.
* `AperiodicOrbitStatement`: Theorem `b:aperiodic-orbit`.
* Forms uniform with Theorem C (consequences/strengthenings, see their docstrings):
  `AutomaticOrbitPowerStatement` (fixed cylinders with progressions and twists; an addition beyond
  the paper's `cor:automatic-rate`), `AutPrimitiveCylMeansStatement`.

## Appendix statements

* `AutomaticNormalityStatement`: `b:automatic-normality`.
* `ZOneComparisonStatement`: `b:z1-comparison`.
* `ZOneOneAStatement`: `b:z1-one-a`.
* `FixedDilationCorrelationStatement`: `b:fixed-dilation-correlation`.
* `IntegerConversionStatement`: `b:integer-conversion` (tuples in dependent bases included).
* `ZOneHighStatement`: `b:z1-high`.
* `ZOneCylinderStatement`: `b:z1-cylinder`.
* Intermediate statements from the paper's text without a separate label:
  `AutNormalFormStatement` (the LSD convention of §`b:automatic-structure`),
  `AutCylinderStatement` (cylinder sequences are automatic, proof of `thm:automatic-prime`),
  `TwoEndsShiftStatement` (§`b:two-ends`),
  `AutTupleEncodingStatement` (faithfulness of the encoding).

Proved elsewhere in the library (not restated): `b:z1-pull`
(`Automata.rational_polynomial_shifted_pullback`), `b:finite-window`
(`Automata.finite_state_window_contraction`), `b:aut-comparison`
(`AutomataComparison.allInputs_automaticComparisonConclusion`), `b:aut-progressions`
(`Automata.ResetFrame.automatic_progressions`), `b:aut-primitive-means`
(`Automata.Automaton.PrimitivePresentation.progression_means`), the finiteness of the
unrestricted test (`Automata.ResetFrame.uniformArithmeticTests_iff_finite`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open Classical Filter Topology
open GelfondSarnak.Automata GelfondSarnak.PisotNumeration GelfondSarnak.Targets
open scoped BigOperators ComplexConjugate

/-! ## Automatic sequences -/

/-- Paper: §`b:automatic-statements` ("This means the output of a finite deterministic
automaton on the usual representation of the argument, with one fixed direction of reading. The
output alphabets are finite."). A presentation: base `q ≥ 2`, finite state set, automaton,
reading direction, output map into `ℂ` (its image, the alphabet, is finite). -/
structure AutPres where
  q : ℕ
  q_ge_two : 2 ≤ q
  State : Type
  [fintypeState : Fintype State]
  [decEqState : DecidableEq State]
  machine : Automaton q State
  dir : CReadDir
  out : State → ℂ

attribute [instance] AutPres.fintypeState AutPres.decEqState

/-- The digit zero of the base of a presentation. -/
def AutPres.zeroDigit (p : AutPres) : Fin p.q := ⟨0, by have := p.q_ge_two; omega⟩

/-- Paper: §`b:automatic-statements`. The automatic sequence of a presentation: the output
after reading the canonical base-`q` representation (empty at zero, no leading zeros) from the
least significant end (`lowFirst`, `Automaton.lsdOutput`) or from the most significant end
(`highFirst`, `Automaton.msdOutput`). -/
def AutPres.seq (p : AutPres) (n : ℕ) : ℂ :=
  match p.dir with
  | .lowFirst => p.machine.lsdOutput p.q_ge_two p.out n
  | .highFirst => p.machine.msdOutput p.q_ge_two p.out n

/-- The tuple `a(n) = (a_1(n), …, a_t(n))` of a finite family of presentations. -/
def tupleSeq {t : ℕ} (pres : Fin t → AutPres) (n : ℕ) : Fin t → ℂ := fun i => (pres i).seq n

/-- Paper: §`b:automatic-statements` ("Let `a = (a_1, …, a_t)`, where `a_i` is automatic to
the integer base `q_i ≥ 2`"). A complex sequence that encodes a finite tuple of automatic
sequences in arbitrary integer bases through some map `ι` of the joint alphabet. See
`AutTupleEncodingStatement` for the faithfulness of the encoding. -/
def IsAutTupleImage (a : ℕ → ℂ) : Prop :=
  ∃ (t : ℕ) (pres : Fin t → AutPres) (ι : (Fin t → ℂ) → ℂ),
    a = fun n => ι (tupleSeq pres n)

/-- The one-sided orbit closure `X_a` of a tuple-valued sequence in `ℕ → (Fin t → ℂ)` (product
topology), with the left shift. -/
def tupleOrbClosure {t : ℕ} (τ : ℕ → Fin t → ℂ) : Set (ℕ → Fin t → ℂ) :=
  closure (Set.range fun b : ℕ => fun i : ℕ => τ (b + i))

/-- Paper: §`b:automatic-statements` (faithfulness of the encoding used in this file). For a
tuple of automatic sequences and an encoding `ι` that is injective on the finite joint alphabet,
composition with `ι` is a homeomorphism of the tuple orbit closure `X_a` onto the orbit closure
`cfOrbClosure (ι ∘ a)` of the encoded sequence (it visibly commutes with the shift). -/
def AutTupleEncodingStatement : Prop :=
  ∀ (t : ℕ) (pres : Fin t → AutPres) (ι : (Fin t → ℂ) → ℂ),
    Set.InjOn ι (Set.range (tupleSeq pres)) →
    ∃ e : tupleOrbClosure (tupleSeq pres) ≃ₜ cfOrbClosure (fun n => ι (tupleSeq pres n)),
      ∀ x : tupleOrbClosure (tupleSeq pres),
        ((e x : cfOrbClosure (fun n => ι (tupleSeq pres n))) : ℕ → ℂ) =
          fun i => ι ((x : ℕ → Fin t → ℂ) i)

/-- Paper: `b:aperiodic-orbit`, §`b:z1-scalar` ("strongly" means `a(qn+r) = a(n)a(r)` for
`0 ≤ r < q`). Strong `q`-multiplicativity. It forces `g(0) ∈ {0, 1}`, and `g(0) = 0` only for
`g ≡ 0`; the paper's normalization `a(0) = 1` excludes only this trivial case. -/
def StronglyQMultiplicative (q : ℕ) (g : ℕ → ℂ) : Prop :=
  ∀ n d : ℕ, d < q → g (q * n + d) = g n * g d

/-- Pairwise multiplicative independence of a finite list of bases: `q_i^m = q_j^n` with
`i ≠ j` only for `m = n = 0`. -/
def MulIndependentBases {t : ℕ} (q : Fin t → ℕ) : Prop :=
  ∀ i j : Fin t, i ≠ j → ∀ m n : ℕ, q i ^ m = q j ^ n → m = 0 ∧ n = 0

/-- Pairwise multiplicative dependence of a finite list of bases. -/
def MulDependentBases {t : ℕ} (q : Fin t → ℕ) : Prop :=
  ∀ i j : Fin t, ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧ q i ^ m = q j ^ n

/-- Paper: `b:aut-decomposition`. The structured output `V_A(y) = ν_y(A)`: the mean of the
output row `o` under the padded structured law of the LSD automaton `M` with frame `F`. -/
def autStructuredMean {q : ℕ} {S : Type} [Fintype S] [DecidableEq S] {M : Automaton q S}
    (F : ResetFrame M) (hq : 2 ≤ q) (o : S → ℂ) (y : ℕ) : ℂ :=
  F.paddedWordMean hq ⟨0, by omega⟩ o (lsdDigits hq y)

/-- Paper: `b:aut-decomposition`. The balanced output `C_A = A − V_A`. -/
def autBalanced {q : ℕ} {S : Type} [Fintype S] [DecidableEq S] {M : Automaton q S}
    (F : ResetFrame M) (hq : 2 ≤ q) (o : S → ℂ) (y : ℕ) : ℂ :=
  M.lsdOutput hq o y - autStructuredMean F hq o y

/-! ## Section 3: the main statements -/

/-- Paper: Theorem `thm:automatic-orbit` ("Uniform polynomial orthogonality"). Let `a` be
a finite tuple of automatic sequences in arbitrary integer bases ("with no coprimality or
independence condition"), `X_a` its one-sided orbit closure and `P` a fixed polynomial mapping the
positive integers to `ℕ₀` (constant and affine `P` included). For every continuous
`f : X_a → ℂ`, `sup_{x ∈ X_a} sup_{I ⊂ [1,X]} |∑_{n ∈ I} μ(n) f(T^{P(n)}x)| = o_f(X)`, and the
same with Liouville's function. In the form `CXStmtOrbQualW cxstmtMLWeight` of Theorem C:
for every `ε > 0` there is `X₀` with `|∑_{m₁ ≤ n ≤ m₂} u(n) F(T^{P(n)}x)| ≤ εX` for `X ≥ X₀`,
`x ∈ X_a`, `1 ≤ m₁`, `m₂ ≤ X`, `u ∈ {μ, λ}`. (`P` integer valued on `ℕ` is equivalent to integer
valued on the positive integers.) -/
def AutomaticOrbitStatement : Prop :=
  ∀ a : ℕ → ℂ, IsAutTupleImage a → CXStmtOrbQualW cxstmtMLWeight a

/-- Paper: Corollary `cor:automatic-rate` ("Using Dirichlet GRH"; GRH is proved in Lean,
`Unconditional.grhDirichlet`). There are `κ, η, C > 0` depending only on the presentations and
`P` such that for `X ≥ 2` and every `f` the supremum of Theorem `thm:automatic-orbit` (over
`x ∈ X_a`, intervals `I ⊂ [1,X]`, and `u ∈ {μ, λ}`) is at most
`C‖f‖_∞ X^{1−η} + X osc_f(⌊X^κ⌋)`, where
`osc_f(H) = sup{|f(x) − f(y)| : x, y ∈ X_a, x_{[0,H)} = y_{[0,H)}}`.

Formalization: `‖f‖_∞` and `osc_f(⌊X^κ⌋)` are replaced by arbitrary upper bounds `M` and `ω`
(equivalent: take `M = ‖f‖_∞`, `ω = osc_f`). Continuity of `f` is not assumed (a harmless
strengthening; the bound only uses `M` and `ω`). The constants may depend on the encoding `ι`,
which is equivalent since `ι` is fixed with the tuple. -/
def AutomaticRateStatement : Prop :=
  ∀ a : ℕ → ℂ, IsAutTupleImage a →
  ∀ P : Polynomial ℚ, IntegerValued P → (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
  ∃ κ η C : ℝ, 0 < κ ∧ 0 < η ∧ 0 < C ∧
    ∀ X : ℝ, 2 ≤ X → ∀ f : (ℕ → ℂ) → ℂ, ∀ M ω : ℝ,
      (∀ x ∈ cfOrbClosure a, ‖f x‖ ≤ M) →
      (∀ x ∈ cfOrbClosure a, ∀ y ∈ cfOrbClosure a,
        (∀ j : ℕ, j < ⌊X ^ κ⌋₊ → x j = y j) → ‖f x - f y‖ ≤ ω) →
      ∀ x ∈ cfOrbClosure a, ∀ u : ArithmeticWeight, (u = .moebius ∨ u = .liouville) →
      ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
        ‖∑ n ∈ Finset.Icc m₁ m₂, (u.value n : ℂ) * f (cfOrbShift (intEval P n).toNat x)‖ ≤
          C * M * X ^ (1 - η) + X * ω

/-- Addition to Corollary `cor:automatic-rate` (form `CXStmtOrbPower` of Theorem C (ii)): for
every fixed cylinder `F = Φ(x_0, …, x_{h−1})`, every `P` as above and every twist degree `k`, a
power saving `C X^{1−η}` for `∑_{n ∈ I ∩ 𝒫} u(n) e(Q₀(n)) F(T^{P(n)}x)`, uniformly in `x ∈ X_a`,
`u ∈ {μ, λ}`, intervals, arithmetic progressions and real polynomials `Q₀` of degree `≤ k`. For
trivial progression and zero twist this is the cylinder case of Corollary `cor:automatic-rate`;
the progressions and twists are not stated in the paper for automatic sequences (they follow
from `b:z1-comparison`, which has them, and `MainTheorems.polynomialTwistEstimate`). -/
def AutomaticOrbitPowerStatement : Prop :=
  ∀ a : ℕ → ℂ, IsAutTupleImage a → CXStmtOrbPower a

/-- Paper: Theorem `thm:automatic-prime` ("Prime means"). Let `P` be nonconstant and `a` a
single scalar automatic sequence all of whose limiting conditional means `b_{r,R}` on the
progressions `r mod R` exist ("the sum over that progression is divided by its number of
indices"; `Automata.HasProgressionMean`). Then for `x ∈ X_a` there is a constant `c_x` with
`∑_{n ≤ X} Λ(n) x_{P(n)} = X c_x + o(X)`, the error uniform in `x`. For a primitive presentation
("a strongly connected presentation reading from the most significant end whose initial state is
fixed by zero", `Automaton.PrimitivePresentation`) the same holds for every fixed continuous
observable `f(T^{P(n)}x)`, with a possibly different `c_x(f)`, again uniformly in `x`. -/
def AutomaticPrimeStatement : Prop :=
  (∀ p : AutPres, (∀ R : ℕ, 1 ≤ R → ∀ r : ZMod R, HasProgressionMean p.seq R r) →
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree →
      (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
    ∃ c : (ℕ → ℂ) → ℂ, ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      ∀ x ∈ cfOrbClosure p.seq,
        ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) *
            x (intEval P n).toNat - (X : ℂ) * c x‖ ≤ ε * X) ∧
  (∀ p : AutPres, p.dir = .highFirst → p.machine.PrimitivePresentation →
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree →
      (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
    ∀ F : (ℕ → ℂ) → ℂ, ContinuousOn F (cfOrbClosure p.seq) →
    ∃ c : (ℕ → ℂ) → ℂ, ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      ∀ x ∈ cfOrbClosure p.seq,
        ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) *
            F (cfOrbShift (intEval P n).toNat x) - (X : ℂ) * c x‖ ≤ ε * X)

/-- Paper: Corollary `cor:automatic-prime-rate` ("Using Dirichlet GRH"). Under the
hypotheses of Theorem `thm:automatic-prime` the errors for the coordinate (general `a` with
existing `b_{r,R}`) and for fixed cylinders (primitive `a`) are `O(X^{1−η})`, uniformly in `x`;
the sum over primes without logarithmic weights has main term `π(X) c_x(f)` and error
`O(X^{1−η'}/log X)`, for fixed cylinders and for the coordinate. One exponent `η` is used for
both errors (take the minimum). -/
def AutomaticPrimeRateStatement : Prop :=
  (∀ p : AutPres, (∀ R : ℕ, 1 ≤ R → ∀ r : ZMod R, HasProgressionMean p.seq R r) →
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree →
      (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
    ∃ c : (ℕ → ℂ) → ℂ, ∃ η K : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X → ∀ x ∈ cfOrbClosure p.seq,
      ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) *
          x (intEval P n).toNat - (X : ℂ) * c x‖ ≤ K * X ^ (1 - η) ∧
      ‖∑ n ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, x (intEval P n).toNat -
          (primeCount ⌊X⌋₊ : ℂ) * c x‖ ≤ K * X ^ (1 - η) / Real.log X) ∧
  (∀ p : AutPres, p.dir = .highFirst → p.machine.PrimitivePresentation →
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree →
      (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
    ∀ (h : ℕ) (Φ : (Fin h → ℂ) → ℂ),
    ∃ c : (ℕ → ℂ) → ℂ, ∃ η K : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X → ∀ x ∈ cfOrbClosure p.seq,
      ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) *
          cfOrbCyl Φ (cfOrbShift (intEval P n).toNat x) - (X : ℂ) * c x‖ ≤ K * X ^ (1 - η) ∧
      ‖∑ n ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
          cfOrbCyl Φ (cfOrbShift (intEval P n).toNat x) -
          (primeCount ⌊X⌋₊ : ℂ) * c x‖ ≤ K * X ^ (1 - η) / Real.log X)

/-- Paper: proof of `thm:automatic-prime`, primitive part, with `b:aut-primitive-means`: every
cylinder sequence `v ↦ Φ(a(v), …, a(v+h−1))` of a primitive presentation has a limiting mean on
every fixed progression. -/
def AutPrimitiveCylMeansStatement : Prop :=
  ∀ p : AutPres, p.dir = .highFirst → p.machine.PrimitivePresentation →
    ∀ (h : ℕ) (Φ : (Fin h → ℂ) → ℂ) (M : ℕ), 1 ≤ M → ∀ r : ZMod M,
      HasProgressionMean (cfprmCyl p.seq Φ) M r

/-- Paper: Theorem `b:aperiodic-orbit`. (a) For a finite tuple of automatic sequences in
arbitrary integer bases, (b) for a single bounded strongly `q`-multiplicative sequence with its
compact disc alphabet (the orbit closure in `ℂ^ℕ` equals the one in `D^ℕ`, `D` the closed disc),
every aperiodic bounded multiplicative `u` (multiplicative on coprime pairs; mean zero on every
fixed progression, `Morphic.ProgressionAperiodic`, which includes boundedness), every fixed `P`
mapping the positive integers to `ℕ₀` and every continuous `f`:
`sup_{x ∈ X_a, I ⊂ [1,X]} |∑_{n ∈ I} u(n) f(T^{P(n)}x)| = o_{u,f}(X)` (form `CXStmtOrbQual`).
The paper's proof does not use GRH; in Lean the proved GRH may be used. -/
def AperiodicOrbitStatement : Prop :=
  (∀ a : ℕ → ℂ, IsAutTupleImage a → CXStmtOrbQual a) ∧
  (∀ q : ℕ, 2 ≤ q → ∀ g : ℕ → ℂ, Morphic.BoundedSeq g → StronglyQMultiplicative q g →
    CXStmtOrbQual g)

/-! ## Appendix: normality criterion `b:automatic-normality` -/

/-- All nonconstant coefficients of a real polynomial are rational. -/
def RationalNonconstantCoeffs (P : Polynomial ℝ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → ∃ r : ℚ, P.coeff i = r

/-- Paper: `b:aut-test-data` and the paragraph before `b:automatic-normality`. A test with low
word `w = [d]_L` (`d = lsdWordValue low`, `L = |low|`) and value class `t` is required unless the
input is a polynomial whose nonconstant coefficients are all rational and no integer `n` has
`⌊F(n)⌋ ≡ d + q^L t (mod D q^L)` (`D = F.incrementOrder`). For all other inputs (some irrational
nonconstant coefficient, or a power `λx^c`) every test is required. -/
def AutTestRequired {q : ℕ} {S : Type} [Fintype S] [DecidableEq S] {M : Automaton q S}
    (F : ResetFrame M) (hq : 2 ≤ q) (input : AdmissibleInput) (low : List (Fin q))
    (valueClass : ℕ) : Prop :=
  match input with
  | .polynomial P _ _ => RationalNonconstantCoeffs P →
      ∃ n : ℤ, ⌊P.eval (n : ℝ)⌋ ≡ ((lsdWordValue low + q ^ low.length * valueClass : ℕ) : ℤ)
        [ZMOD ((F.incrementOrder hq * q ^ low.length : ℕ) : ℤ)]
  | .power _ _ _ _ _ => True

/-- Paper: `b:automatic-normality` (i). Every required law `b:aut-test` is uniform on the
alphabet. The laws are `ResetFrame.arithmeticTestLaw` (nonempty low word with minimal image,
target minimal image `U'`, length class `e`, value class `t`). -/
def RequiredTestsUniform {q : ℕ} {S A : Type} [Fintype S] [DecidableEq S] [Fintype A]
    {M : Automaton q S} (F : ResetFrame M) (hq : 2 ≤ q) (input : AdmissibleInput)
    (output : S → A) : Prop :=
  ∀ low : List (Fin q), low ≠ [] → ∀ hlow : M.MinimalImage (M.image Finset.univ low),
  ∀ target : ResetFrame.Image (M := M), ∀ lengthClass valueClass : ℕ,
    AutTestRequired F hq input low valueClass → ∀ letter : A,
      (F.arithmeticTestLaw hq output low hlow target lengthClass valueClass).mass letter =
        (Fintype.card A : ℝ)⁻¹

/-- Paper: `b:automatic-normality` (ii) (`primeStarts = false`) and (iii) (`true`): every fixed
word of `a(⌊F(n)⌋)` at the starts `n` (resp. primes `p`), positions `n, n+1, …`, has the uniform
limiting frequency `m^{−l}`. -/
def AutWordsNormal {q : ℕ} {S A : Type} [Fintype S] [DecidableEq S] [Fintype A]
    (M : Automaton q S) (hq : 2 ≤ q) (input : AdmissibleInput) (output : S → A)
    (primeStarts : Bool) : Prop :=
  ∀ (l : ℕ) (word : Fin l → A),
    Tendsto (fun N : ℕ => (automaticWordCount (M := M) hq input output word N primeStarts : ℝ) /
      (if primeStarts then (primeCount N : ℝ) else (N : ℝ))) atTop
      (𝓝 (uniformWordDensity A l))

/-- Paper: `b:automatic-normality` ("Normality criterion"). One LSD machine in the convention
of §`b:automatic-structure` (all states reachable, output invariant under high zero padding),
alphabet of size `m ≥ 2`, input `F` a real polynomial of degree `≥ 2` with positive leading
coefficient or `λx^c` with `c > 1` nonintegral (`Targets.AdmissibleInput`), and any frame:

1. (i) ⇔ (ii) ⇔ (iii);
2. when they hold, the counts of a word of length `l` are `N m^{−l} + O(N^{1−η_l})` and
   `π(N) m^{−l} + O(N^{1−η_l}/log N)`;
3. the unrestricted tests are equivalent to uniform letter frequencies of the original sequence
   on every fixed infinite progression;
4. the unrestricted condition is finite (reachable minimal pairs, finite lists `t, e, U'`). -/
def AutomaticNormalityStatement : Prop :=
  ∀ (q : ℕ) (hq : 2 ≤ q) (S A : Type) [Fintype S] [DecidableEq S] [Fintype A]
    (M : Automaton q S) (F : ResetFrame M) (output : S → A),
    2 ≤ Fintype.card A → (∀ s : S, M.Reachable s) →
    (∀ s : S, output (M.step ⟨0, by omega⟩ s) = output s) →
    ∀ input : AdmissibleInput,
      (RequiredTestsUniform F hq input output ↔ AutWordsNormal M hq input output false) ∧
      (RequiredTestsUniform F hq input output ↔ AutWordsNormal M hq input output true) ∧
      (RequiredTestsUniform F hq input output →
        ∀ l : ℕ, ∃ η C : ℝ, 0 < η ∧ ∀ N : ℕ, 2 ≤ N → ∀ word : Fin l → A,
          |(automaticWordCount (M := M) hq input output word N false : ℝ) -
              (N : ℝ) * uniformWordDensity A l| ≤ C * (N : ℝ) ^ (1 - η) ∧
          |(automaticWordCount (M := M) hq input output word N true : ℝ) -
              (primeCount N : ℝ) * uniformWordDensity A l| ≤
            C * (N : ℝ) ^ (1 - η) / Real.log N) ∧
      (F.UniformArithmeticTests hq output ↔ UniformProgressionLetters M hq output) ∧
      (F.UniformArithmeticTests hq output ↔ F.UniformFiniteArithmeticTests hq output)

/-! ## Appendix: translated comparisons and digit characters -/

/-- Paper: Proposition `b:z1-comparison` ("Translation-uniform comparison"). Pairwise
multiplicatively independent bases `q_a`, one fixed LSD automaton `A_a` with frame in each, `P`
nonconstant integer valued with positive leading coefficient (`s = deg P ≥ 1`, affine included),
`B₀ > 0` and a twist degree `k`. With `y_a = P(n) + b_a`, `b_a ∈ ℤ`, `|b_a| ≤ X^{B₀}`, on the set
where all `y_a ≥ 0`, the difference `∏_a A_a(y_a) − ∏_a V_{A_a}(y_a)` summed against any of the
five weights `1, μ, Λ, λ, 1_prime` on any interval in `[1, X]` and any progression, with any
polynomial phase of degree `≤ k` inserted, is `O(X^{1−η})`, uniformly in the shifts, the output
rows of modulus at most one (invariant under high zero padding, the convention of
§`b:automatic-structure`) and the progression. Second part: a single active scalar digit
character `χ_w` in one base (`w 0 = 0`, `Γ(w) = carryDefect q w > 0`) has the same bound without
subtraction. -/
def ZOneComparisonStatement : Prop :=
  (∀ (t : ℕ) (q : Fin t → ℕ) (hq : ∀ a, 2 ≤ q a), MulIndependentBases q →
    ∀ (S : Fin t → Type) [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)]
      (M : ∀ a, Automaton (q a) (S a)) (F : ∀ a, ResetFrame (M a)),
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∀ B₀ : ℝ, 0 < B₀ → ∀ k : ℕ,
    ∃ η C : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X →
      ∀ b : Fin t → ℤ, (∀ a, |((b a : ℤ) : ℝ)| ≤ X ^ B₀) →
      ∀ o : ∀ a, S a → ℂ, (∀ a s, ‖o a s‖ ≤ 1) →
      (∀ a s, o a ((M a).step ⟨0, by have := hq a; omega⟩ s) = o a s) →
      ∀ w : ArithmeticWeight, ∀ cut : ProgressionCut, cut.upper ≤ X →
      ∀ Q : Polynomial ℝ, Q.natDegree ≤ k →
        ‖∑ n ∈ (cut.indices ⌊X⌋₊).filter (fun n => ∀ a, 0 ≤ intEval P n + b a),
            (w.value n : ℂ) * eR (Q.eval (n : ℝ)) *
              (∏ a, (M a).lsdOutput (hq a) (o a) (intEval P n + b a).toNat -
                ∏ a, autStructuredMean (F a) (hq a) (o a) (intEval P n + b a).toNat)‖ ≤
          C * X ^ (1 - η)) ∧
  (∀ q : ℕ, 2 ≤ q → ∀ wt : ℕ → ℝ, wt 0 = 0 → 0 < carryDefect q wt →
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∀ B₀ : ℝ, 0 < B₀ → ∀ k : ℕ,
    ∃ η C : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X → ∀ b : ℤ, |(b : ℝ)| ≤ X ^ B₀ →
      ∀ w : ArithmeticWeight, ∀ cut : ProgressionCut, cut.upper ≤ X →
      ∀ Q : Polynomial ℝ, Q.natDegree ≤ k →
        ‖∑ n ∈ (cut.indices ⌊X⌋₊).filter (fun n => 0 ≤ intEval P n + b),
            (w.value n : ℂ) * eR (Q.eval (n : ℝ)) *
              digitCharacter q wt (intEval P n + b).toNat‖ ≤ C * X ^ (1 - η))

/-- Paper: `b:fixed-dilation-correlation`, the product `𝓑(n)`: the distinguished factor
`C_{A_*}(P(n) + b_*)` times, for each other base, either the ordinary output `A_a(P(n) + b_a)` or
the finite-state output `V_{A_a}(P(n) + b_a)` (selected by `structured a`), and zero as soon as
one argument is negative. -/
def fdProduct {t : ℕ} {q : Fin t → ℕ} (hq : ∀ a, 2 ≤ q a) {S : Fin t → Type}
    [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)] {M : ∀ a, Automaton (q a) (S a)}
    (F : ∀ a, ResetFrame (M a)) (sel : Fin t) (structured : Fin t → Bool)
    (o : ∀ a, S a → ℂ) (P : Polynomial ℚ) (b : Fin t → ℤ) (n : ℕ) : ℂ :=
  if ∀ a, 0 ≤ intEval P n + b a then
    autBalanced (F sel) (hq sel) (o sel) (intEval P n + b sel).toNat *
      ∏ a ∈ Finset.univ.erase sel,
        (if structured a then autStructuredMean (F a) (hq a) (o a) (intEval P n + b a).toNat
          else (M a).lsdOutput (hq a) (o a) (intEval P n + b a).toNat)
  else 0

/-- The digit character `χ_w(y)` at an integer argument, zero at negative arguments. -/
def digitCharZ (q : ℕ) (wt : ℕ → ℝ) (y : ℤ) : ℂ :=
  if 0 ≤ y then digitCharacter q wt y.toNat else 0

/-- Paper: Proposition `b:fixed-dilation-correlation`. Pairwise multiplicatively independent
bases, one fixed LSD automaton per base, one distinguished centred factor `C_{A_*}`, all other
factors ordinary automatic outputs (`A_a` or `V_{A_a}`), `P` integer valued of degree `s ≥ 1` with
positive leading coefficient, shifts `|b_a| ≤ X^{B₀}`. There is a fixed `p₀` such that for fixed
primes `p > p' > p₀` and some `η_{p,p'} > 0`,
`sup_{I ⊂ [1,X], θ ∈ ℝ} |∑_{n ∈ I} 𝓑(pn) conj(𝓑(p'n)) e(θn)| ≪_{p,p'} X^{1−η_{p,p'}}`, uniformly
over all allowed shifts and output rows (of modulus at most one, padding invariant). Second part:
the same for a single active scalar digit character in place of the product. -/
def FixedDilationCorrelationStatement : Prop :=
  (∀ (t : ℕ) (q : Fin t → ℕ) (hq : ∀ a, 2 ≤ q a), MulIndependentBases q →
    ∀ (S : Fin t → Type) [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)]
      (M : ∀ a, Automaton (q a) (S a)) (F : ∀ a, ResetFrame (M a)) (sel : Fin t),
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∀ B₀ : ℝ, 0 < B₀ →
    ∃ p₀ : ℕ, ∀ p p' : ℕ, p.Prime → p'.Prime → p₀ < p' → p' < p →
      ∃ η C : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X →
        ∀ b : Fin t → ℤ, (∀ a, |((b a : ℤ) : ℝ)| ≤ X ^ B₀) →
        ∀ o : ∀ a, S a → ℂ, (∀ a s, ‖o a s‖ ≤ 1) →
        (∀ a s, o a ((M a).step ⟨0, by have := hq a; omega⟩ s) = o a s) →
        ∀ structured : Fin t → Bool, ∀ θ : ℝ, ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
          ‖∑ n ∈ Finset.Icc m₁ m₂, fdProduct hq F sel structured o P b (p * n) *
              conj (fdProduct hq F sel structured o P b (p' * n)) * eR (θ * n)‖ ≤
            C * X ^ (1 - η)) ∧
  (∀ q : ℕ, 2 ≤ q → ∀ wt : ℕ → ℝ, wt 0 = 0 → 0 < carryDefect q wt →
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∀ B₀ : ℝ, 0 < B₀ →
    ∃ p₀ : ℕ, ∀ p p' : ℕ, p.Prime → p'.Prime → p₀ < p' → p' < p →
      ∃ η C : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X → ∀ b : ℤ, |(b : ℝ)| ≤ X ^ B₀ →
        ∀ θ : ℝ, ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
          ‖∑ n ∈ Finset.Icc m₁ m₂, digitCharZ q wt (intEval P (p * n) + b) *
              conj (digitCharZ q wt (intEval P (p' * n) + b)) * eR (θ * n)‖ ≤
            C * X ^ (1 - η))

/-- Paper: Theorem `b:z1-one-a` (strongly multiplicative digit functions). For a bounded
strongly `q`-multiplicative `g` (alphabet with the topology of the closed disc): the conclusion of
Theorem `thm:automatic-orbit` holds on `X_g`; for each fixed polynomial `obs` in finitely many
coordinates `x_0, …, x_{h−1}` and their complex conjugates the error is `O(X^{1−η})` (Dirichlet
GRH, proved), uniformly in `x ∈ X_g`, intervals `I ⊂ [1,X]` and `u ∈ {μ, λ}`. -/
def ZOneOneAStatement : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ g : ℕ → ℂ, Morphic.BoundedSeq g → StronglyQMultiplicative q g →
    CXStmtOrbQualW cxstmtMLWeight g ∧
    ∀ P : Polynomial ℚ, IntegerValued P → (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
    ∀ (h : ℕ) (obs : MvPolynomial (Fin h ⊕ Fin h) ℂ),
    ∃ η C : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X → ∀ x ∈ cfOrbClosure g,
      ∀ u : ArithmeticWeight, (u = .moebius ∨ u = .liouville) →
      ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
        ‖∑ n ∈ Finset.Icc m₁ m₂, (u.value n : ℂ) *
            MvPolynomial.eval (Sum.elim (fun j : Fin h => cfOrbShift (intEval P n).toNat x j)
              (fun j : Fin h => conj (cfOrbShift (intEval P n).toNat x j))) obs‖ ≤
          C * X ^ (1 - η)

/-! ## Appendix: finite approximations and orbit points -/

/-- Paper: §`b:automatic-structure`, first paragraph ("Every automatic sequence admits this
convention"): every automatic sequence (either reading direction) is the least-significant-first
output of an automaton in the same base all of whose states are reachable and whose output is
invariant under a zero step at every state (high zero padding does not change the output). -/
def AutNormalFormStatement : Prop :=
  ∀ p : AutPres, ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (M : Automaton p.q S)
    (o : S → ℂ), (∀ s : S, M.Reachable s) ∧ (∀ s : S, o (M.step p.zeroDigit s) = o s) ∧
      ∀ n : ℕ, M.lsdOutput p.q_ge_two o n = p.seq n

/-- Paper: proof of `thm:automatic-prime` ("Its cylinder sequence is automatic by simultaneous
low-first addition of the fixed integers `0, …, H−1`"): every cylinder sequence
`v ↦ Φ(a(v), …, a(v+h−1))` of an automatic sequence is automatic in the same base. -/
def AutCylinderStatement : Prop :=
  ∀ p : AutPres, ∀ (h : ℕ) (Φ : (Fin h → ℂ) → ℂ),
    ∃ p' : AutPres, p'.q = p.q ∧ p'.seq = cfprmCyl p.seq Φ

/-- Paper: Lemma `b:integer-conversion` ("Small representatives"). For a tuple of automatic
sequences in pairwise multiplicatively dependent integer bases (a single sequence included)
there is `C` such that for every `H ≥ 1` every length-`H` factor of a point of the orbit closure
already occurs in the sequence at a position `b ≤ CH`. -/
def IntegerConversionStatement : Prop :=
  ∀ (t : ℕ) (pres : Fin t → AutPres), MulDependentBases (fun i => (pres i).q) →
    ∃ C : ℕ, ∀ H : ℕ, 1 ≤ H → ∀ x ∈ tupleOrbClosure (tupleSeq pres),
      ∃ b : ℕ, b ≤ C * H ∧ ∀ i : ℕ, i < H → tupleSeq pres (b + i) = x i

/-- Paper: Lemma `b:z1-high` ("High digits"). Fix `C > 0` and `0 ≤ b ≤ CX^s`. Pad the
nonnegative `y = P(n) + b`, `n ≤ X`, to a length `W` with `q^W` above all of them and
`q^W ≤ c₁X^s`. If a collection `E` of high `l`-digit words occupies relative length
`σ = |E|/q^l`, the number of `n ∈ [1, X]` whose high word lies in `E` is
`≪ X(σ + q^l/X)^{1/s} + q^l`. -/
def ZOneHighStatement : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree →
    0 < P.leadingCoeff → ∀ Cb c₁ : ℝ, 0 < Cb → 0 < c₁ →
  ∃ K : ℝ, ∀ X : ℝ, 1 ≤ X → ∀ b : ℤ, 0 ≤ b → (b : ℝ) ≤ Cb * X ^ P.natDegree →
    ∀ W : ℕ, (∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X → intEval P n + b < (q : ℤ) ^ W) →
      (q : ℝ) ^ W ≤ c₁ * X ^ P.natDegree →
    ∀ l : ℕ, l ≤ W → ∀ E : Finset ℕ, E ⊆ Finset.range (q ^ l) →
      (((Finset.Icc 1 ⌊X⌋₊).filter fun n => 0 ≤ intEval P n + b ∧
          (intEval P n + b).toNat / q ^ (W - l) ∈ E).card : ℝ) ≤
        K * (X * ((E.card : ℝ) / (q : ℝ) ^ l + (q : ℝ) ^ l / X) ^ ((P.natDegree : ℝ)⁻¹) +
          (q : ℝ) ^ l)

/-- Paper: Lemma `b:z1-cylinder` ("One transformation for a long cylinder"). For an LSD
automaton with padding-invariant output and `1 ≤ H ≤ q^{l/4}`, the fixed finite automatic output
`A^♯(y) = (o(δ_{[y]}(s)))_{s ∈ 𝒮}` (outputs from all starting states; automatic by the product
construction) satisfies: for all but `O(q^{(1−ε)l})` residues `r mod q^l` the block
`a(y), …, a(y+H−1)` for `y ≡ r (mod q^l)` is a function of `A^♯(y)` alone, depending on
`r, l, H`. Here `ε > 0` depends only on the automaton. -/
def ZOneCylinderStatement : Prop :=
  ∀ (q : ℕ) (hq : 2 ≤ q) (S : Type) [Fintype S] [DecidableEq S] (M : Automaton q S)
    (o : S → ℂ), (∀ s : S, o (M.step ⟨0, by omega⟩ s) = o s) →
    ∃ ε K : ℝ, 0 < ε ∧ ∀ l H : ℕ, 1 ≤ H → H ^ 4 ≤ q ^ l →
      ∃ bad : Finset ℕ, bad ⊆ Finset.range (q ^ l) ∧
        (bad.card : ℝ) ≤ K * (q : ℝ) ^ ((1 - ε) * (l : ℝ)) ∧
        ∀ r : ℕ, r < q ^ l → r ∉ bad → ∃ Ψ : (S → ℂ) → (Fin H → ℂ),
          ∀ y : ℕ, y % q ^ l = r →
            (fun j : Fin H => M.lsdOutput hq o (y + j)) =
              Ψ (fun s : S => o (M.run (lsdDigits hq y) s))

/-- Paper: §`b:two-ends` ("Two ends"), with Lemmas `b:z1-pull` and `b:z1-high`. For a fixed
LSD automaton with frame, `P` nonconstant integer valued with positive leading coefficient and
shifts `0 ≤ b ≤ C_b X^s`, there are a modulus `R(l) ≪ q^l` (in the paper `R(l) = B D q^l`), a
fixed `δ > 0` and `K` such that for `q^{2l} ≤ X` the structured output `V_A(P(n) + b)` agrees,
outside at most `K(Xq^{−δl} + X(q^l/X)^{1/s} + q^l)` inputs `n ∈ [1, X]`, with a function of
modulus `≤ 1` that is a combination of at most `Kq^l` interval indicators with coefficients
depending only on `n mod R(l)` and bounded by one ("constant on intersections of a progression
modulo `BDq^l` and a high-cylinder interval in `n`"). Uniform in `b` and in the output rows. -/
def TwoEndsShiftStatement : Prop :=
  ∀ (q : ℕ) (hq : 2 ≤ q) (S : Type) [Fintype S] [DecidableEq S] (M : Automaton q S)
    (F : ResetFrame M),
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
  ∀ Cb : ℝ, 0 < Cb →
  ∃ (R : ℕ → ℕ) (δ K : ℝ), 0 < δ ∧ (∀ l, 1 ≤ R l ∧ (R l : ℝ) ≤ K * (q : ℝ) ^ l) ∧
    ∀ X : ℝ, 2 ≤ X → ∀ l : ℕ, (q : ℝ) ^ (2 * l) ≤ X →
    ∀ b : ℤ, 0 ≤ b → (b : ℝ) ≤ Cb * X ^ P.natDegree →
    ∀ o : S → ℂ, (∀ s, ‖o s‖ ≤ 1) → (∀ s : S, o (M.step ⟨0, by omega⟩ s) = o s) →
    ∃ (m : ℕ) (J : Fin m → ℕ × ℕ) (c : Fin m → ZMod (R l) → ℂ),
      (m : ℝ) ≤ K * (q : ℝ) ^ l ∧ (∀ i r, ‖c i r‖ ≤ 1) ∧
      (∀ n : ℕ, ‖∑ i, (if (J i).1 ≤ n ∧ n ≤ (J i).2 then c i (n : ZMod (R l)) else 0)‖ ≤ 1) ∧
      ((((Finset.Icc 1 ⌊X⌋₊).filter fun n => 0 ≤ intEval P n + b ∧
          autStructuredMean F hq o (intEval P n + b).toNat ≠
            ∑ i, (if (J i).1 ≤ n ∧ n ≤ (J i).2 then c i (n : ZMod (R l)) else 0)).card : ℝ) ≤
        K * (X * (q : ℝ) ^ (-(δ * l)) + X * ((q : ℝ) ^ l / X) ^ ((P.natDegree : ℝ)⁻¹) +
          (q : ℝ) ^ l))

end GelfondSarnak.AutomaticOrbits
