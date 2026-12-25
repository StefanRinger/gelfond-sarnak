import GelfondSarnak.Arithmetic.WeightProgressions
import GelfondSarnak.GRH.Targets
import GelfondSarnak.Differencing.Interval
import GelfondSarnak.Automata.WindowContractionTheorem
import GelfondSarnak.Foundation.Defect

/-!
# Statements

This file contains the statements, formulated after the paper. Each `…Statement` is proved
without hypotheses by a theorem `…_holds`.

* `MasterAPartOneStatement`: Paper: `master:A` (i) (`sections/framework.tex`), as one
  declaration with the correlation hypothesis `eq:main-type-II` itself (not the norm form
  `TypeIIEstimate`). `MasterAPartOneExplicitStatement` is the same statement with the explicit
  constant `204800 · max C 1`; `MasterAStatement` collects (i), (ii), (iii).
* `ClassicalWeylLogStatement`: Paper: `a:classical-weyl-log` (`appendices/tools.tex`).
* `ClassicalPrimeMinorLeadingStatement`: Paper: `a:classical-prime-minor-leading`
  (`appendices/tools.tex`), all five weights, every `R ≥ 1`, the printed exponent
  `c_s = (16 s² 2^{2s+1})⁻¹`.
* `LinearMinorStatement`: Paper: `a:linear-minor` (`appendices/polynomial-twists.tex`),
  all five weights, exponent `1/32`, power `log⁸`, absolute constant.
* `TwoSlopesStatement`: Paper: `b:two-slopes` (`appendices/integer-window.tex`), in four
  parts: automaton entries with one slope (`c = d = 1`, `J' = 0`) and with two slopes, and
  scalar digit characters with one and with two slopes.

Conventions of the library: `e x = exp(2πix)` (`GelfondSarnak.e`), intervals `I ⊆ [X, 2X)` are
`Arithmetic.SummationInterval X`, the five weights are `Targets.ArithmeticWeight`, the readout
`⌊Q{x}⌋` is `windowReadout Q x`, the cube average `𝒜` with cube dimension `a = n + 1` is
`Automata.functionWindowCorrelation μ B n`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.ArithmeticTools

open scoped BigOperators ComplexConjugate
open MeasureTheory MeasureTheory.Measure
open GelfondSarnak.Arithmetic GelfondSarnak.Automata

universe u v

/-! ## `master:A` (i) -/

/-- Paper: `master:A` (i), hypothesis `eq:main-type-II`: "Suppose also that on each product
box `M,Y > U/2`, `X/4 < MY < 2X`, in both variable orders,
`∑_{M ≤ m₁,m₂ < 2M} |∑_{n ∈ J(m₁,m₂)} f(m₁n) \overline{f(m₂n)}| ≤ C M² Y E²`, where
`J(m₁,m₂) ⊆ [Y,2Y)` is any interval produced by the two product cutoffs."

The two product cutoffs of an interval `I ⊆ [X,2X)` give
`J(m₁,m₂) = {n ∈ [Y,2Y) : m₁n ∈ I, m₂n ∈ I}`. The box conditions are symmetric in `M, Y`, so
quantifying over all pairs `(M, Y)` contains both variable orders. The box lengths are natural
numbers (the integer boxes `[M,2M)`, `[Y,2Y)`); this only weakens the hypothesis. -/
def MainTypeIICorrelation (X U E C : ℝ) (f : ℕ → ℂ) : Prop :=
  ∀ interval : SummationInterval X, ∀ M Y : ℕ,
    U / 2 < (M : ℝ) → U / 2 < (Y : ℝ) →
    X / 4 < (M : ℝ) * (Y : ℝ) → (M : ℝ) * (Y : ℝ) < 2 * X →
      (∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M),
        ‖∑ n ∈ (Finset.Ico Y (2 * Y)).filter
            (fun n => m₁ * n ∈ interval.indices ∧ m₂ * n ∈ interval.indices),
          f (m₁ * n) * conj (f (m₂ * n))‖) ≤
        C * (M : ℝ) ^ 2 * (Y : ℝ) * E ^ 2

/-- The conclusion of `master:A` (i) for one sequence, with the constant `K` of the five-weight
bound displayed. First conjunct: all intervals `I ⊆ [X,2X)`. Second conjunct: the
intersection with every progression `a + dℤ`, `d ≥ 1`, under the linear-phase uniformity of
both hypotheses, "with the same constants". -/
def MasterAPartOneConclusion (X U E C K : ℝ) (f : ℕ → ℂ) : Prop :=
  (TypeIEstimate X U E C f → MainTypeIICorrelation X U E C f →
    (∀ interval : SummationInterval X,
      ‖weightedIntervalSum f interval .unit‖ ≤ C * X * E) ∧
    (∀ weight : Targets.ArithmeticWeight, weight ≠ .unit →
      ∀ interval : SummationInterval X,
        ‖weightedIntervalSum f interval weight‖ ≤ K * X * E * Real.log (2 * X) ^ 6)) ∧
  ((∀ θ : ℝ, TypeIEstimate X U E C (fun n => f n * e (θ * (n : ℝ)))) →
    (∀ θ : ℝ, MainTypeIICorrelation X U E C (fun n => f n * e (θ * (n : ℝ)))) →
    ∀ d : ℕ, 1 ≤ d → ∀ (a : ZMod d) (interval : SummationInterval X),
      ‖progressionWeightedIntervalSum f interval .unit d a‖ ≤ C * X * E ∧
      ∀ weight : Targets.ArithmeticWeight, weight ≠ .unit →
        ‖progressionWeightedIntervalSum f interval weight d a‖ ≤
          K * X * E * Real.log (2 * X) ^ 6)

/-- Paper: `master:A` (i) (`sections/framework.tex`): "Let `X ≥ 3`, `1 ≤ U ≤ X^{1/4}`,
`X^{-1/4} ≤ E ≤ 1`, and `|f| ≤ 1`. Suppose, uniformly on all `I ⊆ [X,2X)`,
`|∑_{n: mn ∈ I} f(mn)| ≤ C(X/m)E` (`1 ≤ m ≤ U²`). Suppose also [`eq:main-type-II`,
`MainTypeIICorrelation`]. Then `|∑_{n∈I} h(n)f(n)| ≪_C XE log⁶(2X)` (`h = μ, λ_L, Λ, 1_prime`).
For `h = 1` the bound is `CXE`. If the hypotheses are uniform after multiplication of `f(n)` by
every linear phase, the conclusion holds on the intersection with any progression, with the
same constants."

`≪_C` is read as: for every `C` there is `K`, chosen before `X, U, E, f` and the intervals.
The Type-I hypothesis is `Arithmetic.TypeIEstimate` (all `I ⊆ [X,2X)`, all `1 ≤ m ≤ U²`).
No condition `C ≥ 1` is imposed (the paper's master theorem has none). -/
def MasterAPartOneStatement : Prop :=
  ∀ C : ℝ, ∃ K : ℝ, 0 < K ∧
    ∀ (X U E : ℝ) (f : ℕ → ℂ),
      3 ≤ X → 1 ≤ U → U ≤ X ^ (1 / 4 : ℝ) → X ^ (-1 / 4 : ℝ) ≤ E → E ≤ 1 →
      (∀ n, ‖f n‖ ≤ 1) →
      MasterAPartOneConclusion X U E C K f

/-- `master:A` (i) with the explicit constant `K = 204800 · max C 1` (stronger than
`MasterAPartOneStatement`; the constant is the one of `Arithmetic.common_weight_transfer`,
transported to `C < 1` by monotonicity of both hypotheses in `C`). -/
def MasterAPartOneExplicitStatement : Prop :=
  ∀ (C X U E : ℝ) (f : ℕ → ℂ),
    3 ≤ X → 1 ≤ U → U ≤ X ^ (1 / 4 : ℝ) → X ^ (-1 / 4 : ℝ) ≤ E → E ≤ 1 →
    (∀ n, ‖f n‖ ≤ 1) →
    MasterAPartOneConclusion X U E C (204800 * max C 1) f

/-- Paper: `master:A` ("The following three interfaces hold."), as one declaration:
(i) `MasterAPartOneStatement`; (ii) `GRH.ProgressionEstimate` (`eq:main-grh`, `γ = 1/20000`,
proved as `MainTheorems.progressionEstimate`); (iii) `GRH.PolynomialTwistEstimate k` for every `k`
(`eq:main-polynomial-twist`, `ε_k` from `ε_0 = 1/20000`, `ε_k = ε_{k-1}/(1024 k² 4^k)`, proved as
`MainTheorems.polynomialTwistEstimate`). -/
def MasterAStatement : Prop :=
  MasterAPartOneStatement ∧ GRH.ProgressionEstimate ∧ ∀ k : ℕ, GRH.PolynomialTwistEstimate k

/-! ## Polynomial exponential sums with logarithmic losses -/

/-- Paper: `a:classical-weyl-log` (`appendices/tools.tex`), "Weyl's inequality with a
logarithmic loss": "Let `g ≥ 2` be a fixed integer, `X ≥ 2`, and let `f` be a real polynomial of
degree `g` with leading coefficient `α`. If `(a,r) = 1` and `|α − a/r| ≤ r^{-2}`, then, on any
interval of at most `X` consecutive integers,
`|∑_n e(f(n))| ≪_g X log^{C_g}(2X) (r^{-1} + X^{-1} + rX^{-g})^{2^{-g}}`."

The interval is `{start, …, start + length − 1}` with `length ≤ X` (`intervalSum`). The constants
`K` and `C_g` depend only on `g`. The polynomial is allowed to have `natDegree ≤ g`, with
`α = coeff g`; for `natDegree < g` the hypothesis forces `r = 1` and the bound is trivial, so this
only extends the statement. -/
def ClassicalWeylLogStatement : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ (K : ℝ) (Cg : ℕ), 0 < K ∧
    ∀ X : ℝ, 2 ≤ X → ∀ f : Polynomial ℝ, f.natDegree ≤ g →
      ∀ (a : ℤ) (r : ℕ), 1 ≤ r → Int.gcd a (r : ℤ) = 1 →
        |f.coeff g - (a : ℝ) / (r : ℝ)| ≤ 1 / (r : ℝ) ^ 2 →
        ∀ (start : ℤ) (length : ℕ), (length : ℝ) ≤ X →
          ‖intervalSum start length (fun n => e (f.eval (n : ℝ)))‖ ≤
            K * X * Real.log (2 * X) ^ Cg *
              (1 / (r : ℝ) + 1 / X + (r : ℝ) / X ^ g) ^ (1 / (2 : ℝ) ^ g)

/-- Paper: `a:classical-prime-minor-leading` (`appendices/tools.tex`), "Polynomial phases
at primes away from small denominators": "Fix an integer `s ≥ 2`. There are `c_s, C_s > 0` such
that the following holds. Let `X ≥ 3`, `R ≥ 1`, and let `f` be a real polynomial of degree `s`
with leading coefficient `α`. Suppose that no integers `a,b` satisfy `1 ≤ b ≤ R`,
`|α − a/b| ≤ R X^{-s}`. Then, on every interval `I ⊆ [X,2X)`,
`|∑_{n∈I} h(n) e(f(n))| ≪_s X log^{C_s}(2X) R^{-c_s}` (`h = 1, μ, λ_L, Λ, 1_prime`). All
coefficients may vary with `X`. One may take `c_s = (16 s² 2^{2s+1})^{-1}`, with an enlarged
`C_s`."

Stated with the printed value of `c_s` (the strongest of the two readings); `C_s` and the
implied constant depend only on `s`. As in `ClassicalWeylLogStatement`, `natDegree ≤ s` with
`α = coeff s` (for `natDegree < s` the hypothesis fails at `a = 0`, `b = 1`). -/
def ClassicalPrimeMinorLeadingStatement : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∃ (K : ℝ) (Cs : ℕ), 0 < K ∧
    ∀ X : ℝ, 3 ≤ X → ∀ R : ℝ, 1 ≤ R →
      ∀ f : Polynomial ℝ, f.natDegree ≤ s →
        (¬ ∃ a b : ℤ, 1 ≤ b ∧ (b : ℝ) ≤ R ∧ |f.coeff s - (a : ℝ) / (b : ℝ)| ≤ R / X ^ s) →
        ∀ (interval : SummationInterval X) (weight : Targets.ArithmeticWeight),
          ‖∑ n ∈ interval.indices, (weight.value n : ℂ) * e (f.eval (n : ℝ))‖ ≤
            K * X * Real.log (2 * X) ^ Cs *
              R ^ (-(1 / (16 * (s : ℝ) ^ 2 * (2 : ℝ) ^ (2 * s + 1))))

/-- Paper: `a:linear-minor` (`appendices/polynomial-twists.tex`), "The linear minor arcs":
"Let `X ≥ 3`, `R ≥ 2` and `α ∈ ℝ`. Suppose there are no integers `a,b` with `1 ≤ b ≤ R` and
`|α − a/b| ≤ R/X`. Uniformly for intervals `I ⊆ [X,2X)`,
`|∑_{n∈I} h(n) e(αn)| ≪ X log⁸(2X) R^{-1/32}`, `h ∈ {1, μ, λ_L, Λ, 1_prime}`. The constant is
absolute." -/
def LinearMinorStatement : Prop :=
  ∃ K : ℝ, 0 < K ∧
    ∀ X : ℝ, 3 ≤ X → ∀ R : ℝ, 2 ≤ R → ∀ α : ℝ,
      (¬ ∃ a b : ℤ, 1 ≤ b ∧ (b : ℝ) ≤ R ∧ |α - (a : ℝ) / (b : ℝ)| ≤ R / X) →
      ∀ (interval : SummationInterval X) (weight : Targets.ArithmeticWeight),
        ‖∑ n ∈ interval.indices, (weight.value n : ℂ) * e (α * (n : ℝ))‖ ≤
          K * X * Real.log (2 * X) ^ 8 * R ^ (-(1 / 32 : ℝ))

/-! ## `b:two-slopes` -/

/-- Paper: `b:two-slopes`, the product
`B(x) = ∏_{j<J} F_j(cx + β_j) ∏_{j<J'} F'_j(dx + β'_j)`. The entry `F` of a label is a function
`table` of the readout `⌊Q{y}⌋` (`windowReadout Q y`); the point `x` of the Haar model is read on
the circle through `embedding`, so `cx + β` is `c · rep(ι x) + β` modulo one. -/
def twoSlopeProduct {G : Type*} [AddCommGroup G] (embedding : G →+ UnitAddCircle)
    (Q c d : ℕ) {J J' : ℕ} (table : Fin J → ℕ → ℂ) (table' : Fin J' → ℕ → ℂ)
    (β : Fin J → ℝ) (β' : Fin J' → ℝ) (x : G) : ℂ :=
  (∏ j, table j (windowReadout Q ((c : ℝ) * circleRepresentative (embedding x) + β j))) *
    ∏ j, table' j (windowReadout Q ((d : ℝ) * circleRepresentative (embedding x) + β' j))

/-- Paper: `b:two-slopes`, the conclusion `E[1_E 𝒜(B)] ≪ Q^{-ζ}` for fixed tables, cube
dimension `a = n + 1` and `Q = q^ℓ`, in the form of `Automata.finite_state_window_contraction`:
"The underlying group may be the circle or the grid `Q^{-1}ℤ/ℤ`, both with normalized Haar
measure." Here the group is any probability Haar model with a measurable homomorphism to the
circle that realizes the grid `Q^{-1}ℤ/ℤ` (the circle and `ZMod Q` are instances). "The offsets
and event `E` can have any joint law satisfying `Pr(E, ⌊Q{β_j}⌋ = v) ≪ 1/Q`
(`1 ≤ j < J`, `0 ≤ v < Q`). There is no assumption on `β'_j`." The reference label `F_0` is
`selected`, with offset `β_selected = 0`; the marginal constant is `C`, and the bound is linear
in `max 1 C`. The offsets `β_j` are random variables (measurable); nothing is assumed on `β'`. -/
def TwoSlopesTableBound (n q ℓ c d : ℕ) (hq : 2 ≤ q) {J J' : ℕ} (selected : Fin J)
    (table : Fin J → ℕ → ℂ) (table' : Fin J' → ℕ → ℂ) (ζ K : ℝ) : Prop :=
  ∀ (Group : Type u) [AddCommGroup Group] [MeasurableSpace Group]
    [MeasurableAdd Group] [MeasurableAdd₂ Group]
    (measure : Measure Group) [IsProbabilityMeasure measure] [IsAddLeftInvariant measure]
    (embedding : Group →+ UnitAddCircle), Measurable embedding →
    ∀ shift : Fin (q ^ ℓ) → Group,
      (∀ k, embedding (shift k) = (((k.val : ℝ) / (q ^ ℓ : ℕ) : ℝ) : UnitAddCircle)) →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (E : Set Ω)
      (β : Ω → Fin J → ℝ) (β' : Ω → Fin J' → ℝ),
      (∀ ω, β ω selected = 0) → (∀ j, Measurable (fun ω => β ω j)) →
      ∀ C : ℝ, (∀ j, j ≠ selected → OriginalMarginalBound P E
        (fun ω => windowOffsetResidues (pow_pos (by omega : 0 < q) ℓ) (β ω) j) C) →
      (∫ ω in E, functionWindowCorrelation measure
          (twoSlopeProduct embedding (q ^ ℓ) c d table table' (β ω) (β' ω)) n ∂P) ≤
        max 1 C * K * ((q : ℝ) ^ ℓ) ^ (-ζ)

/-- Paper: `b:two-slopes` for automaton entries, uniformly in the window length `ℓ` and in
the entries: "Here `F_0` is centred, other entries may be ordinary or centred, and any entries
may be conjugated." Each label `j` carries its own automaton `M j` with frame `F j` (slope `c`)
or `M' j`, `F' j` (slope `d`); the entry is `ResetFrame.windowEntryTable` (centred flag,
conjugation parity, tracked entering and exiting pair, `q`-word of length `ℓ`). The entering
image is a genuine image (`∃ word, image univ word = U`), as in
`Automata.finite_state_window_contraction`. -/
def AutomatonTwoSlopesBound {q : ℕ} (hq : 2 ≤ q) {J J' : ℕ}
    {S : Fin J → Type} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
    {M : ∀ j, Automaton q (S j)} (F : ∀ j, ResetFrame (M j))
    {S' : Fin J' → Type} [∀ j, Fintype (S' j)] [∀ j, DecidableEq (S' j)]
    {M' : ∀ j, Automaton q (S' j)} (F' : ∀ j, ResetFrame (M' j))
    (selected : Fin J) (n c d : ℕ) (ζ K : ℝ) : Prop :=
  ∀ (ℓ : ℕ) (centered : Fin J → Bool), centered selected = true →
    ∀ (parity : Fin J → ℕ) (incoming outgoing : ∀ j, Automaton.ImageState (S := S j)),
    (∀ j, ∃ word, (M j).image Finset.univ word = (incoming j).val.1) →
    ∀ (centered' : Fin J' → Bool) (parity' : Fin J' → ℕ)
      (incoming' outgoing' : ∀ j, Automaton.ImageState (S := S' j)),
    (∀ j, ∃ word, (M' j).image Finset.univ word = (incoming' j).val.1) →
    TwoSlopesTableBound.{u, v} n q ℓ c d hq selected
      (fun j => (F j).windowEntryTable hq (centered j) (parity j) (incoming j) (outgoing j) ℓ)
      (fun j => (F' j).windowEntryTable hq (centered' j) (parity' j) (incoming' j)
        (outgoing' j) ℓ)
      ζ K

/-- Paper: `b:two-slopes` for scalar digit characters `χ_w(⌊Q{y}⌋)` (`digitCharacter q w`),
uniformly in the window length `ℓ`. Conjugated characters are the characters of `-w`. -/
def ScalarTwoSlopesBound (q : ℕ) (hq : 2 ≤ q) {J J' : ℕ}
    (w : Fin J → ℕ → ℝ) (w' : Fin J' → ℕ → ℝ) (selected : Fin J) (n c d : ℕ) (ζ K : ℝ) :
    Prop :=
  ∀ ℓ : ℕ, TwoSlopesTableBound.{u, v} n q ℓ c d hq selected
    (fun j => digitCharacter q (w j)) (fun j => digitCharacter q (w' j)) ζ K

/-- The slope conditions of the two-slope case of `b:two-slopes`: "integers `c > d ≥ 1` prime
to `q` with `(c,d) = 1`" and "every prime factor of `c` is required to exceed `p₀`". -/
def TwoSlopesAdmissible (q p₀ c d : ℕ) : Prop :=
  d < c ∧ 1 ≤ d ∧ Nat.Coprime c q ∧ Nat.Coprime d q ∧ Nat.Coprime c d ∧
    ∀ l : ℕ, l.Prime → l ∣ c → p₀ < l

/-- Paper: `b:two-slopes` (`appendices/integer-window.tex`), "One or two slopes", automaton
entries: "Fix `a`, a base `q` and a finite list of automata and labels. Either take `c = d = 1`
and `J' = 0`, or take integers `c > d ≥ 1` prime to `q` with `(c,d) = 1`. In the second case
there is a fixed threshold `p₀`, depending only on `a,q`, the automata and the numbers of labels
(not on `c,d,Q`), such that every prime factor of `c` is required to exceed `p₀`. […] one has
`E[1_E 𝒜(B)] ≪ Q^{-ζ}` for some `ζ > 0` depending on the fixed data including `c,d`."

Quantifier order: cube dimension `a = n + 1`, base, numbers of labels `J ≥ 1` (through
`selected : Fin J`) and `J' ≥ 0`, automata with their frames, then `p₀`, then `c, d`, then
`ζ, K`, then (inside `AutomatonTwoSlopesBound`) `ℓ`, the entries, the Haar model, the offset law,
the event and the marginal constant. The case `n = 0` (`a = 1`) is included. -/
def TwoSlopesAutomatonStatement : Prop :=
  ∀ (n q : ℕ) (hq : 2 ≤ q) (J J' : ℕ)
    (S : Fin J → Type) [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
    (M : ∀ j, Automaton q (S j)) (F : ∀ j, ResetFrame (M j))
    (S' : Fin J' → Type) [∀ j, Fintype (S' j)] [∀ j, DecidableEq (S' j)]
    (M' : ∀ j, Automaton q (S' j)) (F' : ∀ j, ResetFrame (M' j)) (selected : Fin J),
    (J' = 0 → ∃ ζ K : ℝ, 0 < ζ ∧ 0 < K ∧
      AutomatonTwoSlopesBound.{u, v} hq F F' selected n 1 1 ζ K) ∧
    (∃ p₀ : ℕ, ∀ c d : ℕ, TwoSlopesAdmissible q p₀ c d →
      ∃ ζ K : ℝ, 0 < ζ ∧ 0 < K ∧
        AutomatonTwoSlopesBound.{u, v} hq F F' selected n c d ζ K)

/-- Paper: `b:two-slopes`, last sentence: "The same result holds if all entries are scalar
digit characters and `F_0` is active." Active means `Γ(w) > 0` (`carryDefect`,
`appendices/integer-local.tex`); the digit weights satisfy `w(0) = 0`. The threshold `p₀`
depends only on `a, q, J, J'` (there are no automata), the weights come after `p₀`; `ζ, K` may
depend on the weights. -/
def TwoSlopesScalarStatement : Prop :=
  ∀ (n q : ℕ) (hq : 2 ≤ q) (J J' : ℕ) (selected : Fin J),
    (J' = 0 → ∀ (w : Fin J → ℕ → ℝ) (w' : Fin J' → ℕ → ℝ),
      (∀ j, w j 0 = 0) → 0 < carryDefect q (w selected) →
      ∃ ζ K : ℝ, 0 < ζ ∧ 0 < K ∧ ScalarTwoSlopesBound.{u, v} q hq w w' selected n 1 1 ζ K) ∧
    (∃ p₀ : ℕ, ∀ c d : ℕ, TwoSlopesAdmissible q p₀ c d →
      ∀ (w : Fin J → ℕ → ℝ) (w' : Fin J' → ℕ → ℝ),
        (∀ j, w j 0 = 0) → (∀ j, w' j 0 = 0) → 0 < carryDefect q (w selected) →
        ∃ ζ K : ℝ, 0 < ζ ∧ 0 < K ∧ ScalarTwoSlopesBound.{u, v} q hq w w' selected n c d ζ K)

/-- Paper: `b:two-slopes`, the complete lemma: automaton entries and scalar digit characters,
one slope and two slopes. -/
def TwoSlopesStatement : Prop :=
  TwoSlopesAutomatonStatement.{u, v} ∧ TwoSlopesScalarStatement.{u, v}

end GelfondSarnak.ArithmeticTools
