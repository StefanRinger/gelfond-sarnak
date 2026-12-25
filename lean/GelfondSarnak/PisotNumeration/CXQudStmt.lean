import GelfondSarnak.PisotNumeration.CXQudDefs
import GelfondSarnak.PisotNumeration.CFOrbStatement
import GelfondSarnak.PisotNumeration.CFPrmStatement

/-!
# Theorem C (ii), (iii) for complete finite quadratic-unit expansions: statements

Paper, Main Theorem `master:C` (ii) and (iii) (`sections/pisot.tex`), for "a fixed finite-state
output, read in either direction, [...] on a complete finite quadratic-unit expansion" ("High zero
padding is suppressed, and a value at zero may be prescribed"); Appendix `pisot.tex`, proof of
Theorem `c:full-automata`, paragraph "Quadratic units": "This fixed automaton on genuine
nonnegative digits gives the full-word output, including sign labels. Theorem
`c:finite-state-orbit` applies, including its stronger qualitative assertion for ordinary
aperiodic weights; its prime theorem applies when ordinary progression means exist."

The sequences are `a = cxqudSeq q A o dir z` (`CXQudDefs.lean`): `q` a quadratic unit of either
norm (Section `c:quadratic-units`), `A` an arbitrary finite automaton with output `o` on the
full-word alphabet (digits with the sign of their index, and the radix marker), reading the
complete word of `v` in the direction `dir`, with an optional prescribed value `z` at zero. The
three propositions have exactly the shape of the case-1 propositions, with
`creadSeq β c A o dir z` replaced by `cxqudSeq q A o dir z` and `N_β` by `N_β = cfprmNβ q.β`:

* `QuadUnitOrbit`: the power estimate eq:main-pisot-orbit (as `FiniteStateOrbitCase1`);
* `QuadUnitOrbitQual`: the qualitative clause for bounded multiplicative weights with mean zero on
  every progression and continuous observables (as `FiniteStateOrbitQualCase1`);
* `QuadUnitPrimes = QuadUnitPrimesCyl ∧ QuadUnitPrimesCont ∧ QuadUnitPrimesMeans`: the prime
  limits of `c:finite-state-primes` (as `FiniteStatePrimesCase1`).

This file contains only definitions.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata GelfondSarnak.Targets Filter Topology

/-- Paper: master:C (ii) (eq:main-pisot-orbit) for complete finite quadratic-unit expansions.
For every quadratic unit `q` (either norm), every automaton `A` with output `o` reading the
complete word of `v` in either direction (high zeros suppressed, optional value `z` at zero),
every cylinder `F = Φ(x_0, …, x_{h−1})`, every integer-valued `P` nonnegative on the positive
integers and every degree `k` there are `η > 0` and `C` with
`|∑_{n ∈ I ∩ 𝒫} u(n) e(Q₀(n)) F(T^{P(n)}x)| ≤ C X^{1−η}` for `X ≥ 2`, uniformly in `x ∈ X_a`,
`u ∈ {μ, λ}`, intervals and progressions in `[1, X]` and real `Q₀` of degree `≤ k`. -/
def QuadUnitOrbit : Prop :=
  ∀ q : CQuadData,
  ∀ (S : Type) [Fintype S] [DecidableEq S] (A : Automaton (2 * (⌊q.β⌋₊ + 1) + 1) S)
    (o : S → ℂ) (dir : CReadDir) (z : Option ℂ),
  ∀ (h : ℕ) (Φ : (Fin h → ℂ) → ℂ),
  ∀ P : Polynomial ℚ, IntegerValued P → (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
  ∀ k : ℕ,
    ∃ η C : ℝ, 0 < η ∧
      ∀ X : ℝ, 2 ≤ X → ∀ x ∈ cfOrbClosure (cxqudSeq q A o dir z),
      ∀ u : ArithmeticWeight, (u = .moebius ∨ u = .liouville) →
      ∀ cut : ProgressionCut, cut.upper ≤ X →
      ∀ Q₀ : Polynomial ℝ, Q₀.natDegree ≤ k →
        ‖∑ n ∈ cut.indices ⌊X⌋₊, (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) *
            cfOrbCyl Φ (cfOrbShift (intEval P n).toNat x)‖ ≤ C * X ^ (1 - η)

/-- Paper: master:C (ii) (qualitative clause) for complete finite quadratic-unit expansions.
Same sequences. For every bounded `u` multiplicative on coprime arguments with mean zero on every
fixed progression and every `F` continuous on `X_a`, the untwisted normalized sums tend to zero
uniformly in `x ∈ X_a` and intervals `[m₁, m₂] ⊂ [1, X]`. -/
def QuadUnitOrbitQual : Prop :=
  ∀ q : CQuadData,
  ∀ (S : Type) [Fintype S] [DecidableEq S] (A : Automaton (2 * (⌊q.β⌋₊ + 1) + 1) S)
    (o : S → ℂ) (dir : CReadDir) (z : Option ℂ),
  ∀ P : Polynomial ℚ, IntegerValued P → (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
  ∀ u : ℕ → ℂ, Morphic.CoprimeMultiplicative u → Morphic.ProgressionAperiodic u →
  ∀ F : (ℕ → ℂ) → ℂ, ContinuousOn F (cfOrbClosure (cxqudSeq q A o dir z)) →
  ∀ ε : ℝ, 0 < ε →
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ x ∈ cfOrbClosure (cxqudSeq q A o dir z),
      ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
        ‖∑ n ∈ Finset.Icc m₁ m₂, u n * F (cfOrbShift (intEval P n).toNat x)‖ ≤ ε * X

/-- Paper: master:C (iii) and c:finite-state-primes (cylinder part) for complete finite
quadratic-unit expansions, with the moduli `M_R = M₀N_β^R` (`N_β = 1` for a unit). The body is
that of `FiniteStatePrimesCylCase1` with `creadSeq β c A o dir z` replaced by
`cxqudSeq q A o dir z`. -/
def QuadUnitPrimesCyl : Prop :=
  ∀ q : CQuadData,
  ∀ (S : Type) [Fintype S] [DecidableEq S] (A : Automaton (2 * (⌊q.β⌋₊ + 1) + 1) S)
    (o : S → ℂ) (dir : CReadDir) (z : Option ℂ),
  ∀ (h : ℕ) (Φ : (Fin h → ℂ) → ℂ), (∀ u, ‖Φ u‖ ≤ 1) →
  (∀ M : ℕ, 1 ≤ M → ∀ r : ZMod M,
    HasProgressionMean (cfprmCyl (cxqudSeq q A o dir z) Φ) M r) →
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree →
    (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
  ∃ M₀ : ℕ, 0 < M₀ ∧ ∃ C : ℕ → ℂ,
    TendstoUniformly
      (fun R b => cfprmCR (cfprmCyl (cxqudSeq q A o dir z) Φ) P M₀ (cfprmNβ q.β) R b)
      C atTop ∧
    (cfprmNβ q.β = 1 → ∀ R b : ℕ,
      cfprmCR (cfprmCyl (cxqudSeq q A o dir z) Φ) P M₀ (cfprmNβ q.β) R b = C b) ∧
    (∃ η K : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X → ∀ b m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
      ‖cfprmSum (cfprmCyl (cxqudSeq q A o dir z) Φ) P b m₁ m₂ -
          ((Finset.Icc m₁ m₂).card : ℂ) * C b‖ ≤ K * X ^ (1 - η)) ∧
    (∃ η K : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X → ∀ b : ℕ,
      ‖cfprmPrimeAvg (fun p => cfprmCyl (cxqudSeq q A o dir z) Φ
          (intEval P p + b).toNat) X - C b‖ ≤ K * X ^ (-η)) ∧
    (∃ Ψ : (ℕ → ℂ) → ℂ, ContinuousOn Ψ (cfprmClosure (cxqudSeq q A o dir z)) ∧
      (∀ b : ℕ, Ψ (cfprmShift b (cxqudSeq q A o dir z)) = C b) ∧
      ∃ η K : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X →
        ∀ x ∈ cfprmClosure (cxqudSeq q A o dir z),
          ‖cfprmPrimeAvg (fun p => cfprmObs Φ (cfprmShift (intEval P p).toNat x)) X - Ψ x‖ ≤
              K * X ^ (-η) ∧
          ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
            ‖∑ n ∈ Finset.Icc m₁ m₂, (ArithmeticFunction.vonMangoldt n : ℂ) *
                cfprmObs Φ (cfprmShift (intEval P n).toNat x) -
              ((Finset.Icc m₁ m₂).card : ℂ) * Ψ x‖ ≤ K * X ^ (1 - η))

/-- Paper: master:C (iii) (continuous observables) and c:finite-state-primes for complete
finite quadratic-unit expansions: if the progression means exist for every cylinder, every
observable continuous on `X_a` has a uniform prime limit at polynomial times, continuous on
`X_a`; for constant `P` the limit is `F(T^P x)`. -/
def QuadUnitPrimesCont : Prop :=
  ∀ q : CQuadData,
  ∀ (S : Type) [Fintype S] [DecidableEq S] (A : Automaton (2 * (⌊q.β⌋₊ + 1) + 1) S)
    (o : S → ℂ) (dir : CReadDir) (z : Option ℂ),
  (∀ (h : ℕ) (Φ : (Fin h → ℂ) → ℂ) (M : ℕ), 1 ≤ M → ∀ r : ZMod M,
    HasProgressionMean (cfprmCyl (cxqudSeq q A o dir z) Φ) M r) →
  ∀ P : Polynomial ℚ, IntegerValued P → (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
  ∀ F : (ℕ → ℂ) → ℂ, ContinuousOn F (cfprmClosure (cxqudSeq q A o dir z)) →
  ∃ Ψ : (ℕ → ℂ) → ℂ, ContinuousOn Ψ (cfprmClosure (cxqudSeq q A o dir z)) ∧
    (P.natDegree = 0 → ∀ x ∈ cfprmClosure (cxqudSeq q A o dir z),
      Ψ x = F (cfprmShift (intEval P 1).toNat x)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      ∀ x ∈ cfprmClosure (cxqudSeq q A o dir z),
        ‖cfprmPrimeAvg (fun p => F (cfprmShift (intEval P p).toNat x)) X - Ψ x‖ ≤ ε

/-- Paper: master:C (iii) (the progression-mean assumption for word-morphism images of points
in primitive substitution subshifts) and Lemma `c:primitive-means`, for complete finite
quadratic-unit expansions. -/
def QuadUnitPrimesMeans : Prop :=
  ∀ q : CQuadData,
  ∀ (S : Type) [Fintype S] [DecidableEq S] (A : Automaton (2 * (⌊q.β⌋₊ + 1) + 1) S)
    (o : S → ℂ) (dir : CReadDir) (z : Option ℂ),
  ∀ (𝒜 : Type) [Fintype 𝒜] [DecidableEq 𝒜] (τ : 𝒜 → List 𝒜), CPrimPrimitive τ →
  ∀ π : 𝒜 → List ℂ, (∃ l, π l ≠ []) → ∀ v : ℕ → 𝒜, CPrimSubshift τ v →
    CPrimIsOutput π v (cxqudSeq q A o dir z) →
    ∀ (h : ℕ) (Φ : (Fin h → ℂ) → ℂ) (M : ℕ), 1 ≤ M → ∀ r : ZMod M,
      HasProgressionMean (cfprmCyl (cxqudSeq q A o dir z) Φ) M r

/-- Paper: master:C (iii) and c:finite-state-primes for complete finite quadratic-unit
expansions: the cylinder part, the continuous part and the progression-mean clause. -/
def QuadUnitPrimes : Prop := QuadUnitPrimesCyl ∧ QuadUnitPrimesCont ∧ QuadUnitPrimesMeans

end GelfondSarnak.PisotNumeration
