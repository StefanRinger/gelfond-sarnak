import GelfondSarnak.PisotNumeration.CFOrbStatement
import GelfondSarnak.PisotNumeration.CFPrmStatement
import GelfondSarnak.PisotNumeration.CPrimMeans

/-!
# The conclusions for an arbitrary sequence

Paper, Main Theorem `master:C` (ii) and (iii) (`sections/pisot.tex`), Theorems
`c:finite-state-orbit` and `c:finite-state-primes` (Appendix `pisot.tex`).

Every case-1 statement of `FiniteStateOrbitCase1`,
`FiniteStateOrbitQualCase1`, `FiniteStatePrimesCase1` quantifies over the sequences
`creadSeq β c A o dir z` and asserts a fixed conclusion about that sequence. Here these
conclusions are isolated as predicates on an arbitrary sequence `a : ℕ → ℂ`, so that every
extension of `master:C` (ii)/(iii) can be stated as "the conclusion holds for the sequences of
this system" and reduced to case 1 by an identity of sequences.

* `CXStmtOrbPower a`: the power estimate `eq:main-pisot-orbit` (fixed cylinders, `u ∈ {μ, λ}`,
  arbitrary progression, real twist of degree `≤ k`, uniform in `x ∈ X_a`).
* `CXStmtOrbQual a`: the qualitative clause (bounded multiplicative weights with mean zero on
  every fixed progression, continuous observables, uniform in `x ∈ X_a` and intervals).
* `CXStmtOrbQualW W a`: the qualitative clause for a class `W` of weights (`cxstmtGenWeight`:
  the general weights of `CXStmtOrbQual`; `cxstmtMLWeight`: Möbius and Liouville only, for the
  full-preperiod readings).
* `CXStmtPrmCyl a N`, `CXStmtPrmCont a`, `CXStmtPrmMeans a`: the three clauses of
  `c:finite-state-primes` (fixed cylinders with the reduced-class limit
  `eq:main-pisot-prime-constant` at the moduli `M₀N^R`, continuous observables, and the
  progression-mean clause for word-morphism images of primitive substitution subshifts).
  `N` is the norm `N_β` of the base of the system (`cfprmNβ β`).
* `cxstmtPrescribe a z`: the sequence with a prescribed value at zero; `cxstmtRead δ s₀ dir l`:
  the state of an automaton on an arbitrary alphabet after reading a word in either direction.
* `CXStmtPartTwoConcl a = CXStmtOrbPower a ∧ CXStmtOrbQual a` and
  `CXStmtPartThreeConcl a N = CXStmtPrmCyl a N ∧ CXStmtPrmCont a ∧ CXStmtPrmMeans a`.

Main results:

* `cxstmt_partTwo_creadSeq`, `cxstmt_partThree_creadSeq`: the case-1 statements are exactly
  these conclusions for the sequences `creadSeq β c A o dir z` (`cxstmt_orbitCase1_iff`, …,
  definitional).
* `cxstmt_prmMeans_holds`: the progression-mean clause holds for every sequence (Lemma
  `c:primitive-means`, `primitive_progression_means`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata GelfondSarnak.Targets Filter Topology

/-- Paper: master:C (ii), eq:main-pisot-orbit, and c:finite-state-orbit (power part) for the
sequence `a`. For every cylinder `F = Φ(x_0, …, x_{h−1})`, every integer-valued `P` nonnegative
on the positive integers and every degree `k` there are `η > 0` and `C` with
`|∑_{n ∈ I ∩ 𝒫} u(n) e(Q₀(n)) F(T^{P(n)}x)| ≤ C X^{1−η}` for `X ≥ 2`, uniformly in `x ∈ X_a`,
`u ∈ {μ, λ}`, intervals and progressions in `[1, X]` and real `Q₀` of degree `≤ k`. -/
def CXStmtOrbPower (a : ℕ → ℂ) : Prop :=
  ∀ (h : ℕ) (Φ : (Fin h → ℂ) → ℂ),
  ∀ P : Polynomial ℚ, IntegerValued P → (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
  ∀ k : ℕ,
    ∃ η C : ℝ, 0 < η ∧
      ∀ X : ℝ, 2 ≤ X → ∀ x ∈ cfOrbClosure a,
      ∀ u : ArithmeticWeight, (u = .moebius ∨ u = .liouville) →
      ∀ cut : ProgressionCut, cut.upper ≤ X →
      ∀ Q₀ : Polynomial ℝ, Q₀.natDegree ≤ k →
        ‖∑ n ∈ cut.indices ⌊X⌋₊, (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) *
            cfOrbCyl Φ (cfOrbShift (intEval P n).toNat x)‖ ≤ C * X ^ (1 - η)

/-- Paper: master:C (ii) (qualitative clause) and c:finite-state-orbit (last sentence) for
the sequence `a`: for every bounded `u` multiplicative on coprime arguments with mean zero on
every fixed progression and every `F` continuous on `X_a`, the untwisted normalized sums
`X⁻¹ ∑_{m₁ ≤ n ≤ m₂} u(n) F(T^{P(n)}x)` tend to zero uniformly in `x ∈ X_a` and
`1 ≤ m₁`, `m₂ ≤ X`. -/
def CXStmtOrbQual (a : ℕ → ℂ) : Prop :=
  ∀ P : Polynomial ℚ, IntegerValued P → (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
  ∀ u : ℕ → ℂ, Morphic.CoprimeMultiplicative u → Morphic.ProgressionAperiodic u →
  ∀ F : (ℕ → ℂ) → ℂ, ContinuousOn F (cfOrbClosure a) →
  ∀ ε : ℝ, 0 < ε →
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ x ∈ cfOrbClosure a,
      ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
        ‖∑ n ∈ Finset.Icc m₁ m₂, u n * F (cfOrbShift (intEval P n).toNat x)‖ ≤ ε * X

/-- The weights of the qualitative clause of master:C (ii): bounded, multiplicative on coprime
arguments, with mean zero on every fixed progression. -/
def cxstmtGenWeight (u : ℕ → ℂ) : Prop :=
  Morphic.CoprimeMultiplicative u ∧ Morphic.ProgressionAperiodic u

/-- The weights Möbius and Liouville (master:C (ii): "For general full-preperiod readings, the
continuous conclusion here is stated for Möbius and Liouville"). -/
def cxstmtMLWeight (u : ℕ → ℂ) : Prop :=
  ∃ w : ArithmeticWeight, (w = .moebius ∨ w = .liouville) ∧ u = fun n => (w.value n : ℂ)

/-- The qualitative clause of master:C (ii) for the sequence `a` and the weights in the class
`W`. -/
def CXStmtOrbQualW (W : (ℕ → ℂ) → Prop) (a : ℕ → ℂ) : Prop :=
  ∀ P : Polynomial ℚ, IntegerValued P → (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
  ∀ u : ℕ → ℂ, W u →
  ∀ F : (ℕ → ℂ) → ℂ, ContinuousOn F (cfOrbClosure a) →
  ∀ ε : ℝ, 0 < ε →
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ x ∈ cfOrbClosure a,
      ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
        ‖∑ n ∈ Finset.Icc m₁ m₂, u n * F (cfOrbShift (intEval P n).toNat x)‖ ≤ ε * X

theorem cxstmt_orbQual_iff (a : ℕ → ℂ) : CXStmtOrbQual a ↔ CXStmtOrbQualW cxstmtGenWeight a :=
  ⟨fun h P hP hPn u hu => h P hP hPn u hu.1 hu.2,
    fun h P hP hPn u hu1 hu2 => h P hP hPn u ⟨hu1, hu2⟩⟩

/-- Paper: master:C (iii) and c:finite-state-primes (cylinder part) for the sequence `a`,
with `N` in the moduli `M_R = M₀N^R` of eq:main-pisot-prime-constant (`N = N_β`). The body is
that of `FiniteStatePrimesCylCase1` with `creadSeq β c A o dir z` replaced by `a` and
`cfprmNβ β` by `N`. -/
def CXStmtPrmCyl (a : ℕ → ℂ) (N : ℕ) : Prop :=
  ∀ (h : ℕ) (Φ : (Fin h → ℂ) → ℂ), (∀ u, ‖Φ u‖ ≤ 1) →
  (∀ M : ℕ, 1 ≤ M → ∀ r : ZMod M, HasProgressionMean (cfprmCyl a Φ) M r) →
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree →
    (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
  ∃ M₀ : ℕ, 0 < M₀ ∧ ∃ C : ℕ → ℂ,
    TendstoUniformly (fun R b => cfprmCR (cfprmCyl a Φ) P M₀ N R b) C atTop ∧
    (N = 1 → ∀ R b : ℕ, cfprmCR (cfprmCyl a Φ) P M₀ N R b = C b) ∧
    (∃ η K : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X → ∀ b m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
      ‖cfprmSum (cfprmCyl a Φ) P b m₁ m₂ - ((Finset.Icc m₁ m₂).card : ℂ) * C b‖ ≤
        K * X ^ (1 - η)) ∧
    (∃ η K : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X → ∀ b : ℕ,
      ‖cfprmPrimeAvg (fun p => cfprmCyl a Φ (intEval P p + b).toNat) X - C b‖ ≤
        K * X ^ (-η)) ∧
    (∃ Ψ : (ℕ → ℂ) → ℂ, ContinuousOn Ψ (cfprmClosure a) ∧
      (∀ b : ℕ, Ψ (cfprmShift b a) = C b) ∧
      ∃ η K : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X →
        ∀ x ∈ cfprmClosure a,
          ‖cfprmPrimeAvg (fun p => cfprmObs Φ (cfprmShift (intEval P p).toNat x)) X - Ψ x‖ ≤
              K * X ^ (-η) ∧
          ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
            ‖∑ n ∈ Finset.Icc m₁ m₂, (ArithmeticFunction.vonMangoldt n : ℂ) *
                cfprmObs Φ (cfprmShift (intEval P n).toNat x) -
              ((Finset.Icc m₁ m₂).card : ℂ) * Ψ x‖ ≤ K * X ^ (1 - η))

/-- Paper: master:C (iii) (continuous observables) and c:finite-state-primes for the
sequence `a`: if the ordinary progression means exist for every cylinder, every observable
continuous on `X_a` has a uniform prime limit at polynomial times, continuous on `X_a`; for a
constant `P` the limit is `F(T^P x)`. -/
def CXStmtPrmCont (a : ℕ → ℂ) : Prop :=
  (∀ (h : ℕ) (Φ : (Fin h → ℂ) → ℂ) (M : ℕ), 1 ≤ M → ∀ r : ZMod M,
    HasProgressionMean (cfprmCyl a Φ) M r) →
  ∀ P : Polynomial ℚ, IntegerValued P → (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
  ∀ F : (ℕ → ℂ) → ℂ, ContinuousOn F (cfprmClosure a) →
  ∃ Ψ : (ℕ → ℂ) → ℂ, ContinuousOn Ψ (cfprmClosure a) ∧
    (P.natDegree = 0 → ∀ x ∈ cfprmClosure a, Ψ x = F (cfprmShift (intEval P 1).toNat x)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      ∀ x ∈ cfprmClosure a,
        ‖cfprmPrimeAvg (fun p => F (cfprmShift (intEval P p).toNat x)) X - Ψ x‖ ≤ ε

/-- Paper: master:C (iii) (the progression-mean assumption holds for every fixed
word-morphism image of a point in a primitive substitution subshift, including erasing
morphisms with infinite output) and Lemma `c:primitive-means`, for the sequence `a`. -/
def CXStmtPrmMeans (a : ℕ → ℂ) : Prop :=
  ∀ (𝒜 : Type) [Fintype 𝒜] [DecidableEq 𝒜] (τ : 𝒜 → List 𝒜), CPrimPrimitive τ →
  ∀ π : 𝒜 → List ℂ, (∃ l, π l ≠ []) → ∀ v : ℕ → 𝒜, CPrimSubshift τ v → CPrimIsOutput π v a →
    ∀ (h : ℕ) (Φ : (Fin h → ℂ) → ℂ) (M : ℕ), 1 ≤ M → ∀ r : ZMod M,
      HasProgressionMean (cfprmCyl a Φ) M r

/-- Paper: master:C (ii), the conclusion for one sequence `a`: the power estimate
eq:main-pisot-orbit and the qualitative clause. -/
def CXStmtPartTwoConcl (a : ℕ → ℂ) : Prop := CXStmtOrbPower a ∧ CXStmtOrbQual a

/-- Paper: master:C (iii), the conclusion for one sequence `a` in a base of norm `N`. -/
def CXStmtPartThreeConcl (a : ℕ → ℂ) (N : ℕ) : Prop :=
  CXStmtPrmCyl a N ∧ CXStmtPrmCont a ∧ CXStmtPrmMeans a

/-- Paper: c:frames, c:finite-state-orbit ("read in either direction"). The state of an
automaton with initial state `s₀` and transitions `δ` on an arbitrary alphabet `E` after reading
the word `l`, given high first: the first letter of `l` first for `.highFirst`, the last letter
first for `.lowFirst`. -/
def cxstmtRead {E S : Type} (δ : E → S → S) (s₀ : S) : CReadDir → List E → S
  | .highFirst, l => l.foldl (fun s e => δ e s) s₀
  | .lowFirst, l => l.foldr δ s₀

/-- Paper: master:C (ii) ("a value at zero may be prescribed"): the sequence `a` with the
value at `v = 0` replaced by `z` (unchanged for `z = none`). -/
def cxstmtPrescribe (a : ℕ → ℂ) (z : Option ℂ) (v : ℕ) : ℂ := if v = 0 then z.getD (a 0) else a v

theorem cxstmtPrescribe_none (a : ℕ → ℂ) : cxstmtPrescribe a none = a := by
  funext v
  unfold cxstmtPrescribe
  split_ifs with h
  · subst h; rfl
  · rfl

/-! ### The case-1 statements are these conclusions for `creadSeq` -/

/-- `FiniteStateOrbitCase1` is the power conclusion for every case-1 sequence. -/
theorem cxstmt_orbitCase1_iff : FiniteStateOrbitCase1 ↔
    ∀ β : ℝ, IsPisot β → (∀ m : ℤ, β ≠ m) → ∀ c : Fld β, 0 < (c : ℝ) →
    ∀ (S : Type) [Fintype S] [DecidableEq S] (A : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ)
      (dir : CReadDir) (z : Option ℂ), CXStmtOrbPower (creadSeq β (c : ℝ) A o dir z) :=
  Iff.rfl

/-- `FiniteStateOrbitQualCase1` is the qualitative conclusion for every case-1 sequence. -/
theorem cxstmt_orbitQualCase1_iff : FiniteStateOrbitQualCase1 ↔
    ∀ β : ℝ, IsPisot β → (∀ m : ℤ, β ≠ m) → ∀ c : Fld β, 0 < (c : ℝ) →
    ∀ (S : Type) [Fintype S] [DecidableEq S] (A : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ)
      (dir : CReadDir) (z : Option ℂ), CXStmtOrbQual (creadSeq β (c : ℝ) A o dir z) :=
  Iff.rfl

/-- `FiniteStatePrimesCylCase1` is the cylinder prime conclusion for every case-1 sequence. -/
theorem cxstmt_primesCylCase1_iff : FiniteStatePrimesCylCase1 ↔
    ∀ β : ℝ, IsPisot β → (∀ m : ℤ, β ≠ m) → ∀ c : Fld β, 0 < (c : ℝ) →
    ∀ (S : Type) [Fintype S] [DecidableEq S] (A : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ)
      (dir : CReadDir) (z : Option ℂ),
      CXStmtPrmCyl (creadSeq β (c : ℝ) A o dir z) (cfprmNβ β) :=
  Iff.rfl

/-- `FiniteStatePrimesContCase1` is the continuous prime conclusion for every case-1
sequence. -/
theorem cxstmt_primesContCase1_iff : FiniteStatePrimesContCase1 ↔
    ∀ β : ℝ, IsPisot β → (∀ m : ℤ, β ≠ m) → ∀ c : Fld β, 0 < (c : ℝ) →
    ∀ (S : Type) [Fintype S] [DecidableEq S] (A : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ)
      (dir : CReadDir) (z : Option ℂ), CXStmtPrmCont (creadSeq β (c : ℝ) A o dir z) :=
  Iff.rfl

/-- Paper: c:primitive-means. The progression-mean clause holds for every sequence. -/
theorem cxstmt_prmMeans_holds (a : ℕ → ℂ) : CXStmtPrmMeans a := by
  intro 𝒜 _ _ τ hτ π hπ v hv hout h Φ M hM r
  exact ((primitive_progression_means 𝒜 ℂ τ hτ π hπ v hv).2.2 _ hout h Φ M hM).1 r

/-- Paper: c:finite-state-orbit, case 1: the conclusion of master:C (ii) for the case-1
sequences, from the two case-1 statements. -/
theorem cxstmt_partTwo_creadSeq (h1 : FiniteStateOrbitCase1) (h1q : FiniteStateOrbitQualCase1)
    {β : ℝ} (hβ : IsPisot β) (hnint : ∀ m : ℤ, β ≠ m) (c : Fld β) (hc : 0 < (c : ℝ))
    {S : Type} [Fintype S] [DecidableEq S] (A : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ)
    (dir : CReadDir) (z : Option ℂ) : CXStmtPartTwoConcl (creadSeq β (c : ℝ) A o dir z) :=
  ⟨h1 β hβ hnint c hc S A o dir z, h1q β hβ hnint c hc S A o dir z⟩

/-- Paper: c:finite-state-primes, case 1: the conclusion of master:C (iii) for the case-1
sequences, from the case-1 statement. -/
theorem cxstmt_partThree_creadSeq (h3 : FiniteStatePrimesCase1)
    {β : ℝ} (hβ : IsPisot β) (hnint : ∀ m : ℤ, β ≠ m) (c : Fld β) (hc : 0 < (c : ℝ))
    {S : Type} [Fintype S] [DecidableEq S] (A : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ)
    (dir : CReadDir) (z : Option ℂ) :
    CXStmtPartThreeConcl (creadSeq β (c : ℝ) A o dir z) (cfprmNβ β) :=
  ⟨h3.1 β hβ hnint c hc S A o dir z, h3.2.1 β hβ hnint c hc S A o dir z,
    cxstmt_prmMeans_holds _⟩

end GelfondSarnak.PisotNumeration
