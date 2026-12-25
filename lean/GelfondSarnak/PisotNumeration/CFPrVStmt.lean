import GelfondSarnak.PisotNumeration.CFPrmTermStatement
import GelfondSarnak.PisotNumeration.CXStmtMaster

/-!
# Theorem `c:finite-state-primes` with a modulus constant `M₀` independent of `P`

Paper, Appendix `pisot.tex`, Theorem `c:finite-state-primes` ("For the product machine reading
`F`, take `D₀` as in Section `c:terminal`, and put `M_R = C_{β,c}D₀N_β^R`"), and Main Theorem
`master:C` (iii) (`sections/pisot.tex`, eq:main-pisot-prime-constant: "The finite quotient
supplies a fixed positive integer `M₀` and moduli `M_R = M₀N_β^R`").

In `FiniteStatePrimesCylCase1` and `CXStmtPrmCyl` the modulus constant `M₀` is quantified after
the cylinder `Φ` and the polynomial `P`. In the paper `M₀ = C_{β,c}D₀` depends only on the base,
on `c` (Lemma `c:ray-tori`) and on the finite quotient of the machine (Section `c:terminal`). In
the proof (`cfprmTerminal_of_prime`) `M₀ = C_{β,c}D₀` with `D₀ = ord Ξ(1)` for a Pisot frame of
the low-first form of the high-first machine `creadHigh A dir` of the reading; the cylinder
enters only through the bounded lower rule. So `M₀` depends only on `β`, `c`, `A` and `dir`.

This file states the strengthened propositions, with `∃ M₀` placed before `∀ h, ∀ Φ, ∀ P`:

* `FiniteStatePrimesCylCase1Unif`, `FiniteStatePrimesCase1Unif` (case 1);
* `CFPrmTerminalHypUnif` (terminal input, body `CFPrVTermData`), `CFPrmLevelHypUnif` (level
  estimate): the uniform intermediate statements of the proof;
* `CXStmtPrmCylUnif a N`, `CXStmtPartThreeConclUnif a N` (conclusions for one sequence);
* `CXStmtDigitsThreeUnif`, …, `CXStmtQuadThreeUnif`, `MasterCPartThreeUnif` (master:C (iii));
  `CXStmtMorThreeUnif` (c:pisot-morphic, primitive case, outside `MasterCPartThree`).

and the trivial implications to the original propositions (`…_of_unif`). The proofs are in
`CFPrVTerminal.lean`, `CFPrVLevel.lean`, `CFPrVFinal.lean` and `CFPrVMaster.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Filter Topology

/-! ### Case 1 -/

/-- Paper: c:finite-state-primes, case 1, the cylinder part, with the modulus constant `M₀`
of `M_R = M₀N_β^R` (`M₀ = C_{β,c}D₀`: "For the product machine reading `F`, take `D₀` as in
Section `c:terminal`, and put `M_R = C_{β,c}D₀N_β^R`"; eq:main-pisot-prime-constant, "The finite
quotient supplies a fixed positive integer `M₀`") chosen before the cylinder and the
polynomial: it depends only on `β`, `c` and the reading (`A`, `o`, `dir`, `z`). Otherwise the
clauses are those of `FiniteStatePrimesCylCase1`. -/
def FiniteStatePrimesCylCase1Unif : Prop :=
  ∀ β : ℝ, IsPisot β → (∀ m : ℤ, β ≠ m) →
  ∀ c : Fld β, 0 < (c : ℝ) →
  ∀ (S : Type) [Fintype S] [DecidableEq S] (A : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ)
    (dir : CReadDir) (z : Option ℂ),
  ∃ M₀ : ℕ, 0 < M₀ ∧
  ∀ (h : ℕ) (Φ : (Fin h → ℂ) → ℂ), (∀ u, ‖Φ u‖ ≤ 1) →
  (∀ M : ℕ, 1 ≤ M → ∀ r : ZMod M,
    HasProgressionMean (cfprmCyl (creadSeq β (c : ℝ) A o dir z) Φ) M r) →
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree →
    (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
  ∃ C : ℕ → ℂ,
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

/-- Paper: c:finite-state-primes ("Prime limits of finite-state cylinders"), case 1, with the
modulus constant `M₀` independent of the cylinder and of `P`: the uniform cylinder part, the
continuous part and the progression-mean clause. -/
def FiniteStatePrimesCase1Unif : Prop :=
  FiniteStatePrimesCylCase1Unif ∧ FiniteStatePrimesContCase1 ∧ FiniteStatePrimesMeansCase1

theorem finiteStatePrimesCylCase1_of_unif (H : FiniteStatePrimesCylCase1Unif) :
    FiniteStatePrimesCylCase1 := by
  intro β hP hβ c hc S _ _ A o dir z h Φ hΦ hmeans P hPint hdeg hPnn
  obtain ⟨M₀, hM₀, H'⟩ := H β hP hβ c hc S A o dir z
  exact ⟨M₀, hM₀, H' h Φ hΦ hmeans P hPint hdeg hPnn⟩

theorem finiteStatePrimesCase1_of_unif (H : FiniteStatePrimesCase1Unif) :
    FiniteStatePrimesCase1 :=
  ⟨finiteStatePrimesCylCase1_of_unif H.1, H.2.1, H.2.2⟩

/-! ### The intermediate statements of the proof -/

/-- The body of the terminal input `CFPrmTerminalHyp` for one cylinder `Φ`, one polynomial `P`
and a given modulus constant `M₀` (Paper, c:finite-state-primes, proof): the product machine
with its frame, the finite tail, the table and failure laws on prescribed high words, the
all-class failure average and the growing-scale prime estimates at every level `R ≥ R₀`, with
`M = M₀N_β^R`, `T = s!M`. `CFPrmTerminalHyp` is `∃ M₀, 0 < M₀ ∧ CFPrVTermData … M₀` after
`∀ Φ, ∀ P` (definitionally). -/
def CFPrVTermData (β : ℝ) [Fact (IsIntegral ℤ β)] (c : Fld β) {S : Type}
    (A : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ) (dir : CReadDir) (z : Option ℂ) {h : ℕ}
    (Φ : (Fin h → ℂ) → ℂ) (P : Polynomial ℚ) (M₀ : ℕ) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (Nm : Automaton (⌊β⌋₊ + 1) Q)
    (Fr : PisotFrame Nm β) (nτ : ℕ) (τ : Fin nτ → ℕ) (D₁ : ℕ),
    1 ≤ D₁ ∧ IsIntegral ℤ ((D₁ : Fld β) * c) ∧
  ∃ ε₁ c₂ η K κ : ℝ, 0 < ε₁ ∧ 0 < c₂ ∧ 0 < η ∧ 0 < κ ∧ 0 ≤ K ∧ ∃ R₀ : ℕ,
  ∀ R : ℕ, R₀ ≤ R →
  ∃ (L : ℕ) (ℛ : CFCmpRule nτ Q) (E : Set ℕ) (Ix : Type)
    (I : Ix → ZMod (cfprmM M₀ (cfprmNβ β) R) → ℂ) (δ : ZMod (cfprmM M₀ (cfprmNβ β) R) → ℝ),
    (L : ℝ) ≤ κ * R ∧ ℛ.Bounded ∧
    (∀ v : ℕ, v ∉ E →
      cfprmCyl (creadSeq β (c : ℝ) A o dir z) Φ v = cfcmpF c Nm ℛ τ D₁ L (v : ℝ)) ∧
    (∀ (ι : Ix) (r : ZMod (cfprmM M₀ (cfprmNβ β) R)), ∃ θ : ℝ, 0 < θ ∧
      ∀ (N₀ : ℕ) (ε : ℝ), 0 < ε → ∃ N₁ N₂ : ℕ, N₀ ≤ N₁ ∧ (N₁ : ℝ) + θ * N₂ ≤ N₂ ∧
        ‖cfprmAvg (fun v => cfcmpOrb c Fr ℛ τ D₁ L (v : ℝ)) (cfprmM M₀ (cfprmNβ β) R) r N₁ N₂ -
            I ι r‖ ≤ K * δ r + ε ∧
        ‖cfprmAvg (cfprmInd E) (cfprmM M₀ (cfprmNβ β) R) r N₁ N₂‖ ≤ K * δ r + ε) ∧
    (∀ r, 0 ≤ δ r) ∧
    (∀ b : ℕ, ((cfprmT P M₀ (cfprmNβ β) R : ℕ) : ℝ)⁻¹ *
      ∑ u ∈ Finset.range (cfprmT P M₀ (cfprmNβ β) R),
        δ ((intEval P u + b : ℤ) : ZMod (cfprmM M₀ (cfprmNβ β) R)) ≤
      K * β ^ (-(c₂ * (R : ℝ)))) ∧
    (∀ X : ℝ, 2 ≤ X → (R : ℝ) ≤ ε₁ * Real.logb β X → ∀ b m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
      ∑ n ∈ Finset.Icc m₁ m₂, ArithmeticFunction.vonMangoldt n *
          cfprmIndR E (intEval P n + b).toNat ≤ cfprmErr β K c₂ η X R ∧
      ∃ (m : ℕ) (lam : Fin m → ℝ) (ιs : Fin m → Ix), (∀ k, 0 ≤ lam k) ∧
        |∑ k, lam k - ((Finset.Icc m₁ m₂).card : ℝ)| ≤ cfprmErr β K c₂ η X R ∧
        ‖∑ n ∈ Finset.Icc m₁ m₂, (ArithmeticFunction.vonMangoldt n : ℂ) *
            cfcmpOrb c Fr ℛ τ D₁ L (((intEval P n + b : ℤ) : ℝ)) -
          ∑ k, (lam k : ℂ) * (((Nat.totient (cfprmT P M₀ (cfprmNβ β) R) : ℕ) : ℂ)⁻¹ *
            ∑ u ∈ (Finset.range (cfprmT P M₀ (cfprmNβ β) R)).filter
                (fun u => Nat.Coprime u (cfprmT P M₀ (cfprmNβ β) R)),
              I (ιs k) ((intEval P u + b : ℤ) : ZMod (cfprmM M₀ (cfprmNβ β) R)))‖ ≤
          cfprmErr β K c₂ η X R)

/-- Paper: c:finite-state-primes (proof), the terminal input with `M₀ = C_{β,c}D₀` chosen
before the cylinder and the polynomial ("For the product machine reading `F`, take `D₀` as in
Section `c:terminal`"; `C_{β,c}` of Lemma `c:ray-tori`). -/
def CFPrmTerminalHypUnif : Prop :=
  ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
  ∀ c : Fld β, 0 < (c : ℝ) →
  ∀ (S : Type) [Fintype S] [DecidableEq S] (A : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ)
    (dir : CReadDir) (z : Option ℂ),
  ∃ M₀ : ℕ, 0 < M₀ ∧
  ∀ (h : ℕ) (Φ : (Fin h → ℂ) → ℂ), (∀ u, ‖Φ u‖ ≤ 1) →
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree →
    (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
  CFPrVTermData β c A o dir z Φ P M₀

theorem cfprmTerminalHyp_of_unif (H : CFPrmTerminalHypUnif) : CFPrmTerminalHyp := by
  intro β _ hP hβ c hc S _ _ A o dir z h Φ hΦ P hPint hdeg hPnn
  obtain ⟨M₀, hM₀, H'⟩ := H β hP hβ c hc S A o dir z
  exact ⟨M₀, hM₀, H' h Φ hΦ P hPint hdeg hPnn⟩

/-- Paper, proof of c:finite-state-primes: the level estimate for every cylinder sequence of
case 1, with the modulus `M_R = M₀N_β^R` and `M₀` chosen before the cylinder and `P`. -/
def CFPrmLevelHypUnif : Prop :=
  ∀ β : ℝ, IsPisot β → (∀ m : ℤ, β ≠ m) →
  ∀ c : Fld β, 0 < (c : ℝ) →
  ∀ (S : Type) [Fintype S] [DecidableEq S] (A : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ)
    (dir : CReadDir) (z : Option ℂ),
  ∃ M₀ : ℕ, 0 < M₀ ∧
  ∀ (h : ℕ) (Φ : (Fin h → ℂ) → ℂ), (∀ u, ‖Φ u‖ ≤ 1) →
  (∀ M : ℕ, 1 ≤ M → ∀ r : ZMod M,
    HasProgressionMean (cfprmCyl (creadSeq β (c : ℝ) A o dir z) Φ) M r) →
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree →
    (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
    CFPrmLevelEstimate β (cfprmCyl (creadSeq β (c : ℝ) A o dir z) Φ) P M₀ (cfprmNβ β)

theorem cfprmLevelHyp_of_unif (H : CFPrmLevelHypUnif) : CFPrmLevelHyp := by
  intro β hP hβ c hc S _ _ A o dir z h Φ hΦ hmeans P hPint hdeg hPnn
  obtain ⟨M₀, hM₀, H'⟩ := H β hP hβ c hc S A o dir z
  exact ⟨M₀, hM₀, H' h Φ hΦ hmeans P hPint hdeg hPnn⟩

/-! ### The conclusions for one sequence and master:C (iii) -/

/-- Paper: master:C (iii) (eq:main-pisot-prime-constant, "The finite quotient supplies a fixed
positive integer `M₀` and moduli `M_R = M₀N_β^R`") and c:finite-state-primes (cylinder part) for
the sequence `a`, with one modulus constant `M₀` for all cylinders and all polynomials. The
body is that of `CXStmtPrmCyl a N` with `∃ M₀` moved to the front. -/
def CXStmtPrmCylUnif (a : ℕ → ℂ) (N : ℕ) : Prop :=
  ∃ M₀ : ℕ, 0 < M₀ ∧
  ∀ (h : ℕ) (Φ : (Fin h → ℂ) → ℂ), (∀ u, ‖Φ u‖ ≤ 1) →
  (∀ M : ℕ, 1 ≤ M → ∀ r : ZMod M, HasProgressionMean (cfprmCyl a Φ) M r) →
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree →
    (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
  ∃ C : ℕ → ℂ,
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

theorem cxstmtPrmCyl_of_unif {a : ℕ → ℂ} {N : ℕ} (H : CXStmtPrmCylUnif a N) :
    CXStmtPrmCyl a N := by
  intro h Φ hΦ hmeans P hPint hdeg hPnn
  obtain ⟨M₀, hM₀, H'⟩ := H
  exact ⟨M₀, hM₀, H' h Φ hΦ hmeans P hPint hdeg hPnn⟩

/-- `FiniteStatePrimesCylCase1Unif` is the uniform cylinder prime conclusion for every case-1
sequence. -/
theorem cfprv_primesCylCase1Unif_iff : FiniteStatePrimesCylCase1Unif ↔
    ∀ β : ℝ, IsPisot β → (∀ m : ℤ, β ≠ m) → ∀ c : Fld β, 0 < (c : ℝ) →
    ∀ (S : Type) [Fintype S] [DecidableEq S] (A : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ)
      (dir : CReadDir) (z : Option ℂ),
      CXStmtPrmCylUnif (creadSeq β (c : ℝ) A o dir z) (cfprmNβ β) :=
  Iff.rfl

/-- Paper: master:C (iii), the conclusion for one sequence `a` in a base of norm `N`, with the
uniform modulus constant `M₀` in the cylinder clause. -/
def CXStmtPartThreeConclUnif (a : ℕ → ℂ) (N : ℕ) : Prop :=
  CXStmtPrmCylUnif a N ∧ CXStmtPrmCont a ∧ CXStmtPrmMeans a

theorem cxstmtPartThreeConcl_of_unif {a : ℕ → ℂ} {N : ℕ} (H : CXStmtPartThreeConclUnif a N) :
    CXStmtPartThreeConcl a N :=
  ⟨cxstmtPrmCyl_of_unif H.1, H.2.1, H.2.2⟩

/-- Paper: master:C (iii) and c:finite-state-primes for positive genuine Pisot digits, with
the uniform modulus constant. -/
def CXStmtDigitsThreeUnif : Prop := ∀ a N, CXStmtIsDigits a N → CXStmtPartThreeConclUnif a N

/-- Paper: c:finite-state-primes for regular trace-address systems (case 3 of
c:finite-state-orbit), with the uniform modulus constant. -/
def CXStmtAddrThreeUnif : Prop := ∀ a N, CXStmtIsAddr a N → CXStmtPartThreeConclUnif a N

/-- Paper: master:C (iii) and c:finite-state-primes for trace-rank systems, with the uniform
modulus constant. -/
def CXStmtRankThreeUnif : Prop := ∀ a N, CXStmtIsRank a N → CXStmtPartThreeConclUnif a N

/-- Paper: master:C (iii) and c:ostrowski-automata for eventually periodic Ostrowski systems
(unit base, `N = 1`), with the uniform modulus constant. -/
def CXStmtOstThreeUnif : Prop := ∀ a, CXStmtIsOst a → CXStmtPartThreeConclUnif a 1

/-- Paper: master:C (iii) for complete finite quadratic-unit expansions (unit base, `N = 1`),
with the uniform modulus constant. -/
def CXStmtQuadThreeUnif : Prop := ∀ a, CXStmtIsQuad a → CXStmtPartThreeConclUnif a 1

/-- Paper: Main Theorem master:C, part (iii), with the components of `MasterCPartThree` and
the cylinder clause in the uniform form: one modulus constant `M₀` ("The finite quotient
supplies a fixed positive integer `M₀`", eq:main-pisot-prime-constant) for all cylinders and
all polynomials of a given sequence. -/
def MasterCPartThreeUnif : Prop :=
  CXStmtDigitsThreeUnif ∧ CXStmtAddrThreeUnif ∧ CXStmtRankThreeUnif ∧ CXStmtOstThreeUnif ∧
    CXStmtQuadThreeUnif

theorem masterCPartThree_of_unif (H : MasterCPartThreeUnif) : MasterCPartThree :=
  ⟨fun a N ha => cxstmtPartThreeConcl_of_unif (H.1 a N ha),
    fun a N ha => cxstmtPartThreeConcl_of_unif (H.2.1 a N ha),
    fun a N ha => cxstmtPartThreeConcl_of_unif (H.2.2.1 a N ha),
    fun a ha => cxstmtPartThreeConcl_of_unif (H.2.2.2.1 a ha),
    fun a ha => cxstmtPartThreeConcl_of_unif (H.2.2.2.2 a ha)⟩

/-- Paper: c:pisot-morphic ("If `τ` is primitive [...] it also has the prime limits in
Theorem c:finite-state-primes"), as `CXStmtMorThree` with the uniform modulus constant (not part
of `MasterCPartThreeUnif`, as morphic words are not part of `MasterCPartThree`). -/
def CXStmtMorThreeUnif : Prop :=
  ∀ a N, CXStmtIsMorphicPrim a N →
    (∀ (h : ℕ) (Φ : (Fin h → ℂ) → ℂ) (M : ℕ), 1 ≤ M → ∀ r : ZMod M,
      HasProgressionMean (cfprmCyl a Φ) M r) ∧ CXStmtPartThreeConclUnif a N

theorem cxstmtMorThree_of_unif (H : CXStmtMorThreeUnif) : CXStmtMorThree :=
  fun a N ha => ⟨(H a N ha).1, cxstmtPartThreeConcl_of_unif (H a N ha).2⟩

end GelfondSarnak.PisotNumeration
