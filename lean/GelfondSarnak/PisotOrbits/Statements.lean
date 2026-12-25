import GelfondSarnak.PisotNumeration.MasterC
import GelfondSarnak.PisotNumeration.CFPrVStmt
import GelfondSarnak.PisotNumeration.CXQudDefs
import GelfondSarnak.Pisot.TraceAddress
import GelfondSarnak.Pisot.QuotientLift
import GelfondSarnak.Arithmetic.TransferInterface

/-!
# Further statements around `master:C`

Paper, Main Theorem `master:C` and the results behind it, in the form of the paper where the
theorems of `GelfondSarnak/Pisot/` and `GelfondSarnak/PisotNumeration/` cover only a part:

* `master:C` without hypothesis in three components (`MasterCStatement`);
* `c:trace-address`: the main clause for every Pisot number (integral case `β = k ≥ 2` with
  `m = 1`) and both reading directions (`CTraceAddressStatement`); the morphic clause with the
  criterion `M^{i₀}f(M)u = 0` on the reachable letters (`CTraceAddressMorphicStatement`); the
  bound `i₀ ≤ #reachable letters` (`CTraceCriterionBoundStatement`); the equivalence of the
  criterion with exact eventual traces (`CTraceCriterionTraceStatement`);
* `c:pisot-morphic`: orbit estimate, finite test, prime limits without hypotheses, the
  "In particular" clause and irreducible Pisot substitutions;
* `c:pisot-character`, case (B): the exponent independent of the entry table `λ`;
* `c:finite-state-primes`: the modulus `M₀ = C_{β,c}D₀` with `D₀ = ord Ξ(1)` of the frame;
* `ccost:pair-transfer`: the averaged prime-pair hypothesis and the sufficient condition;
* `c:quadratic-finiteness`: finite greedy expansions of all nonnegative `t ∈ 𝒪` (Lean has
  them only for nonnegative integers);
* `ccost:fold`: the fold form for every `t ∈ 𝒪` with `t, t' ≥ 0`, its converse, the transition
  and the depth formula `ccost:fold-depth`.

This file contains only definitions; the statements are proved in the other files of this
directory.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotOrbits

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration GelfondSarnak.Automata GelfondSarnak.Targets
open Filter Topology ComplexConjugate

/-! ## 1. Main Theorem `master:C` without the premise `WeakFiniteness` -/

/-- Paper: `master:C` (i), first row of Table `tab:numeration-scores` ("Nonintegral Pisot `β` |
Genuine digits at `i ≥ 0` | `|f_β(1)|`"), Theorem `c:pisot-character`, case (P)
("In case (P) use `z(v) = z_+(v/c)`"). This is the body of `PisotNumeration.MasterCRowOne` without its
premise `WeakFiniteness`. -/
def MasterCRowOneStatement : Prop :=
  ∀ (D : PisotRowData) (k : ℕ), PisotCharacterBound D.β D.c D.P D.S k

/-- Paper: `master:C` (i), rows "Quadratic unit `β² − aβ − 1 = 0`, `a ≥ 1` | Entire finite
expansion | `a`" and "Quadratic unit `β² − aβ + 1 = 0`, `a ≥ 3` | Entire finite expansion |
`2(a − 2)`"; Theorem `c:quadratic-character` (main bound). This is the body of
`PisotNumeration.CQuadCharacterStatement` without its premise `WeakFiniteness`. -/
def CQuadCharacterUncondStatement : Prop :=
  ∀ (q : CQuadData) (F : CQuadScore) (P : Polynomial ℚ), IntegerValued P →
    1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∀ J : Finset ℕ, J.Nonempty → (P.natDegree = 1 → J.card = 1) → ∀ k : ℕ,
      CCharScoreBound (cquadScore q.β F) (cquadDF q F) P J k

/-- Paper: Theorem `c:rank-character` ("Under (c:rank-trace), the bound
(c:pisot-character-bound) holds with `z_G` in place of `z`, with the same obstruction
`D = |f(1)|` and the same quantifiers"); row "Trace-rank language | Rank digits and fixed
terminal table | `|f_β(1)|`" of `master:C` (i). This is the body of `PisotNumeration.CRankStatement`
without its premise `WeakFiniteness`. The last sentence of the theorem ("In particular its
residue-word law is the formula of Corollary `c:preperiod-residue`") is
`PisotResidues.CRankResidueWordStatement`. -/
def CRankCharacterStatement : Prop :=
  ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
    ∀ (m : ℝ → ℕ), (∀ a ∈ caps β, 0 < m a) → ∀ (bstar : ℝ → ℕ → ℤ) (c : Fld β),
    0 < (c : ℝ) → CRankTrace β m c →
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∀ S : Finset ℕ, S.Nonempty → (P.natDegree = 1 → S.card = 1) → ∀ k : ℕ,
      CCharScoreBound (crankScore β m bstar) (resonanceD β) P S k

/-- Paper: `master:C` (i), all rows of Table `tab:numeration-scores` ("Let `z` and `D_z` be
one of the scores and integers in Table tab:numeration-scores. [...] Then for some `c > 0`,
(eq:main-pisot-character)"), with no premise. -/
def MasterCPartOneStatement : Prop :=
  MasterCRowOneStatement ∧ CCharCaseBStatement ∧ CQuadCharacterUncondStatement ∧
    CRankCharacterStatement ∧ COstCharacterStatement

/-- Paper: Main Theorem `master:C` ("Numeration, polynomial orbits, and prime means. The
following assertions hold."), parts (i), (ii), (iii) and the uniform form of (iii), with no
premise: `PisotNumeration.MasterC` with `MasterCPartOne` replaced by `MasterCPartOneStatement`. -/
def MasterCStatement : Prop :=
  MasterCPartOneStatement ∧ MasterCPartTwo ∧ MasterCPartThree ∧ MasterCPartThreeUnif

/-! ## 2. Theorem `c:trace-address` -/

/-- Paper: Theorem `c:trace-address` ("Finite-state conversion of trace addresses"), main
clause: "Let `β` be a Pisot number, allowing the integer case `β = k ≥ 2`. Consider a finite
directed graph of address edges `e`, with a regular language of finite paths and a finite
terminal choice `b`. At index `i` the integer cost of edge `e` is `U_e(i)`, and for some fixed
`i₀`, `U_e(i) = Tr(c_e β^i)` (`i ≥ i₀`), `c_e ∈ ℚ(β)`. Assign the address the integer value
`v = b + ∑_i U_{e_i}(i)` and a label from a finite alphabet. Suppose every `v ≥ 0` has at least
one address and all its addresses give the same label. There is a fixed integer `m ≥ 1` and a
finite automaton reading the genuine nonnegative greedy digits of `mv` which returns that
label. It may read in either direction and ignores additional high zeros. For integral `β` one
may take `m = 1`."

Formal reading as in `Pisot.TraceAddressTheorem` (paths from the start vertex of a finite
graph, labels at the terminal choice; a label computed by an automaton along the path is
covered by the product system `PisotNumeration.cxadrProd`), with three additions: every Pisot `β`
(integers `≥ 2` included), `m = 1` for integral `β`, and one automaton for each reading
direction (`creadOriented .lowFirst` reverses the padded high-first word). "Ignores additional
high zeros": the output is the same for every admissible number `K + 1` of places. -/
def CTraceAddressStatement : Prop :=
  ∀ (β : ℝ), IsPisot β →
  ∀ (L : Type) (A : AddressSystem L) (i0 : ℕ) (c : A.E → Fld β),
    (∀ e i, i0 ≤ i → ((A.cost e i : ℤ) : ℚ) = Algebra.trace ℚ (Fld β) (c e * gen β ^ i)) →
  ∀ lab : ℕ → L,
    (∀ v : ℕ, ∃ l y b, A.IsAddress v l y b) →
    (∀ v : ℕ, ∀ l y b, A.IsAddress v l y b → A.label y b = lab v) →
    ∃ m : ℕ, 1 ≤ m ∧ ((∃ n : ℤ, (n : ℝ) = β) → m = 1) ∧
    ∀ dir : CReadDir, ∃ (S : Type) (_ : Fintype S) (M : Automaton (⌊β⌋₊ + 1) S) (o : S → L),
      ∀ v K : ℕ, ((m * v : ℕ) : ℝ) < β ^ (K + 1) →
        lab v = o (M.run (creadOriented dir
          ((greedyDigitsAt β ((m * v : ℕ) : ℝ) K).map (digitLetter ⌊β⌋₊))) M.initial)

/-- The reachable letters of a morphic presentation (letters occurring in some `σ^k(a_*)`), as
a type. -/
abbrev CReach (P : Morphic.MorphicPresentation) : Type :=
  {b : P.Letter // cxstmtMorReachable P b}

/-- Paper: c:trace-address, c:pisot-morphic. "`M` the row incidence matrix on reachable
letters": `M_{bc} = |σ(b)|_c` for reachable `b, c`. -/
def creachInc (P : Morphic.MorphicPresentation) : Matrix (CReach P) (CReach P) ℤ :=
  fun b c => P.incidence b.1 c.1

/-- Paper: c:trace-address, c:pisot-morphic. The output-length column `u_a = |π(a)|` on the
reachable letters. -/
def creachLen (P : Morphic.MorphicPresentation) : CReach P → ℤ := fun b => P.tileLen 0 b.1

open Classical in
/-- Paper: (c:trace-criterion) "`M^{i₀} f(M) u = 0` on the reachable letters", for an integer
polynomial `f`. -/
def CTraceCriterion (P : Morphic.MorphicPresentation) (f : Polynomial ℤ) (i0 : ℕ) : Prop :=
  ((creachInc P) ^ i0 * Polynomial.aeval (creachInc P) f).mulVec (creachLen P) = 0

/-- Paper: c:trace-address, "In particular" clause: "If such an `i₀` exists, it can be chosen
no larger than the number of reachable letters"; c:pisot-morphic: "The finite test need only
try `i₀` up to the number of reachable letters." Stated for every integer polynomial `f`. -/
def CTraceCriterionBoundStatement : Prop :=
  ∀ (P : Morphic.MorphicPresentation) (f : Polynomial ℤ),
    (∃ i0 : ℕ, CTraceCriterion P f i0) ↔
      ∃ i0 : ℕ, i0 ≤ Nat.card (CReach P) ∧ CTraceCriterion P f i0

/-- Paper: proof of c:trace-address ("Condition (c:trace-criterion) is the recurrence `f` for
every reachable scalar length sequence beyond `i₀`. Nonsingularity of the trace pairing
determines `c_a` from the first `d` values there; the recurrence then gives
`|πτ^i(a)| = Tr(c_a β^i)` for all `i ≥ i₀`. [...] exact eventual traces conversely give
(c:trace-criterion)"): for a Pisot number `β` with minimal polynomial `f`, the matrix criterion
on the reachable letters is equivalent to exact eventual traces of the reachable output
lengths (`PisotNumeration.CXStmtMorTrace`, the hypothesis of `master:C` (ii), last sentence). -/
def CTraceCriterionTraceStatement : Prop :=
  ∀ (P : Morphic.MorphicPresentation) (β : ℝ), IsPisot β →
    ((∃ i0 : ℕ, CTraceCriterion P (minpoly ℤ β) i0) ↔ CXStmtMorTrace P β)

/-- Paper: Theorem `c:trace-address`, "In particular" clause: "let `τ` have incidence matrix
`M` in row convention, let `u_a = |π(a)|`, and suppose the nested prefixes defining
`πτ^∞(a_*)` have unbounded output length. The conclusion applies when `M^{i₀}f(M)u = 0` on the
reachable letters, where `f` is the minimal polynomial of `β`. [...] Erasures in the output
morphism are allowed." Every Pisot `β` (integral included, then `m = 1`), both reading
directions; the label of `v` is the letter `w(v)` of the morphic word (`MorphicPresentation`
allows erasing substitutions and outputs and requires unbounded output prefixes). -/
def CTraceAddressMorphicStatement : Prop :=
  ∀ (P : Morphic.MorphicPresentation) (β : ℝ), IsPisot β →
    (∃ i0 : ℕ, CTraceCriterion P (minpoly ℤ β) i0) →
    ∃ m : ℕ, 1 ≤ m ∧ ((∃ n : ℤ, (n : ℝ) = β) → m = 1) ∧
    ∀ dir : CReadDir, ∃ (S : Type) (_ : Fintype S) (M : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ),
      ∀ v K : ℕ, ((m * v : ℕ) : ℝ) < β ^ (K + 1) →
        P.word v = o (M.run (creadOriented dir
          ((greedyDigitsAt β ((m * v : ℕ) : ℝ) K).map (digitLetter ⌊β⌋₊))) M.initial)

/-! ## 3. Corollary `c:pisot-morphic` -/

/-- Paper: Corollary `c:pisot-morphic` ("A decidable Pisot-morphic class"), first sentence:
"Let `τ` be a substitution, `π` an output morphism, possibly erasing, and suppose the nested
prefixes defining `πτ^∞(a_*)` have unbounded output length. Let `M` be the row incidence matrix
on reachable letters and `u_a = |π(a)|`. If, for the minimal polynomial `f` of one nonintegral
Pisot number, `M^{i₀}f(M)u = 0` for some `i₀`, the resulting word satisfies the fixed-cylinder
polynomial orbit estimate of Theorem c:finite-state-orbit, including its coefficient-uniform
real twists and arbitrary progressions." -/
def CPisotMorphicOrbitStatement : Prop :=
  ∀ (P : Morphic.MorphicPresentation) (β : ℝ), IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
    (∃ i0 : ℕ, CTraceCriterion P (minpoly ℤ β) i0) → CXStmtPartTwoConcl P.word

/-- The prime conclusion of c:pisot-morphic for one word `a` in a base of norm `N`: the
progression means of every cylinder exist (Lemma `c:primitive-means`) and the prime limits of
Theorem `c:finite-state-primes` hold, with one modulus constant `M₀` for all cylinders and
polynomials (the body of `PisotNumeration.CXStmtMorThreeUnif`). -/
def CPisotMorphicPrimeConcl (a : ℕ → ℂ) (N : ℕ) : Prop :=
  (∀ (h : ℕ) (Φ : (Fin h → ℂ) → ℂ) (M : ℕ), 1 ≤ M → ∀ r : ZMod M,
    HasProgressionMean (cfprmCyl a Φ) M r) ∧ CXStmtPartThreeConclUnif a N

/-- Paper: Corollary `c:pisot-morphic`: "If `τ` is primitive, including for the possibly
erasing word morphism `π` above, it also has the prime limits in Theorem
c:finite-state-primes." Matrix criterion on the reachable letters. -/
def CPisotMorphicPrimeStatement : Prop :=
  ∀ (P : Morphic.MorphicPresentation) (β : ℝ), IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
    (∃ i0 : ℕ, CTraceCriterion P (minpoly ℤ β) i0) → P.Primitive →
    CPisotMorphicPrimeConcl P.word (cfprmNβ β)

/-- Paper: Corollary `c:pisot-morphic` in the trace form of `master:C` (ii), without the
hypotheses `WeakFiniteness` and `GRHDirichlet` of `PisotNumeration.masterC_morphicPrimes_holds` and
`PisotNumeration.masterC_morphicPrimesUnif_holds`. -/
def CMorphicPrimesStatement : Prop := CXStmtMorThree ∧ CXStmtMorThreeUnif

/-- Paper: Corollary `c:pisot-morphic`, "In particular this applies if `τ` is primitive, its
Perron root is `β > 1`, and every other nonzero eigenvalue is a conjugate of `β` of modulus
below one, with characteristic polynomial `f(x)x^e`." Hypotheses: `τ` primitive, `β` a
nonintegral Pisot number, `charpoly M = f_β · X^e` (this determines the nonzero eigenvalues;
the Perron root is then `β`, so it is not assumed separately). Conclusions: the orbit estimate
and the prime limits of the corollary. -/
def CPisotMorphicSpectralStatement : Prop :=
  ∀ (P : Morphic.MorphicPresentation) (β : ℝ), IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
    P.Primitive → ∀ e : ℕ, P.incidence.charpoly = minpoly ℤ β * Polynomial.X ^ e →
    CXStmtPartTwoConcl P.word ∧ CPisotMorphicPrimeConcl P.word (cfprmNβ β)

/-- Paper: Corollary `c:pisot-morphic`, "It applies to every irreducible Pisot substitution
and every fixed word morphism of its fixed point with infinite output, including erasure." An
irreducible Pisot substitution: the characteristic polynomial of the incidence matrix is
irreducible over `ℚ` and has a Pisot root `β` (necessarily its Perron root); `β` nonintegral,
as everywhere in the corollary. The word is `π` applied to the fixed point of the prolongable
substitution, with unbounded output (`MorphicPresentation`). Conclusions: the orbit estimate
and, since such substitutions are primitive, the prime limits. -/
def CPisotMorphicIrreducibleStatement : Prop :=
  ∀ (P : Morphic.MorphicPresentation) (β : ℝ), IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
    Irreducible (P.incidence.charpoly.map (Int.castRingHom ℚ)) →
    Polynomial.aeval β P.incidence.charpoly = 0 →
    CXStmtPartTwoConcl P.word ∧ CPisotMorphicPrimeConcl P.word (cfprmNβ β)

/-! ## 4. Theorem `c:pisot-character`: the exponent does not depend on `λ` -/

/-- The estimate (c:pisot-character-bound) for the score `z` with obstruction `D_z` and a given
exponent `c₂`: the body of `PisotNumeration.CCharScoreBound` after `∃ c₂, 0 < c₂ ∧`. -/
def CCharScoreBoundAt (z : ℤ → ℤ) (Dz : ℕ) (P : Polynomial ℚ) (S : Finset ℕ) (k : ℕ)
    (c₂ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ X : ℝ, 2 ≤ X → ∀ (w : ArithmeticWeight) (cut : ProgressionCut),
      1 ≤ cut.lower → cut.upper ≤ X →
      ∀ (b : ℕ → ℕ) (θ : ℕ → ℝ) (Q : Polynomial ℝ), Q.natDegree ≤ k →
        ∀ j₀ ∈ S,
          ‖∑ n ∈ cut.indices ⌊X⌋₊, (w.value n : ℂ) *
              eR (Q.eval (n : ℝ) + ∑ j ∈ S, θ j * (z (intEval P (n + j) + b j) : ℝ))‖ ≤
            C * X * Real.log (2 * X) ^ 6 * X ^ (-(c₂ * distZ ((Dz : ℝ) * θ j₀) ^ 2))

/-- Paper: Theorem `c:pisot-character`, case (B), with the exponent chosen before the entry
table: "There is `c₂ > 0` such that [...] (c:pisot-character-bound). [...] The exponent is
independent of the entry table `λ`; its values only affect terminal factors of modulus one."
As `PisotNumeration.CCharCaseBStatement` (`d ≥ 3` or `N_β > 1`, full preperiod score `z_λ`, `λ(0) = 0`
as in Lemma `c:preperiod-entry`) with `∃ c₂` moved before `∀ λ`; the constant `C` may depend on
`λ` ("Its constants depend on the fixed data"). -/
def CCharCaseBUniformStatement : Prop :=
  ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
    (3 ≤ dimP β ∨ 1 < calgNβ β) →
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∀ S : Finset ℕ, S.Nonempty → (P.natDegree = 1 → S.card = 1) → ∀ k : ℕ,
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ lam : ℝ → ℤ, lam 0 = 0 →
      CCharScoreBoundAt (ccharPreperiodScore β lam) (resonanceD β) P S k c₂

/-! ## 5. Theorem `c:finite-state-primes`: the modulus `M₀ = C_{β,c}D₀` -/

/-- The cylinder clause of `c:finite-state-primes` for the sequence `a` with the moduli
`M_R = M₀N^R` for a given `M₀`: the body of `PisotNumeration.CXStmtPrmCylUnif a N` after
`∃ M₀, 0 < M₀ ∧`. -/
def CXStmtPrmCylAt (a : ℕ → ℂ) (N M₀ : ℕ) : Prop :=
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

/-- Paper: Theorem `c:finite-state-primes`, "For the product machine reading `F`, take `D₀` as
in Section c:terminal, and put `M_R = C_{β,c}D₀N_β^R`", with Section `c:terminal` ("Let
`D₀ = ord(Ξ(1))` for that product machine") and Lemma `c:ray-tori` ("There is a fixed
`C_{β,c} ∈ ℤ_{>0}`"), for the sequences of case 1 of `c:finite-state-orbit`: there is
`C_{β,c} > 0` depending only on `β` and `c` such that for every reading `(A, o, dir, z)` and
every frame `Fr` (Section `c:frames`) of the low-first form `lowFirst (creadHigh A dir)` of the
machine, the cylinder clause holds with `M₀ = C_{β,c} · ord Ξ_Fr(1)`. `D₀` is taken for the
reading machine itself, not for its `h₀`-fold product (documented deviation: `M₀` does not
depend on the cylinder width). -/
def CFinStatePrimesModulusStatement : Prop :=
  ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
  ∀ c : Fld β, 0 < (c : ℝ) →
  ∃ Cβc : ℕ, 0 < Cβc ∧
  ∀ (S : Type) [Fintype S] [DecidableEq S] (A : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ)
    (dir : CReadDir) (z : Option ℂ) (Fr : PisotFrame (lowFirst (creadHigh A dir)) β),
    CXStmtPrmCylAt (creadSeq β (c : ℝ) A o dir z) (cfprmNβ β) (Cβc * Fr.D0 (Nat.succ_pos _))

/-! ## 6. Lemma `ccost:pair-transfer` -/

/-- The primes `p` with `M ≤ p < 2M`. -/
def cptPrimes (M : ℝ) : Finset ℕ :=
  (Finset.range ⌈2 * M⌉₊).filter fun p => p.Prime ∧ M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M

/-- The integers `m` with `M ≤ m < 2M`. -/
def cptInts (M : ℝ) : Finset ℕ :=
  (Finset.range ⌈2 * M⌉₊).filter fun m => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M

/-- Paper: ccost:pair-transfer, `R_X(m, m'; Y) = Y^{−1} sup_J |∑_{y ∈ J} F_X(my)
conj(F_X(m'y))|`, "where `J ⊆ [Y, 2Y)` is an interval on which both products belong to
`[X, 2X)`". -/
def cptCorr (F : ℕ → ℂ) (X : ℝ) (m m' : ℕ) (Y : ℝ) : ℝ :=
  Y⁻¹ * sSup {r : ℝ | ∃ J : Arithmetic.SummationInterval Y,
    (∀ y ∈ J.indices, X ≤ ((m * y : ℕ) : ℝ) ∧ ((m * y : ℕ) : ℝ) < 2 * X ∧
      X ≤ ((m' * y : ℕ) : ℝ) ∧ ((m' * y : ℕ) : ℝ) < 2 * X) ∧
    r = ‖∑ y ∈ J.indices, F (m * y) * conj (F (m' * y))‖}

/-- Paper: ccost:pair-transfer, the hypothesis "uniformly over these boxes [...]
`(log(2M)/M)² ∑_{M ≤ p, p' < 2M, p, p' prime} R_X(p, p'; Y) ≤ E_b(X)`", for the boxes
`M, Y > X^b/2`, `X/4 < MY < 2X`. -/
def CPairBoxHyp (F : ℕ → ℂ) (X b E : ℝ) : Prop :=
  ∀ M Y : ℝ, X ^ b / 2 < M → X ^ b / 2 < Y → X / 4 < M * Y → M * Y < 2 * X →
    (Real.log (2 * M) / M) ^ 2 * ∑ p ∈ cptPrimes M, ∑ p' ∈ cptPrimes M, cptCorr F X p p' Y ≤ E

/-- Paper: Lemma `ccost:pair-transfer` ("Prime-pair transfer without a logarithmic loss"):
"Let `|F_X| ≤ 1` on `[X, 2X)` and fix `0 < b < 1/10`. [...] Suppose uniformly over these boxes
[...] that `(log(2M)/M)² ∑_{p,p'} R_X(p, p'; Y) ≤ E_b(X)`. For every multiplicative `|u| ≤ C`,
uniformly over intervals `I ⊆ [X, 2X)`, `X^{−1} |∑_{n ∈ I} u(n)F_X(n)| ≪_C
b + (log X)^{−1} + √E_b(X)`." The implied constant depends only on `C`; multiplicative means
multiplicative on coprime arguments. -/
def CPairTransferStatement : Prop :=
  ∀ C : ℝ, 0 < C → ∃ K : ℝ, 0 ≤ K ∧
  ∀ X b E : ℝ, 2 ≤ X → 0 < b → b < 1 / 10 →
  ∀ F : ℕ → ℂ, (∀ n : ℕ, X ≤ (n : ℝ) → (n : ℝ) < 2 * X → ‖F n‖ ≤ 1) →
  CPairBoxHyp F X b E →
  ∀ u : ℕ → ℂ, Morphic.CoprimeMultiplicative u → (∀ n, ‖u n‖ ≤ C) →
  ∀ I : Arithmetic.SummationInterval X,
    X⁻¹ * ‖∑ n ∈ I.indices, u n * F n‖ ≤ K * (b + (Real.log X)⁻¹ + Real.sqrt E)

/-- Paper: Lemma `ccost:pair-transfer`, last sentence: "It suffices that
`R_X ≤ ε_b(X) + D_X`, `ε_b(X) → 0`, `D_X ≥ 0`, and the average of `D_X` over all integer pairs
is `o_b((log X)^{−2})`." For a family `F_X` and a fixed `b`: if `R_X(p, p'; Y) ≤ ε(X) +
D_X(p, p'; Y)` on the prime pairs of every box, `ε(X) → 0`, `D_X ≥ 0`, and
`(log X)² M^{−2} ∑_{M ≤ m, m' < 2M} D_X(m, m'; Y) → 0` uniformly over the boxes, then the
hypothesis of the lemma holds for all large `X` with some `E_b(X) → 0` (and the lemma gives
`X^{−1}|∑_{n ∈ I} u(n)F_X(n)| ≪_C b + o(1)`). -/
def CPairTransferSufficientStatement : Prop :=
  ∀ b : ℝ, 0 < b → b < 1 / 10 →
  ∀ F : ℝ → ℕ → ℂ, (∀ (X : ℝ) (n : ℕ), X ≤ (n : ℝ) → (n : ℝ) < 2 * X → ‖F X n‖ ≤ 1) →
  ∀ (ε : ℝ → ℝ) (D : ℝ → ℕ → ℕ → ℝ → ℝ), Tendsto ε atTop (𝓝 0) →
  (∀ X m m' Y, 0 ≤ D X m m' Y) →
  (∀ X M Y : ℝ, 2 ≤ X → X ^ b / 2 < M → X ^ b / 2 < Y → X / 4 < M * Y → M * Y < 2 * X →
    ∀ p ∈ cptPrimes M, ∀ p' ∈ cptPrimes M, cptCorr (F X) X p p' Y ≤ ε X + D X p p' Y) →
  (∀ δ : ℝ, 0 < δ → ∀ᶠ X in atTop, ∀ M Y : ℝ, X ^ b / 2 < M → X ^ b / 2 < Y →
    X / 4 < M * Y → M * Y < 2 * X →
    Real.log X ^ 2 * ((M ^ 2)⁻¹ * ∑ m ∈ cptInts M, ∑ m' ∈ cptInts M, D X m m' Y) ≤ δ) →
  ∃ E : ℝ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ᶠ X in atTop, CPairBoxHyp (F X) X b (E X)

/-! ## 7. Lemma `ccost:fold` -/

/-- Paper: Section `ccost:fold-section`, `t = x + yβ ∈ 𝒪 = ℤ[β]`. -/
def cfoldT (q : CQuadData) (x y : ℤ) : ℝ := x + y * q.β

/-- Paper: Section `ccost:fold-section`, the conjugate `t' = x + yγ` with `γ = a − β`
(`CQuadData.γ`; `γ = −β^{−1}` for `σ = −1`, `γ = β^{−1}` for `σ = 1`). -/
def cfoldT' (q : CQuadData) (x y : ℤ) : ℝ := x + y * q.γ

/-- Paper: Lemma `c:quadratic-finiteness`, first sentences, negative norm: "For `σ = −1`,
every nonnegative `t ∈ 𝒪` has a finite greedy expansion. In particular, if `t, t' ≥ 0`, both
conjugate elements have finite greedy expansions." Finite greedy expansion: the greedy remainder
`r_l(t)` vanishes for all `l ≤ −m` (as in `CQuadData.cquad_finite`, which covers only
nonnegative integers). Used for `ccost:fold` ("both expansions are finite, by Lemma
c:quadratic-finiteness"). -/
def CQuadFinitenessNegStatement : Prop :=
  ∀ q : CQuadData, q.σ = -1 → ∀ x y : ℤ, 0 ≤ cfoldT q x y →
    ∃ m : ℕ, ∀ l : ℤ, l ≤ -(m : ℤ) → cqRem q.β (cfoldT q x y) l = 0

/-- Paper: Lemma `c:quadratic-finiteness`, positive norm: "For `σ = 1`, every `t ∈ 𝒪` with
`t, t' ≥ 0` has a finite greedy expansion." It is not used in the proof of `ccost:fold`. -/
def CQuadFinitenessPosStatement : Prop :=
  ∀ q : CQuadData, q.σ = 1 → ∀ x y : ℤ, 0 ≤ cfoldT q x y → 0 ≤ cfoldT' q x y →
    ∃ m : ℕ, ∀ l : ℤ, l ≤ -(m : ℤ) → cqRem q.β (cfoldT q x y) l = 0

/-- Paper: (ccost:fold-form) "`u_k − U_k = h_k − h_{k−1}`, `v_k + V_k = a h_k`" with
`(u_k, v_k) = (d_{2k}, d_{2k+1})`, `(U_k, V_k) = (D_{2k}, D_{2k+1})`, for all `k ∈ ℤ`. -/
def CFoldRel (a : ℤ) (d D h : ℤ → ℕ) : Prop :=
  ∀ k : ℤ, ((d (2 * k) : ℤ) - D (2 * k) = (h k : ℤ) - h (k - 1)) ∧
    ((d (2 * k + 1) : ℤ) + D (2 * k + 1) = a * h k)

/-- Paper: Lemma `ccost:fold`, first assertion: "In this subsection `β² = aβ + 1`, `a ≥ 1`,
and `γ = −β^{−1}`. [...] For `t ∈ 𝒪` with `t, t' ≥ 0` both expansions are finite [...]. Put
`d_i = e_i(t)`, `D_i = e_{−i}(t')` [...]. There is a finitely supported binary sequence `h_k`
such that (ccost:fold-form)." Here `e_l(x) = cqDig β x l` (two-sided greedy digits). -/
def CFoldFormStatement : Prop :=
  ∀ q : CQuadData, q.σ = -1 → ∀ x y : ℤ, 0 ≤ cfoldT q x y → 0 ≤ cfoldT' q x y →
    ∃ h : ℤ → ℕ, (∀ k, h k ≤ 1) ∧ (∃ K : ℕ, ∀ k : ℤ, (K : ℤ) ≤ |k| → h k = 0) ∧
      CFoldRel q.a (fun i => cqDig q.β (cfoldT q x y) i)
        (fun i => cqDig q.β (cfoldT' q x y) (-i)) h

/-- Paper: Lemma `ccost:fold`, second assertion: "Conversely, two finite legal words
satisfying these relations represent conjugate values." Legal: digits `≤ a`, each `a` followed
by zero towards lower powers ("In this norm a word is greedy exactly when each `a` is followed by
zero towards lower powers"); for `D` the powers are `β^{−i}`, so `D_i = a` forces `D_{i+1} = 0`.
Conclusion: the values `∑ d_i β^i` and `∑ D_i β^{−i}` are `t` and `t'` for one `t ∈ 𝒪`, and
("Legality gives the greedy words") the words are the greedy expansions of `t` and `t'`. -/
def CFoldConverseStatement : Prop :=
  ∀ q : CQuadData, q.σ = -1 → ∀ (d D h : ℤ → ℕ) (K : ℕ),
    (∀ i : ℤ, (K : ℤ) ≤ |i| → d i = 0 ∧ D i = 0) →
    (∀ i, d i ≤ q.a.toNat ∧ (d i = q.a.toNat → d (i - 1) = 0)) →
    (∀ i, D i ≤ q.a.toNat ∧ (D i = q.a.toNat → D (i + 1) = 0)) →
    (∀ k, h k ≤ 1) → CFoldRel q.a d D h →
    ∃ x y : ℤ, ∑ᶠ i : ℤ, (d i : ℝ) * q.β ^ i = cfoldT q x y ∧
      ∑ᶠ i : ℤ, (D i : ℝ) * q.β ^ (-i) = cfoldT' q x y ∧
      (∀ i, cqDig q.β (cfoldT q x y) i = d i) ∧ (∀ i, cqDig q.β (cfoldT' q x y) (-i) = D i)

/-- Paper: Lemma `ccost:fold`, (ccost:fold-transition): "Reading `(u_k, v_{k−1})` in
decreasing `k`, starting with `h_k = 0` above the support, gives
`h_{k−1} = 1_{{v_{k−1} > 0} ∪ {u_k = 0, h_k = 1}}`, `U_k = u_k + h_{k−1} − h_k`,
`V_{k−1} = a h_{k−1} − v_{k−1}`." Every binary `h` with (ccost:fold-form) for the digits of
`t, t'` obeys the transition (so `h` is computed from the top by it). -/
def CFoldTransitionStatement : Prop :=
  ∀ q : CQuadData, q.σ = -1 → ∀ x y : ℤ, 0 ≤ cfoldT q x y → 0 ≤ cfoldT' q x y →
  ∀ h : ℤ → ℕ, (∀ k, h k ≤ 1) →
    CFoldRel q.a (fun i => cqDig q.β (cfoldT q x y) i)
      (fun i => cqDig q.β (cfoldT' q x y) (-i)) h →
  ∀ k : ℤ,
    h (k - 1) = (if 0 < cqDig q.β (cfoldT q x y) (2 * k - 1) ∨
        (cqDig q.β (cfoldT q x y) (2 * k) = 0 ∧ h k = 1) then 1 else 0) ∧
    (cqDig q.β (cfoldT' q x y) (-(2 * k)) : ℤ) =
      cqDig q.β (cfoldT q x y) (2 * k) + h (k - 1) - h k ∧
    (cqDig q.β (cfoldT' q x y) (-(2 * k - 1)) : ℤ) =
      q.a * h (k - 1) - cqDig q.β (cfoldT q x y) (2 * k - 1)

/-- Paper: Lemma `ccost:fold`, (ccost:fold-depth): "For a positive integer `v` the terminal
depth is `j(v) = 2⌈½⌊log_β v⌋⌉`." The terminal depth is the depth of the lowest nonzero digit
(`CQuadData.cxqudDepth`, Lemma `c:quadratic-reflection`). -/
def CFoldDepthStatement : Prop :=
  ∀ q : CQuadData, q.σ = -1 → ∀ v : ℕ, 1 ≤ v →
    (q.cxqudDepth v : ℤ) = 2 * ⌈(⌊Real.logb q.β v⌋ : ℝ) / 2⌉

end GelfondSarnak.PisotOrbits
