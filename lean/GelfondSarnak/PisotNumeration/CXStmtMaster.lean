import GelfondSarnak.PisotNumeration.CXStmtSystems
import GelfondSarnak.PisotNumeration.CXStmtTwoSided

/-!
# The statements of parts (ii) and (iii)

Paper, Main Theorem `master:C` (ii) and (iii) (`sections/pisot.tex`), with Theorems
`c:finite-state-orbit`, `c:finite-state-primes`, `c:trace-address`, `c:ostrowski-automata`,
`c:full-automata` and Corollary `c:pisot-morphic` (Appendix `pisot.tex`).

## Part (ii)

One proposition per system of the main text (the systems and sequences are in
`CXStmtSystems.lean`, the conclusions in `CXStmtConcl.lean` and `CXStmtTwoSided.lean`):

* `CXStmtDigitsTwo` (positive genuine Pisot digits, case 1 of c:finite-state-orbit),
  `CXStmtAddrTwo` (regular trace-address systems, case 3; the route of the Ostrowski, rank and
  morphic systems), `CXStmtRankTwo` (trace-rank systems, case 2), `CXStmtOstTwo` (eventually
  periodic Ostrowski, c:ostrowski-automata), `CXStmtQuadTwo` (complete finite quadratic-unit
  expansions), `CXStmtMorTwo` (morphic words, last sentence of (ii), c:pisot-morphic): the power
  estimate eq:main-pisot-orbit and the qualitative clause with the general weights
  (`CXStmtPartTwoConcl`).
* `CXStmtPreTwo` (finite-preperiod readings with the entry state as a terminal symbol,
  c:full-automata): the power estimate, and the continuous conclusion for Möbius and Liouville
  only ("For general full-preperiod readings, the continuous conclusion here is stated for
  Möbius and Liouville").
* `CXStmtTwoSidedTwo`, `CXStmtTwoSidedPre`: "These assertions include the two-sided language
  systems and their continuous factors" (power clause for subshift factors, qualitative clause
  for all continuous factors; Möbius and Liouville only for the preperiod readings).
* `MasterCPartTwo`: the conjunction.

## Part (iii)

* `CXStmtDigitsThree`, `CXStmtAddrThree`, `CXStmtRankThree`, `CXStmtOstThree`,
  `CXStmtQuadThree`: the prime limits of c:finite-state-primes (`CXStmtPartThreeConcl a N`) for
  the positive-digit, trace-address, trace-rank, eventually periodic Ostrowski and complete
  quadratic-unit representations; `N = N_β` of the base, `N = 1` for the unit bases of the
  Ostrowski and quadratic systems ("When `β` is a unit, `M_R` is constant").
* `MasterCPartThree`: the conjunction.
* `CXStmtMorThree` (not part of `MasterCPartThree`, whose main-text list does not contain morphic
  words): c:pisot-morphic for primitive substitutions, the progression means exist and the prime
  limits hold.

## Decisions

* Case 3 of c:finite-state-orbit (trace addresses) is listed as a component of both parts: the
  main text proves the finite-state assertion "in Theorem c:finite-state-orbit and its
  extensions", and c:finite-state-primes is stated for "any sequence in Theorem
  c:finite-state-orbit".
* Morphic words: one nonintegral Pisot number, exact traces on the reachable letters
  (`CXStmtSystems.lean`); the two-sided clause is included ("the same conclusions").
* Factors: qualitative for general continuous factors, the power clause for subshift factors
  (`CXStmtTwoSided.lean`).

Dirichlet GRH, Barge's weak finiteness and (for the preperiod readings) the Subspace input are
hypotheses of the proofs, not part of these propositions. All components are proved from
these inputs: part (ii) as `masterC_partTwo_of_preperiod` with the preperiod component
`cxfas_preTwo_of` (`CXFasMain.lean`), part (iii) as `masterC_partThree_holds`
(`MasterCPartsTwoThree.lean`), `CXStmtMorThree` as `masterC_morphicPrimes_holds`; the whole
theorem is `masterC_holds` (`MasterC.lean`). This file contains only definitions.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

/-! ### Part (ii) -/

/-- Paper: master:C (ii) and c:finite-state-orbit, case 1: positive genuine Pisot digits. -/
def CXStmtDigitsTwo : Prop := ∀ a N, CXStmtIsDigits a N → CXStmtPartTwoConcl a

/-- Paper: c:finite-state-orbit, case 3: regular trace-address systems. -/
def CXStmtAddrTwo : Prop := ∀ a N, CXStmtIsAddr a N → CXStmtPartTwoConcl a

/-- Paper: master:C (ii) and c:finite-state-orbit, case 2: trace-rank systems
(eq:main-trace-ranks). -/
def CXStmtRankTwo : Prop := ∀ a N, CXStmtIsRank a N → CXStmtPartTwoConcl a

/-- Paper: master:C (ii) and c:ostrowski-automata: eventually periodic Ostrowski systems. -/
def CXStmtOstTwo : Prop := ∀ a, CXStmtIsOst a → CXStmtPartTwoConcl a

/-- Paper: master:C (ii) and c:full-automata ("Quadratic units"): complete finite
quadratic-unit expansions. -/
def CXStmtQuadTwo : Prop := ∀ a, CXStmtIsQuad a → CXStmtPartTwoConcl a

/-- Paper: master:C (ii) and c:full-automata: finite-preperiod readings with the entry state
as a terminal symbol; the continuous conclusion for Möbius and Liouville only. -/
def CXStmtPreTwo : Prop :=
  ∀ a, CXStmtIsPre a → CXStmtOrbPower a ∧ CXStmtOrbQualW cxstmtMLWeight a

/-- Paper: master:C (ii), last sentence, and c:pisot-morphic: morphic words with exact
eventual traces on the reachable letters in one nonintegral Pisot number. -/
def CXStmtMorTwo : Prop := ∀ a N, CXStmtIsMorphic a N → CXStmtPartTwoConcl a

/-- The sequences of part (ii) with the general weights. -/
def CXStmtSysTwo (a : ℕ → ℂ) : Prop :=
  (∃ N, CXStmtIsDigits a N) ∨ (∃ N, CXStmtIsAddr a N) ∨ (∃ N, CXStmtIsRank a N) ∨
    CXStmtIsOst a ∨ CXStmtIsQuad a ∨ (∃ N, CXStmtIsMorphic a N)

/-- Paper: master:C (ii), "These assertions include the two-sided language systems and their
continuous factors", for the systems with the general weights. -/
def CXStmtTwoSidedTwo : Prop := ∀ a, CXStmtSysTwo a → CXStmtTwoSidedConcl a

/-- Paper: master:C (ii), two-sided language systems and continuous factors of the
full-preperiod readings (continuous conclusion for Möbius and Liouville). -/
def CXStmtTwoSidedPre : Prop :=
  ∀ a, CXStmtIsPre a → CXStmtTwoSidedConclW cxstmtMLWeight a

/-- Paper: Main Theorem master:C, part (ii). -/
def MasterCPartTwo : Prop :=
  CXStmtDigitsTwo ∧ CXStmtAddrTwo ∧ CXStmtRankTwo ∧ CXStmtOstTwo ∧ CXStmtQuadTwo ∧
    CXStmtPreTwo ∧ CXStmtMorTwo ∧ CXStmtTwoSidedTwo ∧ CXStmtTwoSidedPre

/-! ### Part (iii) -/

/-- Paper: master:C (iii) and c:finite-state-primes for positive genuine Pisot digits. -/
def CXStmtDigitsThree : Prop := ∀ a N, CXStmtIsDigits a N → CXStmtPartThreeConcl a N

/-- Paper: c:finite-state-primes for regular trace-address systems (case 3 of
c:finite-state-orbit). -/
def CXStmtAddrThree : Prop := ∀ a N, CXStmtIsAddr a N → CXStmtPartThreeConcl a N

/-- Paper: master:C (iii) and c:finite-state-primes for trace-rank systems. -/
def CXStmtRankThree : Prop := ∀ a N, CXStmtIsRank a N → CXStmtPartThreeConcl a N

/-- Paper: master:C (iii) and c:ostrowski-automata ("Prime limits hold when progression means
exist") for eventually periodic Ostrowski systems; the base is a quadratic unit, `N = 1`. -/
def CXStmtOstThree : Prop := ∀ a, CXStmtIsOst a → CXStmtPartThreeConcl a 1

/-- Paper: master:C (iii) for complete finite quadratic-unit expansions (unit base,
`N = 1`). -/
def CXStmtQuadThree : Prop := ∀ a, CXStmtIsQuad a → CXStmtPartThreeConcl a 1

/-- Paper: Main Theorem master:C, part (iii). -/
def MasterCPartThree : Prop :=
  CXStmtDigitsThree ∧ CXStmtAddrThree ∧ CXStmtRankThree ∧ CXStmtOstThree ∧ CXStmtQuadThree

/-- Paper: c:pisot-morphic ("If `τ` is primitive, including for the possibly erasing word
morphism `π` above, it also has the prime limits in Theorem c:finite-state-primes"): the
progression means of every cylinder exist (c:primitive-means), and the prime limits hold. Not
part of `MasterCPartThree`, whose main-text list does not contain morphic words. -/
def CXStmtMorThree : Prop :=
  ∀ a N, CXStmtIsMorphicPrim a N →
    (∀ (h : ℕ) (Φ : (Fin h → ℂ) → ℂ) (M : ℕ), 1 ≤ M → ∀ r : ZMod M,
      Automata.HasProgressionMean (cfprmCyl a Φ) M r) ∧ CXStmtPartThreeConcl a N

end GelfondSarnak.PisotNumeration
