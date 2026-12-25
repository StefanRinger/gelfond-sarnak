import GelfondSarnak.PisotNumeration.CXTwoMain
import GelfondSarnak.PisotNumeration.CXQudBridge
import GelfondSarnak.PisotNumeration.CXOstMain
import GelfondSarnak.PisotNumeration.CXMorPrim
import GelfondSarnak.PisotNumeration.CXRnkMain
import GelfondSarnak.PisotNumeration.CXStmtComponents
import GelfondSarnak.PisotNumeration.MasterCCaseOne
import GelfondSarnak.PisotNumeration.CFPrUFinal

/-!
# Theorem C, parts (ii) and (iii): assembly from case 1

Paper, `master:C` (ii) and (iii). Every system listed in the statement is reduced to case 1
of Theorems `c:finite-state-orbit` and `c:finite-state-primes` (positive genuine Pisot digits):
trace addresses (`c:address-trace`), trace ranks, eventually periodic Ostrowski systems
(`c:ostrowski-automata`), complete quadratic-unit expansions (`c:full-automata`, via
`ccost:fold`), morphic words (`c:pisot-morphic`) and the two-sided language systems with their
factors. The only component of part (ii) not reduced here is the finite-preperiod reading
`CXStmtPreTwo` (`c:full-automata`), which enters as a hypothesis.

Part (ii) for case 1 is proved from Barge's weak finiteness and Dirichlet GRH
(`finiteStateOrbitCase1_holds`, `finiteStateOrbitQualCase1_holds`); the qualitative clause
uses weak finiteness only. Part (iii) is proved from weak finiteness and Dirichlet GRH
(`finiteStatePrimesCase1_holds`, `masterC_partThree_holds`).
-/

set_option autoImplicit false

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

/-- Paper: master:C (ii), all systems, from the case-1 statements and the finite-preperiod
component. -/
theorem masterC_partTwo_of (h1 : FiniteStateOrbitCase1) (h1q : FiniteStateOrbitQualCase1)
    (hPre : CXStmtPreTwo) : MasterCPartTwo :=
  ⟨cxstmt_digitsTwo_of h1 h1q, cxstmt_addrTwo_of h1 h1q, cxstmt_rankTwo_of h1 h1q,
    cxost_ostTwo_of h1 h1q, cxqud_quadTwo_of_case1 h1 h1q, hPre, cxstmt_morTwo_of h1 h1q,
    cxtwo_twoSidedTwo_of h1 h1q, cxtwo_twoSidedPre_of hPre⟩

/-- Paper: master:C (iii), all listed systems, from case 1 of c:finite-state-primes. -/
theorem masterC_partThree_of (h3 : FiniteStatePrimesCase1) : MasterCPartThree :=
  ⟨cxstmt_digitsThree_of h3, cxstmt_addrThree_of h3, cxstmt_rankThree_of h3,
    cxost_ostThree_of h3, cxqud_quadThree_of_case1 h3⟩

/-- Paper: master:C (ii) without the finite-preperiod readings, under Barge's weak finiteness
and Dirichlet GRH: every component of `MasterCPartTwo` except `CXStmtPreTwo` and
`CXStmtTwoSidedPre`. -/
theorem masterC_partTwo_withoutPreperiod (hW : WeakFiniteness)
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet) :
    CXStmtDigitsTwo ∧ CXStmtAddrTwo ∧ CXStmtRankTwo ∧ CXStmtOstTwo ∧ CXStmtQuadTwo ∧
      CXStmtMorTwo ∧ CXStmtTwoSidedTwo := by
  have h1 := finiteStateOrbitCase1_holds hW hGRH
  have h1q := finiteStateOrbitQualCase1_holds hW
  exact ⟨cxstmt_digitsTwo_of h1 h1q, cxstmt_addrTwo_of h1 h1q, cxstmt_rankTwo_of h1 h1q,
    cxost_ostTwo_of h1 h1q, cxqud_quadTwo_of_case1 h1 h1q, cxstmt_morTwo_of h1 h1q,
    cxtwo_twoSidedTwo_of h1 h1q⟩

/-- Paper: master:C (ii), all systems, under Barge's weak finiteness and Dirichlet GRH,
given the finite-preperiod component. -/
theorem masterC_partTwo_of_preperiod (hW : WeakFiniteness)
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet) (hPre : CXStmtPreTwo) :
    MasterCPartTwo :=
  masterC_partTwo_of (finiteStateOrbitCase1_holds hW hGRH) (finiteStateOrbitQualCase1_holds hW)
    hPre

/-- Paper: c:pisot-morphic, primitive case (progression means and prime limits), from case 1
of c:finite-state-primes. -/
theorem masterC_morphicPrimes_of (h3 : FiniteStatePrimesCase1) : CXStmtMorThree :=
  cxstmt_morThree_of h3

/-- Paper: Main Theorem master:C, part (iii), for every listed system, under Barge's weak
finiteness and Dirichlet GRH. GRH is used for the power rate and, as a documented deviation
(the paper needs no GRH there), also for the qualitative prime means. -/
theorem masterC_partThree_holds (hW : WeakFiniteness)
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet) : MasterCPartThree :=
  masterC_partThree_of (finiteStatePrimesCase1_holds hW hGRH)

/-- Paper: c:pisot-morphic, primitive case, under Barge's weak finiteness and Dirichlet GRH. -/
theorem masterC_morphicPrimes_holds (hW : WeakFiniteness)
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet) : CXStmtMorThree :=
  cxstmt_morThree_of (finiteStatePrimesCase1_holds hW hGRH)

end GelfondSarnak.PisotNumeration
