import GelfondSarnak.PisotNumeration.CXTwoApprox
import GelfondSarnak.PisotNumeration.CXTwoRange
import GelfondSarnak.PisotNumeration.CXStmtComponents
import GelfondSarnak.PisotNumeration.CXMorPrune
import GelfondSarnak.PisotNumeration.CXRnkMain
import GelfondSarnak.PisotNumeration.CXQudBridge
import GelfondSarnak.PisotNumeration.CXOstMain

/-!
# Two-sided language systems and continuous factors

Paper, Main Theorem `master:C` (ii) (`sections/pisot.tex`): "These assertions include the
two-sided language systems and their continuous factors." The proof is the occurrence argument
of the appendix `pisot-laws.tex` (two-sided paragraph after the Bergman machine), applied to
every system of part (ii):

* the one-sided conclusions (`CXStmtPartTwoConcl a`, resp. the power clause and the Möbius and
  Liouville clause for the full-preperiod readings) hold for every sequence of the system
  (components `cxstmt_digitsTwo_of`, `cxstmt_addrTwo_of`, `cxstmt_rankTwo_of`,
  `cxost_ostTwo_of`, `cxqud_quadTwo_of_case1`, `cxstmt_morTwo_of` from case 1; `CXStmtPreTwo`
  for the full-preperiod readings);
* every such sequence has finitely many values (`cxtwo_range_sysTwo`, `cxtwo_range_pre`);
* the general transfer `cxtwo_concl_of` / `cxtwo_conclML_of` (`CXTwoBasic.lean`,
  `CXTwoApprox.lean`) gives the two-sided and factor clauses.

Main results:

* `cxtwo_partTwo_of_sys`: `CXStmtPartTwoConcl a` for every sequence of `CXStmtSysTwo`, from the
  case-1 statements.
* `cxtwo_twoSidedTwo_of : FiniteStateOrbitCase1 → FiniteStateOrbitQualCase1 →
  CXStmtTwoSidedTwo`.
* `cxtwo_twoSidedPre_of : CXStmtPreTwo → CXStmtTwoSidedPre` (the full-preperiod component
  `CXStmtPreTwo` is `cxfas_preTwo_of` in `PisotNumeration/CXFasMain.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

/-- Paper: master:C (ii): the one-sided conclusion for every sequence of the systems with the
general weights (positive genuine digits, trace addresses, trace ranks, eventually periodic
Ostrowski systems, complete finite quadratic-unit expansions, morphic words), from case 1 of
c:finite-state-orbit. -/
theorem cxtwo_partTwo_of_sys (h1 : FiniteStateOrbitCase1) (h1q : FiniteStateOrbitQualCase1)
    {a : ℕ → ℂ} (h : CXStmtSysTwo a) : CXStmtPartTwoConcl a := by
  rcases h with ⟨N, h⟩ | ⟨N, h⟩ | ⟨N, h⟩ | h | h | ⟨N, h⟩
  · exact cxstmt_digitsTwo_of h1 h1q a N h
  · exact cxstmt_addrTwo_of h1 h1q a N h
  · exact cxstmt_rankTwo_of h1 h1q a N h
  · exact cxost_ostTwo_of h1 h1q a h
  · exact cxqud_quadTwo_of_case1 h1 h1q a h
  · exact cxstmt_morTwo_of h1 h1q a N h

/-- Paper: master:C (ii), "These assertions include the two-sided language systems and their
continuous factors", for the positive-digit, trace-address, trace-rank, eventually periodic
Ostrowski, complete quadratic-unit and morphic systems: the power estimate eq:main-pisot-orbit
and the qualitative clause on `X_a^±`, the qualitative clause on every continuous factor and the
power estimate on every subshift factor. From case 1 of c:finite-state-orbit. -/
theorem cxtwo_twoSidedTwo_of (h1 : FiniteStateOrbitCase1) (h1q : FiniteStateOrbitQualCase1) :
    CXStmtTwoSidedTwo := fun _ h =>
  cxtwo_concl_of (cxtwo_range_sysTwo h) (cxtwo_partTwo_of_sys h1 h1q h)

/-- Paper: master:C (ii), two-sided language systems and continuous factors of the
finite-preperiod readings (c:full-automata), with the continuous conclusion for Möbius and
Liouville, from the one-sided statement `CXStmtPreTwo`. -/
theorem cxtwo_twoSidedPre_of (hPre : CXStmtPreTwo) : CXStmtTwoSidedPre := fun a h =>
  cxtwo_conclML_of (cxtwo_range_pre h) (hPre a h)

end GelfondSarnak.PisotNumeration
