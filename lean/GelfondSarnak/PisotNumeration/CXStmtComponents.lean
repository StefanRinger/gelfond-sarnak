import GelfondSarnak.PisotNumeration.CXStmtMaster
import GelfondSarnak.PisotNumeration.CXAdrMain

/-!
# The components proved from case 1

Paper, Main Theorem `master:C` (ii)/(iii), Theorem `c:finite-state-orbit` (cases 1 and 3) and
Theorem `c:finite-state-primes`. The components of `MasterCPartTwo` and `MasterCPartThree` for
positive genuine digits (case 1) and for regular trace-address systems (case 3) follow from the
case-1 statements `FiniteStateOrbitCase1`, `FiniteStateOrbitQualCase1` and
`FiniteStatePrimesCase1`, which are hypotheses here (proved in `PisotNumeration/MasterCCaseOne.lean` and
`PisotNumeration/CFPrUFinal.lean`). Case 3 uses Theorem `c:trace-address`
(`Pisot.traceAddressTheorem_holds`) through `PisotNumeration/CXAdrMain.lean`.

* `cxstmt_digitsTwo_of`, `cxstmt_digitsThree_of`: case 1 (an unfolding of the case-1
  statements).
* `cxstmt_addrTwo_of`, `cxstmt_addrThree_of`: case 3 (`cxadr_of_hyp`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

/-- Paper: master:C (ii) for positive genuine Pisot digits, from case 1 of
c:finite-state-orbit. -/
theorem cxstmt_digitsTwo_of (h1 : FiniteStateOrbitCase1) (h1q : FiniteStateOrbitQualCase1) :
    CXStmtDigitsTwo := by
  rintro a N ⟨β, hβ, hnint, -, c, hc, S, _, _, A, o, dir, z, rfl⟩
  exact cxstmt_partTwo_creadSeq h1 h1q hβ hnint c hc A o dir z

/-- Paper: master:C (iii) for positive genuine Pisot digits, from case 1 of
c:finite-state-primes. -/
theorem cxstmt_digitsThree_of (h3 : FiniteStatePrimesCase1) : CXStmtDigitsThree := by
  rintro a N ⟨β, hβ, hnint, rfl, c, hc, S, _, _, A, o, dir, z, rfl⟩
  exact cxstmt_partThree_creadSeq h3 hβ hnint c hc A o dir z

/-- Paper: c:finite-state-orbit, case 3 (regular trace-address systems), reduced by
c:trace-address to case 1 with `c = 1/m`. -/
theorem cxstmt_addrTwo_of (h1 : FiniteStateOrbitCase1) (h1q : FiniteStateOrbitQualCase1) :
    CXStmtAddrTwo := by
  rintro a N ⟨β, hβ, hnint, -, L, A, S, _, _, s₀, δ, dir, out, a', z, hyp, rfl⟩
  exact cxadr_of_hyp hβ hnint (cxred_allCase1_partTwo hβ hnint h1 h1q) hyp z

/-- Paper: c:finite-state-primes for case 3 of c:finite-state-orbit, reduced by
c:trace-address to case 1 with `c = 1/m`. -/
theorem cxstmt_addrThree_of (h3 : FiniteStatePrimesCase1) : CXStmtAddrThree := by
  rintro a N ⟨β, hβ, hnint, rfl, L, A, S, _, _, s₀, δ, dir, out, a', z, hyp, rfl⟩
  exact cxadr_of_hyp hβ hnint (cxred_allCase1_partThree hβ hnint h3) hyp z

end GelfondSarnak.PisotNumeration
