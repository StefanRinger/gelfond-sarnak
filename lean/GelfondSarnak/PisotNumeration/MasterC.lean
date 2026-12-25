import GelfondSarnak.PisotNumeration.MasterCPartOne
import GelfondSarnak.PisotNumeration.MasterCPartsTwoThree
import GelfondSarnak.PisotNumeration.CFPrVFinal
import GelfondSarnak.PisotNumeration.CXFasMain
import GelfondSarnak.PisotNumeration.CXFcmHolds
import GelfondSarnak.PisotNumeration.CXFtuFinal

/-!
# Main Theorem C (Paper, `master:C`)

The three parts of Main Theorem C:
* (i) the rows of `tab:numeration-scores` (`MasterCPartOne`), from Barge's weak finiteness and
  `c:small-coefficients` (the latter only for the full-preperiod row); no GRH;
* (ii) the finite-state orbit statements for all listed systems (`MasterCPartTwo`), from weak
  finiteness and Dirichlet GRH (GRH only in the power rate), and, for the finite-preperiod
  readings of `c:full-automata`, `c:small-coefficients`;
* (iii) the prime statements for all listed systems (`MasterCPartThree`, and the stronger
  `MasterCPartThreeUnif` with `M₀` independent of `P`), from weak finiteness and Dirichlet GRH.

The finite-preperiod component of (ii) is assembled in `cxfas_preTwo_of` from the centred
comparison `CXFcmStatement` and the quantitative table law `CXFtbOrbitSum`; both are proved
(`cxfcm_comparison_holds`, `cxftbOrbitSum_holds`) and supplied in `masterC_holds`.

The three hypotheses of `masterC_holds` are proved as well: `Barge.weakFiniteness_holds`,
`Unconditional.grhDirichlet` (Dirichlet GRH from `openai/math`, vendored under `Vendor/OAI/`) and
`MainTheorems.cSmallCoefficientsStatement_holds` (from the Subspace Theorem). The
statement without hypotheses is `GelfondSarnak.MainTheorems.masterC` (`MainTheorems/Main.lean`).
-/

set_option autoImplicit false

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

/-- Paper: Main Theorem master:C, all three parts. -/
def MasterC : Prop := MasterCPartOne ∧ MasterCPartTwo ∧ MasterCPartThree ∧ MasterCPartThreeUnif

/-- Paper: Main Theorem master:C from Barge's weak finiteness, Dirichlet GRH, the
small-coefficients input, and the two full-preperiod statements `CXFcmStatement`
(centred comparison) and `CXFtbOrbitSum` (table law). -/
theorem masterC_of (hW : WeakFiniteness)
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet)
    (hS : CSmallCoefficientsStatement) (hCmp : CXFcmStatement) (hTab : CXFtbOrbitSum) :
    MasterC :=
  ⟨masterC_partOne hW hS,
    masterC_partTwo_of_preperiod hW hGRH (cxfas_preTwo_of hW hGRH hS hCmp hTab),
    masterC_partThree_holds hW hGRH, masterC_partThreeUnif_holds hW hGRH⟩

/-- Paper: Main Theorem master:C, with the centred comparison of the complete preperiod
reduced to the Type II box tests of c:negative-window for the bases
of case (B), for the arithmetic parameters `υ ≤ υ₀(β)` (`CXFnbBoxIIStatement`). -/
theorem masterC_of_boxII (hW : WeakFiniteness)
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet)
    (hS : CSmallCoefficientsStatement)
    (hII : ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
      (3 ≤ dimP β ∨ 1 < calgNβ β) → CXFnbBoxIIStatement β) (hTab : CXFtbOrbitSum) :
    MasterC :=
  masterC_of hW hGRH hS (cxfnb_comparison hW hS hII) hTab

/-- Paper: Main Theorem master:C from Barge's weak finiteness, GRH, c:small-coefficients and
the table law of the negative window of the complete preperiod (`CXFtbOrbitSum`); the centred
comparison (c:full-centred) is `cxfcm_comparison_holds`. -/
theorem masterC_of_table (hW : WeakFiniteness)
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet)
    (hS : CSmallCoefficientsStatement) (hTab : CXFtbOrbitSum) : MasterC :=
  masterC_of hW hGRH hS (cxfcm_comparison_holds hW hS) hTab

/-- Paper: Main Theorem master:C (`sections/pisot.tex`), parts (i), (ii) and (iii), with the
uniform prime cylinder means of c:finite-state-primes. The inputs are Barge's weak finiteness
(`WeakFiniteness`), Dirichlet GRH (for the power rates and the prime means) and
c:small-coefficients (`CSmallCoefficientsStatement`, the fixed-linear-form Subspace input of
case (B)). The centred comparison of the complete preperiod is `cxfcm_comparison_holds`, its
table law `cxftbOrbitSum_holds`. -/
theorem masterC_holds (hW : WeakFiniteness)
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet)
    (hS : CSmallCoefficientsStatement) : MasterC :=
  masterC_of_table hW hGRH hS cxftbOrbitSum_holds

end GelfondSarnak.PisotNumeration
