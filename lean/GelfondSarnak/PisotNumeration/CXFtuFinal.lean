import GelfondSarnak.PisotNumeration.CXFtuMain
import GelfondSarnak.PisotNumeration.CXFtrCentral
import GelfondSarnak.PisotNumeration.CXFtrDeep
import GelfondSarnak.PisotNumeration.CXFtcMain

/-!
# `CXFtbOrbitSum`

Paper, Appendix `pisot.tex`, proof of Theorem `c:full-automata`, case (B), paragraph
"Quantitative evaluation of the tables": the dyadic estimate `CXFtbOrbitSum` for the projected
output of the complete preperiod, from `cxftbOrbitSum_of_resets` and the three
counts: the central and deep negative resets (`cxftr_central_holds`, `cxftr_deep_holds`) and
the bad negative grid cells (`cxftc_badCells_holds`). The hypotheses contained in
`CXFtbOrbitSum` are `WeakFiniteness`, `GRHDirichlet` and `CNegativeFrequency`.
-/

set_option autoImplicit false

namespace GelfondSarnak.PisotNumeration

/-- Paper: c:full-automata, case (B), "Quantitative evaluation of the tables". -/
theorem cxftbOrbitSum_holds : CXFtbOrbitSum :=
  cxftbOrbitSum_of_resets cxftr_central_holds cxftr_deep_holds cxftc_badCells_holds

end GelfondSarnak.PisotNumeration
