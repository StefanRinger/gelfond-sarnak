import GelfondSarnak.PisotNumeration.CXFnbFinal
import GelfondSarnak.PisotNumeration.CXFncBoxII

/-!
# The centred comparison of the complete preperiod

Paper, Theorem `c:full-automata`, (c:full-centred): `CXFcmStatement` from Barge's weak
finiteness and c:small-coefficients. The parts of the proof: decomposition and weights
(`CXFcm*`), sampling (`CXFsm*`), path expansions and box assembly (`CXFbx*`), box tests and
sampling for the negative target with the arithmetic `υ ≤ υ₀(β)` of c:negative-window
(`CXFnb*`), and the Type II boxes with the negative target (`CXFncBoxII`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

/-- Paper: Theorem `c:full-automata`, (c:full-centred). -/
theorem cxfcm_comparison_holds (hW : WeakFiniteness) (hS : CSmallCoefficientsStatement) :
    CXFcmStatement :=
  cxfnb_comparison hW hS (cxfnc_boxII_holds hS)

end GelfondSarnak.PisotNumeration
