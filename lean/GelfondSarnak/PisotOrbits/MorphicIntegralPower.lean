import GelfondSarnak.PisotOrbits.MorphicIntegralFull
import GelfondSarnak.AutomaticOrbits.OrbitPowerFinal

/-!
# Integral case of Theorem C (ii): power part inserted

The integral case of `master:C` (ii) (morphic words in an integer base `k ≥ 2`, via automatic
sequences) needs the power form `CXStmtOrbPower` and the qualitative form `CXStmtOrbQual`.
The power form is `AutomaticOrbits.automaticOrbitPower_holds`; the qualitative form is the first
part of Theorem `b:aperiodic-orbit`. The statement without hypotheses is
`masterCMorphicIntegral_holds` in `AutomaticOrbits/AperiodicHolds.lean`.
-/

set_option autoImplicit false

namespace GelfondSarnak.PisotOrbits

/-- Paper: `master:C` (ii), integral case, from Theorem `b:aperiodic-orbit` alone. -/
theorem masterCMorphicIntegral_of_aperiodic (hA : AutomaticOrbits.AperiodicOrbitStatement) :
    MasterCMorphicIntegralStatement :=
  masterCMorphicIntegral_of AutomaticOrbits.automaticOrbitPower_holds hA

end GelfondSarnak.PisotOrbits
