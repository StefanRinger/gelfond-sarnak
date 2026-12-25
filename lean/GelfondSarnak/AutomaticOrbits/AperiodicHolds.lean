import GelfondSarnak.AutomaticOrbits.DilationHolds
import GelfondSarnak.AutomaticOrbits.MainUnconditional
import GelfondSarnak.PisotOrbits.MorphicIntegralPower

/-!
# Theorem `b:aperiodic-orbit` and the integral case of master:C (ii)

Paper, Theorem `b:aperiodic-orbit`: inserted are `b:fixed-dilation-correlation`
(`fixedDilationCorrelation_holds`) and the two-ends shift (`twoEndsShift_holds`, via
`aperiodicOrbit_of_fixedDilation`).

Paper, master:C (ii), case of one integral Pisot number: `masterCMorphicIntegral_of_aperiodic`
with `b:aperiodic-orbit` inserted.
-/

set_option autoImplicit false

namespace GelfondSarnak.AutomaticOrbits

/-- Paper: Theorem `b:aperiodic-orbit`, without hypotheses. -/
theorem aperiodicOrbit_holds : AperiodicOrbitStatement :=
  aperiodicOrbit_of_fixedDilation fixedDilationCorrelation_holds

end GelfondSarnak.AutomaticOrbits

namespace GelfondSarnak.PisotOrbits

/-- Paper: master:C (ii), integral Pisot case for morphic words, without hypotheses. -/
theorem masterCMorphicIntegral_holds : MasterCMorphicIntegralStatement :=
  masterCMorphicIntegral_of_aperiodic AutomaticOrbits.aperiodicOrbit_holds

end GelfondSarnak.PisotOrbits
