import GelfondSarnak.LocalLaws.OstLocalLaw
import GelfondSarnak.LocalLaws.OstCoprime

/-!
# Theorem `cllt:o-llt`

Paper, Theorem `cllt:o-llt` ("Ostrowski local laws"), all parts:
`M_L, V_L ≍ L` (`ostMeanVarOrder_holds`), (cllt:o-gauss) (`ostLocalLaw_holds`),
(cllt:o-phibound) (`ostPhiBound_holds`), (cllt:o-small) (`ostSmallArc_holds`),
`dρ_X(k) = 1` for `(s_*, d) = 1` (`ostCoprimeRho_holds`) and the prime attainment
(`ostPrimeAttainment_of` applied to (cllt:o-gauss)).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

/-- Paper: Theorem `cllt:o-llt`, all parts. -/
theorem ostLocalLimit_holds : OstLocalLimitStatement :=
  ⟨ostMeanVarOrder_holds, ostLocalLaw_holds, ostPhiBound_holds, ostSmallArc_holds,
    ostCoprimeRho_holds, ostPrimeAttainment_of ostLocalLaw_holds⟩

/-- Paper: Theorem `cllt:o-llt`, last sentence (prime attainment), unconditional. -/
theorem ostPrimeAttainment_holds : OstPrimeAttainmentStatement :=
  ostPrimeAttainment_of ostLocalLaw_holds

end GelfondSarnak.LocalLaws
