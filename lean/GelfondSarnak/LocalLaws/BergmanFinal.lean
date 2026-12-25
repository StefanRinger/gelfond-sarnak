import GelfondSarnak.LocalLaws.BergmanFinalLocal
import GelfondSarnak.LocalLaws.BergmanCmp
import GelfondSarnak.LocalLaws.BergmanTwoTrackSeq
import GelfondSarnak.LocalLaws.BergmanStatements

/-!
# Theorem `cllt:bg`, unconditional

Paper, Theorem `cllt:bg` (the complete Bergman digit sum `S_φ`). Lemma `cllt:bgcompare` is
`bergmanCompare_holds` (`BergmanCmp.lean`); with the completion of the theorem
(`bergmanTheorem_of_compare`, `BergmanFinalLocal.lean`) the whole theorem holds without
hypotheses (`bergmanTheorem_holds`). The parts (i) second display, (iii), (iv) are
`bergmanSmallFreqSharp_holds`, `bergmanSmallFreq_holds`, `bergmanLocalLaw_holds`,
`bergmanPrimeValues_holds`; together with readings A and B of the last paragraph
(`bergmanOrbitB_holds`) this is `bergmanDigits_holds`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

/-- Paper: `cllt:bg` (i), second display, with `E₁ = 0`. -/
theorem bergmanSmallFreqSharp_holds : BergmanSmallFreqSharpStatement :=
  bergmanSmallFreqSharp_of_compare bergmanCompare_holds

/-- Paper: `cllt:bg` (i), second display. -/
theorem bergmanSmallFreq_holds : BergmanSmallFreqStatement :=
  bergmanSmallFreq_of_sharp bergmanSmallFreqSharp_holds

/-- Paper: `cllt:bg` (iii). -/
theorem bergmanLocalLaw_holds : BergmanLocalLawStatement :=
  bergmanLocalLaw_of_compare bergmanCompare_holds

/-- Paper: `cllt:bg` (iv). -/
theorem bergmanPrimeValues_holds : BergmanPrimeValuesStatement :=
  bergmanPrimeValues_of_localLaw bergmanLocalLaw_holds

/-- Paper: Theorem `cllt:bg`. -/
theorem bergmanTheorem_holds : BergmanTheoremStatement :=
  bergmanTheorem_of_compare bergmanCompare_holds

/-- Paper: Theorem `cllt:bg`, with readings A and B of the last paragraph and the sequential
readings `w₊ · d₀ · reverse(w₋)`. -/
theorem bergmanDigits_holds : BergmanTheoremStatement ∧ BergmanOrbitBStatement :=
  ⟨bergmanTheorem_holds, bergmanOrbitB_holds⟩

end GelfondSarnak.LocalLaws
