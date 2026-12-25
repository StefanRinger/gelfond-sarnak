import GelfondSarnak.Morphic.ProofInputs
import LambertDigits.Distribution.FullyActive
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.PrimeReciprocalTheorem
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.QualitativeRoughFourier
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.ResidueExpansion

/-!
# The four `LambertDigits` theorems used by Theorem D

`LambertDigits` (public repository `StefanRinger/erdos-borwein-lambert-digits`, commit
`c71cbfc0124c4b0a50bb669d94f092af56ac11f6`, folder `lean/`; Lean 4.34.1 and the Mathlib commit
`d13f23b723b8a846827a245b89c10fc7d3f11612` of this repository) is a Lake dependency of this
package. The four theorems below are:

* `fullyActiveCorrelationBound_holds`: `LambertDigits.Distribution.theoremAS_fullyActive`
  (companion paper, Theorem E.1 `thm:AS`, fully active case; for `d:mobius`);
* `primeReciprocalInput_holds`:
  `LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations.primeReciprocalInput`
  (Mertens' second theorem in bounded-error form);
* `qualitativeRoughFourier_holds`: `PrimeReciprocalInput.qualitative_rough_fourier`
  in the namespace `LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations` (OAI Lemma
  12.3 with (12.10));
* `residueIndicatorComponents_holds`:
  `LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations.residue_indicator_eq_components`
  (OAI Lemmas 18.2–18.3 with (18.3)–(18.5)).
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

/-- Companion paper, Theorem E.1 (`thm:AS`), fully active case: the fully active two-point
correlation bound, `LambertDigits.Distribution.theoremAS_fullyActive`. Input of `d:mobius`.
-/
theorem fullyActiveCorrelationBound_holds :
    LambertDigits.Correlation.Interface.FullyActiveCorrelationBound :=
  LambertDigits.Distribution.theoremAS_fullyActive

/-- `LambertDigits`: Mertens' second theorem in bounded-error form,
`LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations.primeReciprocalInput` (input of OAI
Lemma 12.3). -/
theorem primeReciprocalInput_holds :
    LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations.PrimeReciprocalInput :=
  LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations.primeReciprocalInput

/-- `LambertDigits`: OAI Lemma 12.3 with (12.10), the qualitative rough multiplier estimate,
`PrimeReciprocalInput.qualitative_rough_fourier`. -/
theorem qualitativeRoughFourier_holds : QualitativeRoughFourierStatement :=
  fun hM => hM.qualitative_rough_fourier

/-- `LambertDigits`: OAI Lemmas 18.2–18.3 with (18.3)–(18.5), the expansion of a residue
indicator into characters and dilation components,
`LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations.residue_indicator_eq_components`. -/
theorem residueIndicatorComponents_holds : ResidueIndicatorComponentsStatement :=
  fun l b n hl hn =>
    LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations.residue_indicator_eq_components
      l b n hl hn

end GelfondSarnak.Morphic
