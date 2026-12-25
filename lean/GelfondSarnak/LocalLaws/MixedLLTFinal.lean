import GelfondSarnak.LocalLaws.MixedMoments
import GelfondSarnak.LocalLaws.MixedSparseA3
import GelfondSarnak.LocalLaws.MixedSparseB
import GelfondSarnak.LocalLaws.MixedAssembly

/-!
# Mixed laws: sparse sums, moments and the local limit theorem

* Lemma `cllt:sparse`: `mixedSparse_holds`, from eqs. `cllt:jointheight`, `cllt:jointbaker`
  (`mixedSparseBaker_holds`, Baker's theorem inserted) and the counting argument
  (`mixedSparse_of_baker`);
* Lemma `cllt:jointmom`: `mixedMoments_holds`;
* eq. `cllt:jointgauss`: `mixedCentralGauss_holds`;
* Theorem `cllt:jointLLT`: `mixedJointLLT_of_single`, with the last sentence of Theorem
  `cllt:jointlarge` (`MixedJointLargeSingleStatement`) as the only hypothesis. The theorem without
  hypotheses is in `MixedLawsFinal.lean`.
-/

set_option autoImplicit false

namespace GelfondSarnak.LocalLaws

/-- Paper: Lemma `cllt:sparse` (Near cancellation). -/
theorem mixedSparse_holds : MixedSparseStatement :=
  mixedSparse_of_baker mixedSparseBaker_holds

/-- Paper: Lemma `cllt:jointmom` (Growing mixed moments). -/
theorem mixedMoments_holds : MixedMomentsStatement :=
  mixedMoments_of_sparse mixedSparse_holds

/-- Paper: eq. `cllt:jointgauss` (strengthened form). -/
theorem mixedCentralGauss_holds : MixedCentralGaussStatement :=
  mixedCentralGauss_of_moments mixedMoments_holds

/-- Paper: Theorem `cllt:jointLLT` (Joint local limit), from the last sentence of Theorem
`cllt:jointlarge`. -/
theorem mixedJointLLT_of_single (hS : MixedJointLargeSingleStatement) : MixedJointLLTStatement :=
  mixedJointLLT_of_moments mixedMoments_holds hS

end GelfondSarnak.LocalLaws
