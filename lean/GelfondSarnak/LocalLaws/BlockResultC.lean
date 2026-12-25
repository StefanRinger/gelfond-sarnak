import GelfondSarnak.LocalLaws.BlockResultB
import GelfondSarnak.LocalLaws.BlockBoxOf

/-!
# Theorem `cllt:blockresult` from the two remaining transfer inputs

Paper, Appendix `pisot-laws.tex`, Section `cllt:block-transfer`: the transfer of the block
score through the local theorem with a retained first-window function
(`COstRetLocalStatement`) and the sampling of the block score
(`BlockSamplingStatement`); Lemma `cllt:blockcube` enters through `blockCube_holds`.

* **`blockResult_of_local_sampling : COstRetLocalStatement → BlockSamplingStatement →
  BlockResultStatement`**.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

/-- Paper: Theorem `cllt:blockresult`, from the local theorem with a retained first-window
function and the sampling of the block score (`blockBox_of`, `blockTransfer_of_box`,
`blockResult_of_transfer`). -/
theorem blockResult_of_local_sampling (hloc : COstRetLocalStatement)
    (hsamp : BlockSamplingStatement) : BlockResultStatement :=
  blockResult_of_transfer (blockTransfer_of_box (blockBox_of hloc hsamp))

end GelfondSarnak.LocalLaws
