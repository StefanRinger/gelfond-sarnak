import GelfondSarnak.Local.LowerCellData
import GelfondSarnak.Local.LowerPadding

/-! # The single neutral lower direction for cell tables

This uses the padded datum and its validity. It does not introduce or fill a digit position: only
the neutral lower elimination direction is represented by the constant-one table.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local

/-- Paper: lower elimination in b:local-window, b:thm-window-transfer.
The same single neutral direction as in the local theorem leaves the actual cell-table
interval mean unchanged, including an empty discarded population. -/
theorem lowerCellAffineQuantity_pad {a r : ℕ} (Q L : ℕ)
    (table : Fin r → ℕ → ℂ) (grid : Fin a → ℕ)
    (discarded : Fin a → ℕ → ℂ) (data : LowerAffineDatum a r) :
    lowerCellAffineQuantity Q L table (Fin.cons Q grid)
      (Fin.cons (fun _ => 1) discarded) data.pad =
        lowerCellAffineQuantity Q L table grid discarded data := by
  unfold lowerCellAffineQuantity
  congr 2
  funext t
  simp only [LowerAffineDatum.pad, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    one_mul]

end GelfondSarnak.Local
