module

public import GelfondSarnak.Local.UpperCopies

@[expose] public section

/-! # Exact finite reindexing of an original cube population -/

set_option autoImplicit false
noncomputable section
open Classical

namespace GelfondSarnak.Local

/-- Paper: b:sp-iteration. Identifying equal direction counts changes neither a single original cube
copy nor its full product. -/
theorem expandedUpperCopies_reindex {ι : Type*} [Fintype ι] {a b : ℕ} (h : a = b)
    (copies : ι → UpperCopy) (D : ℤ) (v : Fin a → ℤ) (V : ℤ → ℂ) (X : ℤ) :
    upperCopyProduct (expandedUpperCopies copies D v) V X =
      upperCopyProduct (expandedUpperCopies copies D (fun j => v (Fin.cast h.symm j))) V X := by
  subst b
  rfl

end GelfondSarnak.Local
