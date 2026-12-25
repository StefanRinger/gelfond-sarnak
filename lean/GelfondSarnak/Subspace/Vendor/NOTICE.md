# Origin of the files in `Subspace/Vendor/`

The files below `ArithmeticHeights/` and `DiophantineApproximation/` come from

* **Subspace-Theorems**, https://github.com/rwst/subspace-theorems,
* Copyright (c) 2026 Ralf Stephan, license Apache 2.0 (`LICENSE` in this directory),
* source state: commit `e345643c2531c6902c38d316c3490f5b55b182cc` (8 December 2026).

They are exactly the import closure of
`DiophantineApproximation/SubspaceGeneralPosition.lean`, the subspace theorem for linear
forms in general position (Bombieri and Gubler, *Heights in Diophantine Geometry*,
Theorem 7.2.9): 135 modules.

## Changes

* Module paths: `ArithmeticHeights.X` became
  `GelfondSarnak.Subspace.Vendor.ArithmeticHeights.X`, and `DiophantineApproximation.X`
  became `GelfondSarnak.Subspace.Vendor.DiophantineApproximation.X`, in the `import` lines
  only.
* Four adaptations from Lean `v4.35.0-rc3` and Mathlib `5e0c4e5` to Lean `v4.34.1` and
  Mathlib `d13f23b`. No statement was changed.
  * `ArithmeticHeights/Extension.lean`, `card_filter_comp_eq` (private):
    `AlgHom.toRingHom_injective` is called `AlgHom.coe_ringHom_injective` in this Mathlib.
  * `DiophantineApproximation/FinitePlaceValues.lean`,
    `NumberField.FinitePlace.exists_apply_eq_one_forall_apply_lt_one`:
    `IsConcreteLE.not_le_iff_exists` is called `SetLike.not_le_iff_exists` in this Mathlib.
  * `DiophantineApproximation/FinitePlaceValues.lean`,
    `NumberField.FinitePlace.zpow_mem_range`: the proof also rewrites with
    `WithZero.toAdd_unzero_eq_log`, because this Mathlib states
    `WithZeroMulInt.toNNReal_neg_apply` with `(WithZero.unzero hx).toAdd`.
  * `DiophantineApproximation/MvHasseDerivTaylor.lean`: `MvPolynomial.coeff_add_apply` is
    renamed to `MvPolynomial.coeff_add_apply'` (four places in this file), because
    `Vendor/OAI` contains a theorem with the same name.
