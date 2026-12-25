module

public import GelfondSarnak.Local.CubeCancellation

@[expose] public section

/-! # Exact signed copies created by successive upper cubes -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.Local

/-- A copy retains its literal integer displacement and conjugation count. -/
structure UpperCopy where
  offset : ℤ
  parity : ℕ

/-- The product of the original factor over every current signed copy. -/
def upperCopyProduct {ι : Type*} [Fintype ι] (copies : ι → UpperCopy)
    (V : ℤ → ℂ) (X : ℤ) : ℂ :=
  ∏ i, conjugatePow (copies i).parity (V (X + (copies i).offset))

/-- A new cube appends its exact scaled displacement and opposite-face conjugations. -/
def expandedUpperCopies {ι : Type*} {a : ℕ} (copies : ι → UpperCopy)
    (D : ℤ) (b : Fin a → ℤ) (i : ι × Finset (Fin a)) : UpperCopy where
  offset := (copies i.1).offset + D * ∑ j ∈ i.2, b j
  parity := (copies i.1).parity + i.2.card

/-- Conjugation counts add exactly, including all even cancellations. -/
theorem conjugatePow_add (a b : ℕ) (z : ℂ) :
    conjugatePow (a + b) z = conjugatePow a (conjugatePow b z) := by
  induction a with
  | zero => simp only [Nat.zero_add, conjugatePow]
  | succ a ih => simp only [Nat.succ_add, conjugatePow, ih]

/-- Paper: `b:sp-iteration`, every signed-copy product remains a unit factor. -/
theorem norm_upperCopyProduct {ι : Type*} [Fintype ι] (copies : ι → UpperCopy)
    (V : ℤ → ℂ) (hV : ∀ X, ‖V X‖ = 1) (X : ℤ) :
    ‖upperCopyProduct copies V X‖ = 1 := by
  simp only [upperCopyProduct, norm_prod, norm_conjugatePow, hV, Finset.prod_const_one]

/-- Paper: `b:sp-iteration`.
The upper cube produces precisely the original copies with offsets `z + D sum b`; no phase variable,
parity or future coordinate is replaced. -/
theorem complexCube_upperCopyProduct {ι : Type*} [Fintype ι] {a : ℕ}
    (copies : ι → UpperCopy) (D X : ℤ) (b : Fin a → ℤ) (V : ℤ → ℂ) (y : ℤ) :
    complexCube (fun z => upperCopyProduct copies V (X + D * z)) b y =
      upperCopyProduct (expandedUpperCopies copies D b) V (X + D * y) := by
  simp only [complexCube, upperCopyProduct, conjugatePow_prod, Fintype.prod_prod_type]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro face _
  dsimp only [expandedUpperCopies]
  rw [Nat.add_comm (copies i).parity face.card, conjugatePow_add]
  congr 2
  congr 1
  ring

/-- Paper: `b:sp-iteration`, original factor families stay separate through signed copies. -/
theorem upperCopyProduct_mul {ι : Type*} [Fintype ι] (copies : ι → UpperCopy)
    (V W : ℤ → ℂ) (X : ℤ) :
    upperCopyProduct copies (fun z => V z * W z) X =
      upperCopyProduct copies V X * upperCopyProduct copies W X := by
  simp only [upperCopyProduct, conjugatePow_mul, Finset.prod_mul_distrib]

/-- Paper: `b:sp-iteration`, upper window products can be partitioned before any norm is taken. -/
theorem upperCopyProduct_prod {ι κ : Type*} [Fintype ι] (copies : ι → UpperCopy)
    (windows : Finset κ) (V : κ → ℤ → ℂ) (X : ℤ) :
    upperCopyProduct copies (fun z => ∏ j ∈ windows, V j z) X =
      ∏ j ∈ windows, upperCopyProduct copies (V j) X := by
  simp only [upperCopyProduct, conjugatePow_prod]
  exact Finset.prod_comm

/-- Paper: `b:sp-iteration`, each cube multiplies the actual copy count by exactly `2^a`. -/
theorem expandedUpperCopies_card {ι : Type*} [Fintype ι] (a : ℕ) :
    Fintype.card (ι × Finset (Fin a)) = Fintype.card ι * 2 ^ a := by
  simp

end GelfondSarnak.Local
