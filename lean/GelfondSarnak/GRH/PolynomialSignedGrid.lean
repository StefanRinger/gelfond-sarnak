import GelfondSarnak.GRH.PolynomialTypeIIShifts
import GelfondSarnak.Arithmetic.DivisorRefinement
import Mathlib.Data.Fintype.BigOperators

/-!
# Actual signed product boxes with different coordinate widths

These full displacement boxes are different from the probability law of
independent pairs. Their positive product fibers are therefore counted
directly. The finite zero-event union is counted separately and retains
its actual coordinate widths.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GelfondSarnak.GRH

noncomputable section
open Classical

/-- The full signed displacement box, with one original width per coordinate. -/
def signedIncrementBox {order : ℕ} (widths : Fin order → ℕ) : Finset (Fin order → ℤ) :=
  Fintype.piFinset (fun i => Finset.Ioo (-(widths i : ℤ)) (widths i : ℤ))

/-- The actual natural product of the absolute signed increments. -/
def signedAbsoluteProduct {order : ℕ} (vector : Fin order → ℤ) : ℕ :=
  ∏ i : Fin order, (vector i).natAbs

/-- The complete sign record of the original signed vector. -/
def signedVectorRecord {order : ℕ} (vector : Fin order → ℤ) : Fin order → Bool :=
  fun i => decide (vector i ≤ 0)

/-- Paper: a:classical-product-grid. A signed vector is recovered from
its absolute entries and its sign record, including zero entries. -/
theorem signedVectorRecord_recover {order : ℕ} (first second : Fin order → ℤ)
    (habsolute : ∀ i, (first i).natAbs = (second i).natAbs)
    (hrecord : signedVectorRecord first = signedVectorRecord second) : first = second := by
  funext i
  have hsign : first i ≤ 0 ↔ second i ≤ 0 := decide_eq_decide.mp (congrFun hrecord i)
  have habs := habsolute i
  by_cases h : first i ≤ 0
  · have hs := hsign.mp h
    omega
  · have hs : ¬ second i ≤ 0 := fun h' => h (hsign.mpr h')
    omega

/-- Paper: a:classical-product-grid. A positive signed product gives
an actual positive ordered factorization, with no zero increment. -/
theorem signedAbsoluteProduct_positive_factors {order product : ℕ}
    (hproduct : 0 < product) (vector : Fin order → ℤ)
    (heq : signedAbsoluteProduct vector = product) (i : Fin order) :
    0 < (vector i).natAbs := by
  apply Nat.pos_of_ne_zero
  intro hzero
  have hvanish : signedAbsoluteProduct vector = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hzero
  omega

/-- The explicit recovery injection for a genuine positive signed product fiber. -/
def signedProductFiberEmbedding {order : ℕ} (widths : Fin order → ℕ)
    (product : ℕ) (hproduct : 0 < product) :
    ↥((signedIncrementBox widths).filter (fun vector => signedAbsoluteProduct vector = product)) ↪
      Arithmetic.OrderedFactorization order product × (Fin order → Bool) where
  toFun vector :=
    (⟨fun i => (vector.val i).natAbs,
      fun i => signedAbsoluteProduct_positive_factors hproduct vector.val
        (Finset.mem_filter.mp vector.property).2 i,
      (Finset.mem_filter.mp vector.property).2⟩, signedVectorRecord vector.val)
  inj' := by
    intro first second heq
    apply Subtype.ext
    apply signedVectorRecord_recover
    · intro i
      exact congrArg (fun x => (x.1 : Arithmetic.OrderedFactorization order product).val i) heq
    · exact congrArg Prod.snd heq

/-- Paper: a:classical-product-grid. A positive product in the actual
signed box has at most `2^order * d_order(product)` original vectors. -/
theorem signedAbsoluteProduct_fiber_card_le {order : ℕ} (widths : Fin order → ℕ)
    (product : ℕ) (hproduct : 0 < product) :
    ((signedIncrementBox widths).filter (fun vector => signedAbsoluteProduct vector = product)).card ≤
      2 ^ order * Arithmetic.divisorCount order product := by
  have h := Fintype.card_le_of_injective
    (signedProductFiberEmbedding widths product hproduct)
    (signedProductFiberEmbedding widths product hproduct).injective
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool, Arithmetic.divisorCount, Nat.mul_comm] using h

/-- Paper: a:classical-product-grid. The actual signed product is at
most the product of its original coordinate widths. -/
theorem signedAbsoluteProduct_le {order : ℕ} (widths : Fin order → ℕ)
    (vector : Fin order → ℤ) (hvector : vector ∈ signedIncrementBox widths) :
    signedAbsoluteProduct vector ≤ ∏ i : Fin order, widths i := by
  apply Finset.prod_le_prod'
  intro i _
  have hi := (Fintype.mem_piFinset.mp hvector) i
  have hb := Finset.mem_Ioo.mp hi
  omega

/-- Paper: a:classical-product-grid. The full signed box has its actual
finite mass, bounded by `2^order` times the original product of widths. -/
theorem signedIncrementBox_card_le {order : ℕ} (widths : Fin order → ℕ) :
    (signedIncrementBox widths).card ≤ 2 ^ order * ∏ i : Fin order, widths i := by
  rw [signedIncrementBox, Fintype.card_piFinset]
  calc
    _ ≤ ∏ i : Fin order, 2 * widths i := Finset.prod_le_prod'
      (fun i _ => signed_shift_box_card_le (widths i))
    _ = _ := by rw [Finset.prod_mul_distrib]; simp

/-- Paper: a:classical-product-grid. Every coordinate-zero fiber has
exactly the product of the other actual box cardinalities. -/
theorem signed_coordinate_zero_card {order : ℕ} (widths : Fin order → ℕ)
    (hwidths : ∀ i, 0 < widths i) (coordinate : Fin order) :
    ((signedIncrementBox widths).filter (fun vector => vector coordinate = 0)).card =
      ∏ i ∈ (Finset.univ : Finset (Fin order)).erase coordinate,
        (Finset.Ioo (-(widths i : ℤ)) (widths i : ℤ)).card := by
  apply Fintype.card_filter_piFinset_eq_of_mem
  exact Finset.mem_Ioo.mpr ⟨by have h := hwidths coordinate; omega,
    by have h := hwidths coordinate; omega⟩

/-- Paper: a:classical-product-grid. The zero-product event is counted
by a genuine finite union of coordinate-zero fibers. No independence or
normalization is silently substituted for this full signed box. -/
theorem signed_zero_product_card_le {order : ℕ} (widths : Fin order → ℕ)
    (hwidths : ∀ i, 0 < widths i) :
    ((signedIncrementBox widths).filter (fun vector => signedAbsoluteProduct vector = 0)).card ≤
      ∑ coordinate : Fin order,
        ∏ i ∈ (Finset.univ : Finset (Fin order)).erase coordinate, 2 * widths i := by
  have heq : (signedIncrementBox widths).filter (fun vector => signedAbsoluteProduct vector = 0) =
      (Finset.univ : Finset (Fin order)).biUnion
        (fun coordinate => (signedIncrementBox widths).filter (fun vector => vector coordinate = 0)) := by
    ext vector
    simp only [Finset.mem_filter, signedAbsoluteProduct, Finset.prod_eq_zero_iff,
      Finset.mem_univ, true_and, Int.natAbs_eq_zero, Finset.mem_biUnion]
    constructor
    · rintro ⟨hv, coordinate, hz⟩
      exact ⟨coordinate, hv, hz⟩
    · rintro ⟨coordinate, hv, hz⟩
      exact ⟨hv, coordinate, hz⟩
  rw [heq]
  apply Finset.card_biUnion_le.trans
  apply Finset.sum_le_sum
  intro coordinate _
  rw [signed_coordinate_zero_card widths hwidths coordinate]
  exact Finset.prod_le_prod' (fun i _ => signed_shift_box_card_le (widths i))

end
end GelfondSarnak.GRH
