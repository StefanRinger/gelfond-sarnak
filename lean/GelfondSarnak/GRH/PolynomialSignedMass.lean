import GelfondSarnak.GRH.PolynomialSignedGrid
import GelfondSarnak.GRH.LinearMinorDistances

/-!
# Actual signed-grid kernel mass and its original normalization

The full signed displacement sum is bounded directly, using its own
finite fibers. It is not replaced by the different independent-pair draw
law. Coordinate widths may differ, as they do in the mixed Type-II grid.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GelfondSarnak.GRH

noncomputable section
open Classical

/-- Paper: a:classical-product-grid. The positive-product part of the
actual signed box is bounded by the positive ordered-factorization sum. -/
theorem signed_positive_weight_sum_le {order : ℕ} (widths : Fin order → ℕ)
    (weight : ℕ → ℝ) (hweight : ∀ product, 0 ≤ weight product) :
    (∑ vector ∈ (signedIncrementBox widths).filter (fun vector => 0 < signedAbsoluteProduct vector),
      weight (signedAbsoluteProduct vector)) ≤
      (2 : ℝ) ^ order *
        ∑ product ∈ Finset.Icc 1 (∏ i : Fin order, widths i),
          (Arithmetic.divisorCount order product : ℝ) * weight product := by
  let vectors := (signedIncrementBox widths).filter (fun vector => 0 < signedAbsoluteProduct vector)
  let fibers : ℕ → Finset (Fin order → ℤ) := fun product =>
    vectors.filter (fun vector => signedAbsoluteProduct vector = product)
  have hpartition : (∑ vector ∈ vectors, weight (signedAbsoluteProduct vector)) =
      ∑ product ∈ Finset.Icc 1 (∏ i : Fin order, widths i),
        ∑ vector ∈ fibers product, weight (signedAbsoluteProduct vector) := by
    symm
    apply Finset.sum_fiberwise_of_maps_to
    intro vector hvector
    have hv := Finset.mem_filter.mp hvector
    exact Finset.mem_Icc.mpr ⟨hv.2, signedAbsoluteProduct_le widths vector hv.1⟩
  change (∑ vector ∈ vectors, weight (signedAbsoluteProduct vector)) ≤ _
  rw [hpartition, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro product hproduct
  have hp : 0 < product := (Finset.mem_Icc.mp hproduct).1
  have hsubset : fibers product ⊆
      (signedIncrementBox widths).filter (fun vector => signedAbsoluteProduct vector = product) := by
    intro vector hvector
    obtain ⟨hv, heq⟩ := Finset.mem_filter.mp hvector
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, heq⟩
  have hcard : ((fibers product).card : ℝ) ≤
      (2 : ℝ) ^ order * (Arithmetic.divisorCount order product : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsubset).trans
      (signedAbsoluteProduct_fiber_card_le widths product hp)
  have hconstant : (∑ vector ∈ fibers product, weight (signedAbsoluteProduct vector)) =
      ((fibers product).card : ℝ) * weight product := by
    calc
      _ = ∑ _vector ∈ fibers product, weight product := by
        apply Finset.sum_congr rfl
        intro vector hvector
        rw [(Finset.mem_filter.mp hvector).2]
      _ = _ := by simp
  rw [hconstant]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcard (hweight product)

/-- Paper: a:classical-product-grid. The zero-product contribution
retains the exact finite union cost for all original coordinate widths. -/
theorem signed_zero_weight_sum_le {order : ℕ} (widths : Fin order → ℕ)
    (hwidths : ∀ i, 0 < widths i) (weight : ℕ → ℝ) (height : ℝ)
    (hheight : 0 ≤ height) (hzero : weight 0 ≤ height) :
    (∑ vector ∈ (signedIncrementBox widths).filter (fun vector => signedAbsoluteProduct vector = 0),
      weight (signedAbsoluteProduct vector)) ≤
      height * ∑ coordinate : Fin order,
        ∏ i ∈ (Finset.univ : Finset (Fin order)).erase coordinate, 2 * (widths i : ℝ) := by
  let zeros := (signedIncrementBox widths).filter (fun vector => signedAbsoluteProduct vector = 0)
  have hcard : (zeros.card : ℝ) ≤ ∑ coordinate : Fin order,
      ∏ i ∈ (Finset.univ : Finset (Fin order)).erase coordinate, 2 * (widths i : ℝ) := by
    exact_mod_cast signed_zero_product_card_le widths hwidths
  have heq : (∑ vector ∈ zeros, weight (signedAbsoluteProduct vector)) =
      (zeros.card : ℝ) * weight 0 := by
    calc
      _ = ∑ _vector ∈ zeros, weight 0 := by
        apply Finset.sum_congr rfl
        intro vector hvector
        rw [(Finset.mem_filter.mp hvector).2]
      _ = _ := by simp
  change (∑ vector ∈ zeros, weight (signedAbsoluteProduct vector)) ≤ _
  rw [heq]
  calc
    _ ≤ (zeros.card : ℝ) * height := mul_le_mul_of_nonneg_left hzero (Nat.cast_nonneg _)
    _ ≤ _ := by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hcard hheight

/-- Paper: a:classical-product-grid. The complete actual signed-grid
mass is bounded by its zero-event cost and positive divisor sum. -/
theorem signed_weight_sum_le {order : ℕ} (widths : Fin order → ℕ)
    (hwidths : ∀ i, 0 < widths i) (weight : ℕ → ℝ)
    (hweight : ∀ product, 0 ≤ weight product) (height : ℝ)
    (hheight : 0 ≤ height) (hzero : weight 0 ≤ height) :
    (∑ vector ∈ signedIncrementBox widths, weight (signedAbsoluteProduct vector)) ≤
      height * (∑ coordinate : Fin order,
        ∏ i ∈ (Finset.univ : Finset (Fin order)).erase coordinate, 2 * (widths i : ℝ)) +
      (2 : ℝ) ^ order *
        ∑ product ∈ Finset.Icc 1 (∏ i : Fin order, widths i),
          (Arithmetic.divisorCount order product : ℝ) * weight product := by
  rw [← Finset.sum_filter_add_sum_filter_not (signedIncrementBox widths)
    (fun vector => signedAbsoluteProduct vector = 0) (fun vector => weight (signedAbsoluteProduct vector))]
  apply add_le_add (signed_zero_weight_sum_le widths hwidths weight height hheight hzero)
  simpa only [Nat.pos_iff_ne_zero] using signed_positive_weight_sum_le widths weight hweight

/-- Paper: a:classical-product-grid. The zero-event union has exactly
the expected reciprocal-width normalization, with its finite factor. -/
theorem signed_zero_box_normalized {order : ℕ} (widths : Fin order → ℕ)
    (hwidths : ∀ i, 0 < widths i) :
    (∑ coordinate : Fin order,
        ∏ i ∈ (Finset.univ : Finset (Fin order)).erase coordinate, 2 * (widths i : ℝ)) /
        ((∏ i : Fin order, widths i : ℕ) : ℝ) =
      (2 : ℝ) ^ (order - 1) * ∑ coordinate : Fin order, (widths coordinate : ℝ)⁻¹ := by
  have hDnat : 0 < ∏ i : Fin order, widths i := Finset.prod_pos (fun i _ => hwidths i)
  have hD : (0 : ℝ) < ((∏ i : Fin order, widths i : ℕ) : ℝ) := by exact_mod_cast hDnat
  have hterm (coordinate : Fin order) :
      (∏ i ∈ (Finset.univ : Finset (Fin order)).erase coordinate, 2 * (widths i : ℝ)) =
        (2 : ℝ) ^ (order - 1) * ((∏ i : Fin order, widths i : ℕ) : ℝ) *
          (widths coordinate : ℝ)⁻¹ := by
    have hwidth : (0 : ℝ) < widths coordinate := by exact_mod_cast hwidths coordinate
    have hprod : (widths coordinate : ℝ) *
        (∏ i ∈ (Finset.univ : Finset (Fin order)).erase coordinate, (widths i : ℝ)) =
        ((∏ i : Fin order, widths i : ℕ) : ℝ) := by
      simpa only [Nat.cast_prod] using Finset.mul_prod_erase Finset.univ
        (fun i : Fin order => (widths i : ℝ)) (Finset.mem_univ coordinate)
    rw [Finset.prod_mul_distrib]
    simp only [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ coordinate),
      Finset.card_univ, Fintype.card_fin]
    rw [← hprod]
    field_simp [hwidth.ne']
    <;> ring
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  field_simp [hD.ne']
  <;> ring

/-- Paper: a:classical-product-grid. The complete signed kernel grid
has its actual reciprocal-width zero cost and exact positive divisor mass.
This bound is for the full signed box, not the independent-pair draw law. -/
theorem signed_grid_kernel_sum_normalized {order : ℕ} (widths : Fin order → ℕ)
    (hwidths : ∀ i, 0 < widths i) (height alpha : ℝ) (hheight : 0 ≤ height) :
    (∑ vector ∈ signedIncrementBox widths,
      linearMinorKernel height (alpha * ∏ i : Fin order, ((vector i).natAbs : ℝ))) /
        ((∏ i : Fin order, widths i : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (order - 1) * height *
          (∑ i : Fin order, (widths i : ℝ)⁻¹) +
        (2 : ℝ) ^ order *
          ((∑ product ∈ Finset.Icc 1 (∏ i : Fin order, widths i),
            (Arithmetic.divisorCount order product : ℝ) *
              linearMinorKernel height (alpha * (product : ℝ))) /
            ((∏ i : Fin order, widths i : ℕ) : ℝ)) := by
  have hDnat : 0 < ∏ i : Fin order, widths i := Finset.prod_pos (fun i _ => hwidths i)
  have hD : (0 : ℝ) < ((∏ i : Fin order, widths i : ℕ) : ℝ) := by exact_mod_cast hDnat
  have h := signed_weight_sum_le widths hwidths
    (fun product => linearMinorKernel height (alpha * (product : ℝ)))
    (fun product => linearMinorKernel_nonneg hheight _) height hheight
    (by simp only [Nat.cast_zero, mul_zero, linearMinorKernel, circleNorm_zero, truncatedReciprocal]; simp)
  have hdiv := div_le_div_of_nonneg_right h hD.le
  rw [add_div, mul_div_assoc, signed_zero_box_normalized widths hwidths, mul_div_assoc] at hdiv
  simpa only [signedAbsoluteProduct, Nat.cast_prod, ← mul_assoc,
    mul_comm height ((2 : ℝ) ^ (order - 1))] using hdiv

end
end GelfondSarnak.GRH
