import GelfondSarnak.GRH.PolynomialDrawCounting
import GelfondSarnak.GRH.LinearMinorDistances

/-!
# Uniform mass of the actual independently drawn product kernel

The zero event is paid for under the original product law. Positive
increment products are counted by the proved injection into ordered
factorizations and finite records. The resulting divisor sum retains its
exact finite endpoint and explicit factor `(2/bound)^order`.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GelfondSarnak.GRH

noncomputable section
open Classical

/-- Paper: a:classical-weyl-log. The natural increment product vanishes
exactly on the original union of zero-difference events. -/
theorem drawAbsoluteProduct_eq_zero_iff {bound order : ℕ} (draw : DrawSamples bound order) :
    drawAbsoluteProduct draw = 0 ↔ drawHasZero draw := by
  rw [drawHasZero_iff]
  simp only [drawAbsoluteProduct, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
    Int.natAbs_eq_zero]

/-- Paper: a:classical-weyl-log. The actual positive-product kernel
mass is bounded by the ordered-factorization sum and the finite records. -/
theorem positive_draw_kernel_sum_le (bound order : ℕ) (height alpha : ℝ)
    (hheight : 0 ≤ height) :
    (∑ draw ∈ (Finset.univ : Finset (DrawSamples bound order)).filter
        (fun draw => 0 < drawAbsoluteProduct draw),
      linearMinorKernel height (alpha * (drawAbsoluteProduct draw : ℝ))) ≤
      ((2 * bound : ℕ) : ℝ) ^ order *
        ∑ product ∈ Finset.Icc 1 (bound ^ order),
          (Arithmetic.divisorCount order product : ℝ) *
            linearMinorKernel height (alpha * (product : ℝ)) := by
  let draws := (Finset.univ : Finset (DrawSamples bound order)).filter
    (fun draw => 0 < drawAbsoluteProduct draw)
  let fibers : ℕ → Finset (DrawSamples bound order) := fun product =>
    draws.filter (fun draw => drawAbsoluteProduct draw = product)
  have hpartition :
      (∑ draw ∈ draws, linearMinorKernel height (alpha * (drawAbsoluteProduct draw : ℝ))) =
      ∑ product ∈ Finset.Icc 1 (bound ^ order),
        ∑ draw ∈ fibers product, linearMinorKernel height (alpha * (drawAbsoluteProduct draw : ℝ)) := by
    symm
    apply Finset.sum_fiberwise_of_maps_to
    intro draw hdraw
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hdraw).2, drawAbsoluteProduct_le draw⟩
  change (∑ draw ∈ draws, linearMinorKernel height (alpha * (drawAbsoluteProduct draw : ℝ))) ≤ _
  rw [hpartition, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro product hproduct
  have hpositive : 0 < product := (Finset.mem_Icc.mp hproduct).1
  have hfiberSubset : fibers product ⊆
      (Finset.univ : Finset (DrawSamples bound order)).filter
        (fun draw => drawAbsoluteProduct draw = product) := by
    intro draw hdraw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hdraw).2⟩
  have hcard : ((fibers product).card : ℝ) ≤
      (Arithmetic.divisorCount order product : ℝ) * ((2 * bound : ℕ) : ℝ) ^ order := by
    have h := (Finset.card_le_card hfiberSubset).trans (by
      simpa only [← Fintype.card_subtype] using
        drawAbsoluteProduct_fiber_card_le bound order product hpositive)
    exact_mod_cast h
  have hconstant : (∑ draw ∈ fibers product,
      linearMinorKernel height (alpha * (drawAbsoluteProduct draw : ℝ))) =
      ((fibers product).card : ℝ) * linearMinorKernel height (alpha * (product : ℝ)) := by
    calc
      _ = ∑ _draw ∈ fibers product, linearMinorKernel height (alpha * (product : ℝ)) := by
        apply Finset.sum_congr rfl
        intro draw hdraw
        rw [(Finset.mem_filter.mp hdraw).2]
      _ = _ := by simp
  rw [hconstant]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_right hcard (linearMinorKernel_nonneg hheight _)

/-- Paper: a:classical-weyl-log. A list of genuine uniform laws gives
its exact constant probability weight on every original draw. -/
theorem uniform_draw_product_weight {bound : ℕ} [NeZero bound]
    (laws : List (FiniteLaw (Fin bound)))
    (huniform : ∀ law ∈ laws, law = FiniteLaw.uniform (Fin bound))
    (draw : DrawSamples bound laws.length) :
    (drawProductLaw laws).weight draw = ((bound : ℝ)⁻¹) ^ (2 * laws.length) := by
  induction laws with
  | nil => simp only [drawProductLaw, FiniteLaw.uniform, Fintype.card_punit, Nat.cast_one,
      inv_one, List.length_nil, mul_zero, pow_zero]
  | cons law laws ih =>
    have hlaw := huniform law (by simp)
    have hprevious := ih (fun p hp => huniform p (by simp only [List.mem_cons]; exact Or.inr hp)) draw.1
    change (drawProductLaw laws).weight draw.1 * (law.weight draw.2.1 * law.weight draw.2.2) = _
    rw [hprevious, hlaw]
    simp only [FiniteLaw.uniform, Fintype.card_fin, List.length_cons]
    rw [show 2 * (laws.length + 1) = 2 * laws.length + 2 by omega, pow_add, pow_two]

/-- Paper: a:classical-weyl-log. The uniform probability weight exactly
cancels the original-index part of the finite recovery record. -/
theorem uniform_draw_record_factor {bound : ℕ} (hbound : 0 < bound) (order : ℕ) :
    ((bound : ℝ)⁻¹) ^ (2 * order) * ((2 * bound : ℕ) : ℝ) ^ order =
      (2 / (bound : ℝ)) ^ order := by
  have hboundReal : (0 : ℝ) < bound := by exact_mod_cast hbound
  rw [pow_mul, ← mul_pow]
  congr 1
  push_cast
  field_simp [hboundReal.ne']
  <;> ring

/-- Paper: a:classical-weyl-log. The kernel mass separates the original
zero event and the actual positive-product divisor sum. The zero-event
budget is an ordinary intermediate bound, discharged in the final theorem. -/
theorem uniform_draw_kernel_mass_of_zero_bound {bound : ℕ} [NeZero bound]
    (hbound : 0 < bound) (laws : List (FiniteLaw (Fin bound)))
    (huniform : ∀ law ∈ laws, law = FiniteLaw.uniform (Fin bound))
    (height alpha zeroBudget : ℝ) (hheight : 0 ≤ height)
    (hzero : (drawProductLaw laws).real (fun draw => if drawHasZero draw then 1 else 0) ≤ zeroBudget) :
    (drawProductLaw laws).real (fun draw =>
      linearMinorKernel height (alpha * (drawAbsoluteProduct draw : ℝ))) ≤
      height * zeroBudget + (2 / (bound : ℝ)) ^ laws.length *
        ∑ product ∈ Finset.Icc 1 (bound ^ laws.length),
          (Arithmetic.divisorCount laws.length product : ℝ) *
            linearMinorKernel height (alpha * (product : ℝ)) := by
  let zeroPart : DrawSamples bound laws.length → ℝ :=
    fun draw => if drawHasZero draw then 1 else 0
  let positivePart : DrawSamples bound laws.length → ℝ := fun draw =>
    if 0 < drawAbsoluteProduct draw
      then linearMinorKernel height (alpha * (drawAbsoluteProduct draw : ℝ)) else 0
  have hsplit : (fun draw : DrawSamples bound laws.length =>
      linearMinorKernel height (alpha * (drawAbsoluteProduct draw : ℝ))) =
      fun draw => height * zeroPart draw + positivePart draw := by
    funext draw
    by_cases hz : drawHasZero draw
    · have hproduct := (drawAbsoluteProduct_eq_zero_iff draw).mpr hz
      simp only [zeroPart, positivePart, hz, ite_true, hproduct, Nat.cast_zero, mul_zero,
        Nat.lt_irrefl, ite_false, mul_one, add_zero, linearMinorKernel, circleNorm_zero,
        truncatedReciprocal]
    · have hproduct : 0 < drawAbsoluteProduct draw :=
        Nat.pos_of_ne_zero (fun h => hz ((drawAbsoluteProduct_eq_zero_iff draw).mp h))
      simp only [zeroPart, positivePart, hz, ite_false, hproduct, ite_true, mul_zero, zero_add]
  rw [hsplit, FiniteLaw.real_add, FiniteLaw.real_const_mul]
  apply add_le_add (mul_le_mul_of_nonneg_left hzero hheight)
  unfold FiniteLaw.real
  simp_rw [uniform_draw_product_weight laws huniform]
  rw [← Finset.mul_sum]
  have hsum : (∑ draw : DrawSamples bound laws.length, positivePart draw) =
      ∑ draw ∈ (Finset.univ : Finset (DrawSamples bound laws.length)).filter
          (fun draw => 0 < drawAbsoluteProduct draw),
        linearMinorKernel height (alpha * (drawAbsoluteProduct draw : ℝ)) := by
    rw [Finset.sum_filter]
  rw [hsum]
  have hpositive := positive_draw_kernel_sum_le bound laws.length height alpha hheight
  have hscaled := mul_le_mul_of_nonneg_left hpositive
    (show (0 : ℝ) ≤ ((bound : ℝ)⁻¹) ^ (2 * laws.length) by positivity)
  simpa only [← mul_assoc, uniform_draw_record_factor hbound laws.length] using hscaled

/-- Paper: a:classical-weyl-log. The genuine independent uniform kernel
mass is bounded by the original zero-event cost and the positive divisor
sum. Every factor, endpoint and normalization is explicit. -/
theorem uniform_draw_kernel_sum_le (bound order : ℕ) (hbound : 0 < bound)
    (height alpha : ℝ) (hheight : 0 ≤ height) :
    letI : NeZero bound := ⟨hbound.ne'⟩
    (drawProductLaw (List.replicate order (FiniteLaw.uniform (Fin bound)))).real
      (fun draw => linearMinorKernel height
        (alpha * ∏ i, ((drawVector draw i).natAbs : ℝ))) ≤
      (order : ℝ) * height / (bound : ℝ) + (2 / (bound : ℝ)) ^ order *
        ∑ product ∈ Finset.Icc 1 (bound ^ order),
          (Arithmetic.divisorCount order product : ℝ) *
            linearMinorKernel height (alpha * (product : ℝ)) := by
  letI : NeZero bound := ⟨hbound.ne'⟩
  have h := uniform_draw_kernel_mass_of_zero_bound hbound
    (List.replicate order (FiniteLaw.uniform (Fin bound)))
    (fun law hlaw => (List.mem_replicate.mp hlaw).2)
    height alpha ((order : ℝ) / (bound : ℝ)) hheight (uniform_zero_probability_le hbound order)
  have hidentity : height * ((order : ℝ) / (bound : ℝ)) =
      (order : ℝ) * height / (bound : ℝ) := by ring
  simpa only [List.length_replicate, drawAbsoluteProduct, Nat.cast_prod, hidentity] using h

end
end GelfondSarnak.GRH
