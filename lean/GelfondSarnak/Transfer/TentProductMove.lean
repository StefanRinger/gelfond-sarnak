module

public import GelfondSarnak.Transfer.TentWeights
public import GelfondSarnak.Transfer.ProductPerturbation

@[expose] public section

/-! Preserving the enlarged product weight during every short translation. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer
noncomputable section
open Classical

/-- The actual weight is the product over all listed coordinates. -/
def productTentWeight {ι : Type*} [Fintype ι] (radius : ι → ℝ)
    (coordinate : ι → UnitAddCircle) : ℝ :=
  ∏ i, normalizedTent (radius i) (coordinate i)

/-- The companion weight uses doubled radii and their correct normalization. -/
def doubledProductTentWeight {ι : Type*} [Fintype ι] (radius : ι → ℝ)
    (coordinate : ι → UnitAddCircle) : ℝ :=
  productTentWeight (fun i => 2 * radius i) coordinate

/-- Every factor of a nonzero product weight lies in its genuine tent support. -/
theorem tent_ne_zero_of_productTentWeight_ne_zero {ι : Type*} [Fintype ι]
    (radius : ι → ℝ) (coordinate : ι → UnitAddCircle)
    (h : productTentWeight radius coordinate ≠ 0) (i : ι) :
    Fourier.circleTent (radius i) (coordinate i) ≠ 0 := by
  have hi := (Finset.prod_ne_zero_iff.mp h) i (Finset.mem_univ _)
  exact (div_ne_zero_iff.mp hi).1

/-- The companion weight stays nonnegative before any change of measure. -/
theorem doubledProductTentWeight_nonneg {ι : Type*} [Fintype ι]
    (radius : ι → ℝ) (hr : ∀ i, 0 < radius i) (coordinate : ι → UnitAddCircle) :
    0 ≤ doubledProductTentWeight radius coordinate :=
  Finset.prod_nonneg (fun i _ => normalizedTent_nonneg (mul_pos (by norm_num) (hr i)) _)

/-- Paper: b:sp-move.
The pointwise product estimate is checked on the support of either original
weight. Its right side is the doubled weight at the original point, so no
conditional or translated marginal is inserted afterwards. -/
theorem productTentWeight_move {ι : Type*} [Fintype ι]
    (radius : ι → ℝ) (hr : ∀ i, 0 < radius i) (x y : ι → UnitAddCircle)
    {ε : ℝ} (hε : 0 ≤ ε) (hεsmall : ε ≤ 1 / 3)
    (hmove : productTentWeight radius x ≠ 0 ∨ productTentWeight radius y ≠ 0 →
      ∀ i, ‖x i - y i‖ ≤ ε * radius i) :
    |productTentWeight radius x - productTentWeight radius y| ≤
      (Fintype.card ι : ℝ) * (6 : ℝ) ^ Fintype.card ι * ε *
        doubledProductTentWeight radius x := by
  by_cases hs : productTentWeight radius x ≠ 0 ∨ productTentWeight radius y ≠ 0
  · have hcoord (i : ι) : Fourier.circleTent (radius i) (x i) ≠ 0 ∨
        Fourier.circleTent (radius i) (y i) ≠ 0 := by
      rcases hs with hx | hy
      · exact Or.inl (tent_ne_zero_of_productTentWeight_ne_zero radius x hx i)
      · exact Or.inr (tent_ne_zero_of_productTentWeight_ne_zero radius y hy i)
    have hinv (i : ι) : (radius i)⁻¹ ≤ 6 * normalizedTent (2 * radius i) (x i) :=
      inverse_radius_le_doubledTent (hr i) hεsmall (x i) (y i) (hmove hs i) (hcoord i)
    have h := product_perturbation_bound Finset.univ
      (fun i => normalizedTent (radius i) (x i))
      (fun i => normalizedTent (radius i) (y i))
      (fun i => normalizedTent (2 * radius i) (x i)) (by norm_num : (0 : ℝ) ≤ 6) hε
      (fun i _ => normalizedTent_nonneg (mul_pos (by norm_num) (hr i)) _)
      (fun i _ => by
        rw [abs_of_nonneg (normalizedTent_nonneg (hr i) _)]
        exact (normalizedTent_le_inv (hr i) _).trans (hinv i))
      (fun i _ => by
        rw [abs_of_nonneg (normalizedTent_nonneg (hr i) _)]
        exact (normalizedTent_le_inv (hr i) _).trans (hinv i))
      (fun i _ => ?_)
    · simpa only [productTentWeight, doubledProductTentWeight, Finset.card_univ] using h
    · calc
        _ ≤ ε / radius i := normalizedTent_sub_le (hr i) _ _ (hmove hs i)
        _ = ε * (radius i)⁻¹ := div_eq_mul_inv _ _
        _ ≤ ε * (6 * normalizedTent (2 * radius i) (x i)) :=
          mul_le_mul_of_nonneg_left (hinv i) hε
        _ = _ := by ring
  · push_neg at hs
    rw [hs.1, hs.2, sub_self, abs_zero]
    exact mul_nonneg (by positivity)
      (doubledProductTentWeight_nonneg radius hr x)

end
end GelfondSarnak.Transfer
