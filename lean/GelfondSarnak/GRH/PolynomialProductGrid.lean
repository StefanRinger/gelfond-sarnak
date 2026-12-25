import GelfondSarnak.GRH.LinearMinorRationalSum
import GelfondSarnak.Arithmetic.DivisorMoments

/-! # The finite divisor-weighted rational product grid

This is the actual Cauchy--Schwarz and divisor-moment step used before
the higher-degree differencing arguments. The quotient-block factor is
kept exact, including the final incomplete block.
-/

set_option autoImplicit false

namespace GelfondSarnak.GRH

noncomputable section

open scoped BigOperators

/-- Paper: a:classical-product-grid. Squaring the capped circle kernel
costs only its height, including at integral phases. -/
theorem linearMinorKernel_sq_le (height phase : ℝ) (hheight : 0 ≤ height) :
    linearMinorKernel height phase ^ 2 ≤ height * linearMinorKernel height phase := by
  have hnonnegative : 0 ≤ linearMinorKernel height phase :=
    truncatedReciprocal_nonneg hheight (circleNorm_nonneg phase)
  have hcap : linearMinorKernel height phase ≤ height :=
    truncatedReciprocal_le_height _ _
  simpa only [pow_two] using mul_le_mul_of_nonneg_right hcap hnonnegative

/-- Paper: a:classical-product-grid. The real divisor-weighted phase
sum obeys the exact finite product-grid bound. Its only approximation
premise is an actual reduced rational number. -/
theorem polynomial_product_grid_finite (approximation : ℚ)
    (hdenominator : 2 ≤ approximation.den) (alpha : ℝ)
    (happroximation : |alpha - (approximation : ℝ)| ≤ 1 / (approximation.den : ℝ) ^ 2)
    (multiplier range degree : ℕ) (hmultiplier : 1 ≤ multiplier)
    (hrange : 2 ≤ range) (hdegree : 1 ≤ degree)
    (height : ℝ) (hheight : 0 ≤ height) :
    (∑ index ∈ Finset.Icc 1 range, (Arithmetic.divisorCount degree index : ℝ) *
        linearMinorKernel height (alpha * ((multiplier * index : ℕ) : ℝ))) ^ 2 ≤
      (range : ℝ) * (1 + Real.log (range : ℝ)) ^ (degree ^ 2 - 1) * height *
        ((multiplier * range / (approximation.den / 2) + 1 : ℕ) : ℝ) *
        (4 * height + 8 * (approximation.den : ℝ) *
          (1 + Real.log (approximation.den : ℝ))) := by
  classical
  let indices := Finset.Icc 1 range
  let value := fun index : ℕ =>
    linearMinorKernel height (alpha * ((multiplier * index : ℕ) : ℝ))
  have hmultiplierPos : 0 < multiplier := by omega
  have hinjective : Set.InjOn (fun index : ℕ => multiplier * index) (indices : Set ℕ) := by
    intro first hfirst second hsecond heq
    exact Nat.eq_of_mul_eq_mul_left hmultiplierPos heq
  have hmoment : (∑ index ∈ indices, (Arithmetic.divisorCount degree index : ℝ) ^ 2) ≤
      (range : ℝ) * (1 + Real.log (range : ℝ)) ^ (degree ^ 2 - 1) := by
    simpa only [indices, Nat.floor_natCast] using
      Arithmetic.divisor_square_moment degree hdegree (range : ℝ) (by exact_mod_cast hrange)
  have hkernel := rational_linear_kernel_sum_le approximation hdenominator alpha happroximation
    height hheight (indices.image (fun index => multiplier * index)) (multiplier * range)
    (by
      intro index hindex
      obtain ⟨original, horiginal, rfl⟩ := Finset.mem_image.mp hindex
      exact Nat.mul_le_mul_left multiplier (Finset.mem_Icc.mp horiginal).2)
  rw [Finset.sum_image hinjective] at hkernel
  have hsquare : (∑ index ∈ indices, value index ^ 2) ≤
      height * (∑ index ∈ indices, value index) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun index _ => linearMinorKernel_sq_le height _ hheight)
  have hsquareBound : (∑ index ∈ indices, value index ^ 2) ≤
      height * (((multiplier * range / (approximation.den / 2) + 1 : ℕ) : ℝ) *
        (4 * height + 8 * (approximation.den : ℝ) *
          (1 + Real.log (approximation.den : ℝ)))) :=
    hsquare.trans (mul_le_mul_of_nonneg_left hkernel hheight)
  have hlogrange : 0 ≤ Real.log (range : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ range by omega))
  have hcauchy := Finset.sum_mul_sq_le_sq_mul_sq indices
    (fun index => (Arithmetic.divisorCount degree index : ℝ)) value
  calc
    _ ≤ (∑ index ∈ indices, (Arithmetic.divisorCount degree index : ℝ) ^ 2) *
        (∑ index ∈ indices, value index ^ 2) := hcauchy
    _ ≤ ((range : ℝ) * (1 + Real.log (range : ℝ)) ^ (degree ^ 2 - 1)) *
        (height * (((multiplier * range / (approximation.den / 2) + 1 : ℕ) : ℝ) *
          (4 * height + 8 * (approximation.den : ℝ) *
            (1 + Real.log (approximation.den : ℝ))))) :=
      mul_le_mul hmoment hsquareBound (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
    _ = _ := by ring

/-- Paper: a:classical-product-grid. The normalized rational product
grid has exactly the four printed denominator/length terms, with explicit
constant 24 and both logarithmic losses retained at their actual scales. -/
theorem polynomial_product_grid_normalized (approximation : ℚ)
    (hdenominator : 2 ≤ approximation.den) (alpha : ℝ)
    (happroximation : |alpha - (approximation : ℝ)| ≤ 1 / (approximation.den : ℝ) ^ 2)
    (multiplier range degree : ℕ) (hmultiplier : 1 ≤ multiplier)
    (hrange : 2 ≤ range) (hdegree : 1 ≤ degree)
    (height : ℝ) (hheight : 0 < height) :
    ((∑ index ∈ Finset.Icc 1 range, (Arithmetic.divisorCount degree index : ℝ) *
        linearMinorKernel height (alpha * ((multiplier * index : ℕ) : ℝ))) /
      ((range : ℝ) * height)) ^ 2 ≤
      24 * (1 + Real.log (range : ℝ)) ^ (degree ^ 2 - 1) *
        (1 + Real.log (approximation.den : ℝ)) *
        ((multiplier : ℝ) / (approximation.den : ℝ) + (multiplier : ℝ) / height +
          (range : ℝ)⁻¹ + (approximation.den : ℝ) / ((range : ℝ) * height)) := by
  have hrangePos : (0 : ℝ) < range := by exact_mod_cast (show 0 < range by omega)
  have hdenominatorPos : (0 : ℝ) < approximation.den := by
    exact_mod_cast approximation.den_pos
  have hlogrange : 0 ≤ Real.log (range : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ range by omega))
  have hlogdenominator : 0 ≤ Real.log (approximation.den : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ approximation.den by omega))
  have hblocks := half_denominator_block_count_le approximation.den
    (multiplier * range) hdenominator
  simp only [Nat.cast_mul] at hblocks
  have hmass : 4 * height + 8 * (approximation.den : ℝ) *
      (1 + Real.log (approximation.den : ℝ)) ≤
      8 * (height + (approximation.den : ℝ)) *
        (1 + Real.log (approximation.den : ℝ)) := by
    nlinarith [mul_nonneg hheight.le hlogdenominator]
  have hfinite := polynomial_product_grid_finite approximation hdenominator alpha happroximation
    multiplier range degree hmultiplier hrange hdegree height hheight.le
  rw [div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos (mul_pos hrangePos hheight))).mpr
  calc
    _ ≤ (range : ℝ) * (1 + Real.log (range : ℝ)) ^ (degree ^ 2 - 1) * height *
        ((multiplier * range / (approximation.den / 2) + 1 : ℕ) : ℝ) *
        (4 * height + 8 * (approximation.den : ℝ) *
          (1 + Real.log (approximation.den : ℝ))) := hfinite
    _ ≤ (range : ℝ) * (1 + Real.log (range : ℝ)) ^ (degree ^ 2 - 1) * height *
        (3 * ((multiplier : ℝ) * (range : ℝ) / (approximation.den : ℝ) + 1)) *
        (8 * (height + (approximation.den : ℝ)) *
          (1 + Real.log (approximation.den : ℝ))) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hblocks (by positivity)) hmass
        (by positivity) (by positivity)
    _ = _ := by
      field_simp [hrangePos.ne', hheight.ne', hdenominatorPos.ne'] <;> ring

end

end GelfondSarnak.GRH
