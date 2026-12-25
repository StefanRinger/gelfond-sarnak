import GelfondSarnak.GRH.PolynomialAverageWeyl
import GelfondSarnak.GRH.PolynomialProductGrid
import GelfondSarnak.GRH.PolynomialDrawMass

/-! # A rational Weyl bound with an explicit differencing window

The actual uniform draw law is joined to its proved product fibers and
the rational product grid. The window remains a free parameter. In
particular, the zero-increment cost and the interval boundary error are
retained and must both be paid for in a subsequent minor-arc application.
-/

set_option autoImplicit false

namespace GelfondSarnak.GRH

noncomputable section

open scoped BigOperators

/-- Paper: a:classical-product-grid. The explicit normalized rational
product-grid budget, with both logarithms at their actual finite scales. -/
def rationalProductGridBudget (denominator multiplier range degree : ℕ)
    (height : ℝ) : ℝ :=
  24 * (1 + Real.log (range : ℝ)) ^ (degree ^ 2 - 1) *
    (1 + Real.log (denominator : ℝ)) *
    ((multiplier : ℝ) / (denominator : ℝ) + (multiplier : ℝ) / height +
      (range : ℝ)⁻¹ + (denominator : ℝ) / ((range : ℝ) * height))

/-- Paper: a:classical-weyl-log. The genuine independent uniform
draw average obeys a rational product-grid estimate. No condition is
imposed on the already drawn increment products. -/
theorem uniform_polynomial_drawnKernel_rational_bound
    (approximation : ℚ) (hdenominator : 2 ≤ approximation.den)
    (alpha : ℝ)
    (happroximation : |alpha - (approximation : ℝ)| ≤
      1 / (approximation.den : ℝ) ^ 2)
    (bound order multiplier : ℕ) (hbound : 2 ≤ bound)
    (horder : 1 ≤ order) (hmultiplier : 1 ≤ multiplier)
    (height : ℝ) (hheight : 0 < height) :
    letI : NeZero bound := ⟨by omega⟩
    (drawProductLaw (List.replicate order (FiniteLaw.uniform (Fin bound)))).real
      (fun draw => linearMinorKernel height
        ((alpha * (multiplier : ℝ)) * ∏ i, ((drawVector draw i).natAbs : ℝ))) ≤
      (order : ℝ) * height / (bound : ℝ) +
        (2 : ℝ) ^ order * height *
          Real.sqrt (rationalProductGridBudget approximation.den multiplier
            (bound ^ order) order height) := by
  letI : NeZero bound := ⟨by omega⟩
  have hboundPos : 0 < bound := by omega
  have hboundReal : (0 : ℝ) < bound := by exact_mod_cast hboundPos
  have hrange : 2 ≤ bound ^ order := hbound.trans (by
    simpa only [pow_one] using
      pow_le_pow_right' (show 1 ≤ bound by omega) horder)
  have hrangeReal : (0 : ℝ) < (bound ^ order : ℕ) := by
    exact_mod_cast (show 0 < bound ^ order by omega)
  let total : ℝ := ∑ index ∈ Finset.Icc 1 (bound ^ order),
    (Arithmetic.divisorCount order index : ℝ) *
      linearMinorKernel height (alpha * ((multiplier * index : ℕ) : ℝ))
  have htotal : 0 ≤ total := by
    exact Finset.sum_nonneg (fun index _ =>
      mul_nonneg (Nat.cast_nonneg _) (linearMinorKernel_nonneg hheight.le _))
  have hgrid : (total / (((bound ^ order : ℕ) : ℝ) * height)) ^ 2 ≤
      rationalProductGridBudget approximation.den multiplier (bound ^ order) order height :=
    polynomial_product_grid_normalized approximation hdenominator alpha happroximation
      multiplier (bound ^ order) order hmultiplier hrange horder height hheight
  have hroot : total / (((bound ^ order : ℕ) : ℝ) * height) ≤
      Real.sqrt (rationalProductGridBudget approximation.den multiplier
        (bound ^ order) order height) := by
    have h := Real.sqrt_le_sqrt hgrid
    simpa only [Real.sqrt_sq_eq_abs,
      abs_of_nonneg (div_nonneg htotal (mul_pos hrangeReal hheight).le)] using h
  have hphase : (∑ index ∈ Finset.Icc 1 (bound ^ order),
      (Arithmetic.divisorCount order index : ℝ) *
        linearMinorKernel height ((alpha * (multiplier : ℝ)) * (index : ℝ))) = total := by
    apply Finset.sum_congr rfl
    intro index hindex
    congr 2
    push_cast
    ring
  have hmass := uniform_draw_kernel_sum_le bound order hboundPos
    height (alpha * (multiplier : ℝ)) hheight.le
  rw [hphase] at hmass
  have hfactor : (2 / (bound : ℝ)) ^ order * ((bound ^ order : ℕ) : ℝ) =
      (2 : ℝ) ^ order := by
    rw [Nat.cast_pow, div_pow]
    exact div_mul_cancel₀ _ (pow_ne_zero _ hboundReal.ne')
  have hrecover : (((bound ^ order : ℕ) : ℝ) * height) *
      (total / (((bound ^ order : ℕ) : ℝ) * height)) = total := by
    field_simp [hrangeReal.ne', hheight.ne']
  have hscale : (2 / (bound : ℝ)) ^ order * total ≤
      (2 : ℝ) ^ order * height *
        Real.sqrt (rationalProductGridBudget approximation.den multiplier
          (bound ^ order) order height) := by
    calc
      _ = (2 / (bound : ℝ)) ^ order *
          ((((bound ^ order : ℕ) : ℝ) * height) *
            (total / (((bound ^ order : ℕ) : ℝ) * height))) := by
        rw [hrecover]
      _ = ((2 / (bound : ℝ)) ^ order * ((bound ^ order : ℕ) : ℝ)) * height *
          (total / (((bound ^ order : ℕ) : ℝ) * height)) := by ring
      _ = (2 : ℝ) ^ order * height *
          (total / (((bound ^ order : ℕ) : ℝ) * height)) := by rw [hfactor]
      _ ≤ _ := mul_le_mul_of_nonneg_left hroot (by positivity)
  exact hmass.trans (add_le_add le_rfl hscale)

/-- Paper: a:classical-weyl-log. A genuine polynomial interval mean
has a rational Weyl bound with any finite differencing window. The
zero-increment term and the original boundary error are explicit. -/
theorem interval_weyl_rational_window
    (approximation : ℚ) (hdenominator : 2 ≤ approximation.den)
    (alpha : ℝ)
    (happroximation : |alpha - (approximation : ℝ)| ≤
      1 / (approximation.den : ℝ) ^ 2)
    (bound count multiplier length : ℕ) (hbound : 2 ≤ bound)
    (hmultiplier : 1 ≤ multiplier) (hlength : 0 < length)
    (polynomial : Polynomial ℝ) (hdegree : polynomial.natDegree ≤ count + 2)
    (hcoefficient : polynomial.coeff (count + 2) = alpha * (multiplier : ℝ))
    (start : ℤ) :
    ‖intervalMean start length (fun n => e (polynomial.eval (n : ℝ)))‖ ^
        (2 ^ (count + 1)) ≤
      (count + 1 : ℕ) / (bound : ℝ) + vdError (count + 1) bound length +
        (2 : ℝ) ^ (count + 1) *
          Real.sqrt (rationalProductGridBudget approximation.den
            ((count + 2).factorial * multiplier) (bound ^ (count + 1))
            (count + 1) (length : ℝ)) := by
  letI : NeZero bound := ⟨by omega⟩
  have hlengthReal : (0 : ℝ) < length := by exact_mod_cast hlength
  let law := FiniteLaw.uniform (Fin bound)
  let laws := List.replicate count law
  have hlist : law :: laws = List.replicate (count + 1) law := by
    exact List.replicate_succ.symm
  have hlen : (law :: laws).length = count + 1 := by
    simp only [laws, List.length_cons, List.length_replicate]
  have hcoefficient' :
      (((law :: laws).length + 1).factorial : ℝ) *
          polynomial.coeff ((law :: laws).length + 1) =
        alpha * (((count + 2).factorial * multiplier : ℕ) : ℝ) := by
    rw [hlen, show count + 1 + 1 = count + 2 by omega, hcoefficient]
    push_cast
    ring
  have hweyl := interval_weyl_average_kernel law laws polynomial
    (by simpa only [hlen, Nat.add_assoc] using hdegree) start hlength
  rw [hcoefficient', hlist] at hweyl
  simp only [List.length_replicate] at hweyl
  have hmultiplier' : 1 ≤ (count + 2).factorial * multiplier :=
    Nat.mul_le_mul (Nat.factorial_pos _ ) hmultiplier
  have hmass := uniform_polynomial_drawnKernel_rational_bound approximation hdenominator
    alpha happroximation bound (count + 1) ((count + 2).factorial * multiplier)
    hbound (by omega) hmultiplier' (length : ℝ) hlengthReal
  have hscaled := div_le_div_of_nonneg_right hmass hlengthReal.le
  have hmean :
      (drawProductLaw (List.replicate (count + 1) law)).real
          (fun draw => linearMinorKernel (length : ℝ)
            ((alpha * (((count + 2).factorial * multiplier : ℕ) : ℝ)) *
              ∏ i, ((drawVector draw i).natAbs : ℝ)) / (length : ℝ)) =
        (drawProductLaw (List.replicate (count + 1) law)).real
          (fun draw => linearMinorKernel (length : ℝ)
            ((alpha * (((count + 2).factorial * multiplier : ℕ) : ℝ)) *
              ∏ i, ((drawVector draw i).natAbs : ℝ))) / (length : ℝ) := by
    simp only [div_eq_mul_inv, FiniteLaw.real_mul_const]
  rw [hmean] at hweyl
  have hidentity :
      (((count + 1 : ℕ) : ℝ) * (length : ℝ) / (bound : ℝ) +
        (2 : ℝ) ^ (count + 1) * (length : ℝ) *
          Real.sqrt (rationalProductGridBudget approximation.den
            ((count + 2).factorial * multiplier) (bound ^ (count + 1))
            (count + 1) (length : ℝ))) / (length : ℝ) =
      ((count + 1 : ℕ) : ℝ) / (bound : ℝ) +
        (2 : ℝ) ^ (count + 1) *
          Real.sqrt (rationalProductGridBudget approximation.den
            ((count + 2).factorial * multiplier) (bound ^ (count + 1))
            (count + 1) (length : ℝ)) := by
    field_simp [hlengthReal.ne'] <;> ring
  rw [hidentity] at hscaled
  have h := hweyl.trans (add_le_add hscaled le_rfl)
  convert h using 1 <;> ring

end

end GelfondSarnak.GRH
