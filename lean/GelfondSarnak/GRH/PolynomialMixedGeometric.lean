import GelfondSarnak.GRH.PolynomialMixedWindows
import GelfondSarnak.GRH.LinearMinorTypeIICorrelations

/-!
# The geometric endpoint of the genuine mixed polynomial cube

The full shifted product window is retained. The final linear phase is
computed from the actual row and column draws, rather than supplied as an
assumption. The resulting bound is ready for the remaining alternating
norm and divisor-counting argument.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GelfondSarnak.GRH

noncomputable section

/-- Paper: a:classical-prime-minor-leading. Any finite interval has
the capped geometric bound, with arbitrary constant phase and with its
actual cardinality bounded by the stated height. -/
theorem linear_sum_le_capped_kernel (indices : Finset ℕ)
    (hconnected : Set.OrdConnected (indices : Set ℕ)) (height alpha beta : ℝ)
    (hcard : (indices.card : ℝ) ≤ height) :
    ‖∑ n ∈ indices, e (alpha * (n : ℝ) + beta)‖ ≤ linearMinorKernel height alpha := by
  have htrivial : ‖∑ n ∈ indices, e (alpha * (n : ℝ) + beta)‖ ≤ height := by
    apply (norm_sum_le indices _).trans
    simpa only [norm_e, Finset.sum_const, nsmul_eq_mul, mul_one] using hcard
  by_cases hzero : circleNorm alpha = 0
  · simpa only [linearMinorKernel, truncatedReciprocal, if_pos hzero] using htrivial
  · have hpositive : 0 < circleNorm alpha :=
      lt_of_le_of_ne (circleNorm_nonneg _) (Ne.symm hzero)
    have hgeometric := linear_sum_ordConnected_le indices hconnected alpha beta hpositive
    have hinverse : 1 / (2 * circleNorm alpha) ≤ (circleNorm alpha)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le hpositive
        (show circleNorm alpha ≤ 2 * circleNorm alpha by linarith)
    simp only [linearMinorKernel, truncatedReciprocal, if_neg hzero]
    exact le_min htrivial (hgeometric.trans hinverse)

/-- The actual natural columns of a shifted product window inside a
half-open Type-II column box. -/
def mixedNaturalColumns (length : ℕ) (window : Set ℤ) : Finset ℕ := by
  classical
  exact (Finset.Ico length (2 * length)).filter (fun n => (n : ℤ) ∈ window)

/-- Paper: a:classical-prime-minor-leading. Intersecting the shifted
integer window with the original natural box keeps an actual interval. -/
theorem mixedNaturalColumns_ordConnected (length : ℕ) (window : Set ℤ)
    (hwindow : Set.OrdConnected window) :
    Set.OrdConnected (mixedNaturalColumns length window : Set ℕ) := by
  classical
  refine ⟨fun first hfirst last hlast column hcolumn => ?_⟩
  simp only [mixedNaturalColumns, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
    at hfirst hlast ⊢
  refine ⟨⟨hfirst.1.1.trans hcolumn.1, hcolumn.2.trans_lt hlast.1.2⟩, ?_⟩
  exact hwindow.out hfirst.2 hlast.2
    ⟨by exact_mod_cast hcolumn.1, by exact_mod_cast hcolumn.2⟩

/-- Paper: a:classical-prime-minor-leading. The actual surviving
column set never exceeds the original Type-II box length. -/
theorem mixedNaturalColumns_card_le (length : ℕ) (window : Set ℤ) :
    (mixedNaturalColumns length window).card ≤ length := by
  classical
  have h := Finset.card_le_card (Finset.filter_subset
    (fun n : ℕ => (n : ℤ) ∈ window) (Finset.Ico length (2 * length)))
  rw [Nat.card_Ico] at h
  exact h.trans (by omega)

/-- The exact final slope of the mixed polynomial cube, including the sign convention of the
polynomial differences in `Differencing/Polynomial.lean`. -/
def mixedProductSlope {B D degree : ℕ} (rowDraw : DrawSamples B degree)
    (columnDraw : DrawSamples D (degree - 1)) (polynomial : Polynomial ℝ) : ℝ :=
  (-1 : ℝ) ^ (degree - 1) * (-1 : ℝ) ^ degree *
    (degree.factorial : ℝ) ^ 2 * polynomial.coeff degree *
    (∏ i : Fin degree, (drawVector rowDraw i : ℝ)) *
    ∏ j : Fin (degree - 1), (drawVector columnDraw j : ℝ)

/-- Paper: a:classical-prime-minor-leading. The genuine mixed cube,
with every shifted product cutoff retained, has the computed geometric
kernel bound. Zero slopes and empty surviving intervals are included. -/
theorem mixed_product_cube_geometric_bound {ι κ : Type*} {B D degree : ℕ}
    (hdegreePos : 1 ≤ degree) (rowDraw : DrawSamples B degree)
    (columnDraw : DrawSamples D (degree - 1))
    (polynomial : Polynomial ℝ) (hdegree : polynomial.natDegree ≤ degree)
    (rows columns products : Set ℤ) (hcolumns : Set.OrdConnected columns)
    (hproducts : Set.OrdConnected products) (row : ℤ)
    (rowShifts : ι → ℤ) (columnShifts : κ → ℤ) (length : ℕ) :
    ‖∑ n ∈ mixedNaturalColumns length
        (mixedProductWindow rows columns products row rowShifts columnShifts),
      drawCube columnDraw (fun column : ℤ =>
        drawCube rowDraw (fun m : ℤ => e (polynomial.eval ((m : ℝ) * (column : ℝ)))) row)
        (n : ℤ)‖ ≤
      linearMinorKernel (length : ℝ) (mixedProductSlope rowDraw columnDraw polynomial) := by
  simp_rw [mixed_drawCube_product_phase hdegreePos rowDraw columnDraw polynomial hdegree row]
  simp only [Int.cast_natCast]
  apply linear_sum_le_capped_kernel
  · exact mixedNaturalColumns_ordConnected length _
      (mixedProductWindow_ordConnected rows columns products hcolumns hproducts row rowShifts columnShifts)
  · exact_mod_cast mixedNaturalColumns_card_le length
      (mixedProductWindow rows columns products row rowShifts columnShifts)

end
end GelfondSarnak.GRH
