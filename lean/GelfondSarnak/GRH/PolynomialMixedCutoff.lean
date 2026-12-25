import GelfondSarnak.GRH.PolynomialMixedGeometric

/-!
# Every cutoff in the actual mixed polynomial cube

The vertex cutoffs of the recursively expanded cube are identified exactly
with the previously defined intersection of shifted boxes and products.
Consequently the geometric bound applies to the actual expanded kernel,
including every zero and every original cutoff, rather than to an auxiliary
uncut phase alone.
-/

set_option autoImplicit false
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.GRH

noncomputable section

open Classical

/-- The actual displacement of a vertex in the independently drawn cube. -/
def cubeVertexShift {B order : ℕ} (draw : DrawSamples B order)
    (vertex : Finset (Fin order)) : ℤ :=
  ∑ i ∈ vertex, drawVector draw i

/-- Paper: a:classical-prime-minor-leading. Conjugation of a zero
cutoff remains zero at every cube order. -/
theorem conjugatePow_zero (order : ℕ) : conjugatePow order 0 = 0 := by
  induction order with
  | zero => rfl
  | succ order ih => simp only [conjugatePow, ih, map_zero]

/-- Paper: a:classical-prime-minor-leading. The cutoff of an actual
sampled cube is exactly the intersection of its vertex cutoffs. -/
theorem drawCube_cutoff_eq {B order : ℕ} (draw : DrawSamples B order)
    (condition : ℤ → Prop) [DecidablePred condition] (phase : ℤ → ℂ) (point : ℤ) :
    drawCube draw (fun n => if condition n then phase n else 0) point =
      if ∀ vertex : Finset (Fin order), condition (point + cubeVertexShift draw vertex)
      then drawCube draw phase point else 0 := by
  classical
  rw [drawCube_eq_complexCube, drawCube_eq_complexCube]
  unfold complexCube
  by_cases hall : ∀ vertex : Finset (Fin order), condition (point + cubeVertexShift draw vertex)
  · rw [if_pos hall]
    apply Finset.prod_congr rfl
    intro vertex _
    change conjugatePow vertex.card
      (if condition (point + cubeVertexShift draw vertex)
        then phase (point + cubeVertexShift draw vertex) else 0) = _
    rw [if_pos (hall vertex)]
    rfl
  · rw [if_neg hall]
    obtain ⟨vertex, hvertex⟩ := not_forall.mp hall
    apply Finset.prod_eq_zero (Finset.mem_univ vertex)
    change conjugatePow vertex.card
      (if condition (point + cubeVertexShift draw vertex)
        then phase (point + cubeVertexShift draw vertex) else 0) = 0
    rw [if_neg hvertex, conjugatePow_zero]

/-- The original box and product cutoff before any difference is taken. -/
def productBoxCutoff (rows columns products : Set ℤ)
    (phase : ℤ → ℤ → ℂ) (row column : ℤ) : ℂ := by
  classical
  exact if row ∈ rows ∧ column ∈ columns ∧ row * column ∈ products
    then phase row column else 0

/-- Paper: a:classical-prime-minor-leading. Two actual independent
cube expansions retain exactly every shifted row box, column box and
product restriction, with no discarded coefficient support. -/
theorem mixed_drawCube_cutoff_eq {B D rowOrder columnOrder : ℕ}
    (rowDraw : DrawSamples B rowOrder) (columnDraw : DrawSamples D columnOrder)
    (rows columns products : Set ℤ) (phase : ℤ → ℤ → ℂ) (row column : ℤ) :
    drawCube columnDraw (fun n =>
      drawCube rowDraw (fun m => productBoxCutoff rows columns products phase m n) row) column =
      if column ∈ mixedProductWindow rows columns products row
          (cubeVertexShift rowDraw) (cubeVertexShift columnDraw)
      then drawCube columnDraw (fun n => drawCube rowDraw (fun m => phase m n) row) column
      else 0 := by
  classical
  let condition : ℤ → Prop := fun n => ∀ vertex : Finset (Fin rowOrder),
    (row + cubeVertexShift rowDraw vertex) ∈ rows ∧ n ∈ columns ∧
      (row + cubeVertexShift rowDraw vertex) * n ∈ products
  have hrow : (fun n =>
      drawCube rowDraw (fun m => productBoxCutoff rows columns products phase m n) row) =
      fun n => if condition n then drawCube rowDraw (fun m => phase m n) row else 0 := by
    funext n
    simpa only [productBoxCutoff, condition] using (drawCube_cutoff_eq rowDraw
      (fun m => m ∈ rows ∧ n ∈ columns ∧ m * n ∈ products) (fun m => phase m n) row)
  rw [hrow]
  have hcondition :
      (∀ vertex : Finset (Fin columnOrder),
        condition (column + cubeVertexShift columnDraw vertex)) ↔
      column ∈ mixedProductWindow rows columns products row
        (cubeVertexShift rowDraw) (cubeVertexShift columnDraw) := by
    constructor
    · intro h
      exact ⟨fun i => (h ∅ i).1, fun j => (h j ∅).2.1, fun i j => (h j i).2.2⟩
    · intro h j i
      exact ⟨h.1 i, h.2.1 j, h.2.2 i j⟩
  simpa only [hcondition] using (drawCube_cutoff_eq columnDraw condition
    (fun n => drawCube rowDraw (fun m => phase m n) row) column)

/-- Paper: a:classical-prime-minor-leading. Summing the original
cutoff cube over its original column box is exactly summing the pure
cube over its full surviving intersection of vertex restrictions. -/
theorem sum_mixed_cutoff_eq_sum_window {B D rowOrder columnOrder : ℕ}
    (rowDraw : DrawSamples B rowOrder) (columnDraw : DrawSamples D columnOrder)
    (rows columns products : Set ℤ) (phase : ℤ → ℤ → ℂ) (row : ℤ) (length : ℕ) :
    (∑ n ∈ Finset.Ico length (2 * length),
      drawCube columnDraw (fun column =>
        drawCube rowDraw (fun m => productBoxCutoff rows columns products phase m column) row)
        (n : ℤ)) =
      ∑ n ∈ mixedNaturalColumns length (mixedProductWindow rows columns products row
          (cubeVertexShift rowDraw) (cubeVertexShift columnDraw)),
        drawCube columnDraw (fun column =>
          drawCube rowDraw (fun m => phase m column) row) (n : ℤ) := by
  classical
  simp_rw [mixed_drawCube_cutoff_eq]
  unfold mixedNaturalColumns
  rw [Finset.sum_filter]

/-- Paper: a:classical-prime-minor-leading. The actual expanded
product kernel, with all original and shifted cutoffs, obeys the computed
factorial-square geometric bound. No interval or linear-phase assumption
is supplied for the final cube: both facts are proved from its definition. -/
theorem actual_mixed_product_cube_geometric_bound {B D degree : ℕ}
    (hdegreePos : 1 ≤ degree) (rowDraw : DrawSamples B degree)
    (columnDraw : DrawSamples D (degree - 1))
    (polynomial : Polynomial ℝ) (hdegree : polynomial.natDegree ≤ degree)
    (rows columns products : Set ℤ) (hcolumns : Set.OrdConnected columns)
    (hproducts : Set.OrdConnected products) (row : ℤ) (length : ℕ) :
    ‖∑ n ∈ Finset.Ico length (2 * length),
      drawCube columnDraw (fun column : ℤ =>
        drawCube rowDraw (fun m : ℤ =>
          productBoxCutoff rows columns products
            (fun first second => e (polynomial.eval ((first : ℝ) * (second : ℝ)))) m column) row)
        (n : ℤ)‖ ≤
      linearMinorKernel (length : ℝ) (mixedProductSlope rowDraw columnDraw polynomial) := by
  rw [sum_mixed_cutoff_eq_sum_window]
  exact mixed_product_cube_geometric_bound hdegreePos rowDraw columnDraw polynomial hdegree
    rows columns products hcolumns hproducts row (cubeVertexShift rowDraw)
      (cubeVertexShift columnDraw) length

/-- Paper: a:classical-product-grid. Equal absolute slopes give the
same capped circle kernel, so no sign choice changes the final bound. -/
theorem linearMinorKernel_eq_of_abs_eq (height : ℝ) {first second : ℝ}
    (habsolute : |first| = |second|) :
    linearMinorKernel height first = linearMinorKernel height second := by
  rcases abs_eq_abs.mp habsolute with h | h
  · rw [h]
  · rw [h, linearMinorKernel_neg]

/-- Paper: a:classical-prime-minor-leading. All signs in the actual
mixed factorial-square slope disappear in its absolute value. -/
theorem mixedProductSlope_abs {B D degree : ℕ} (rowDraw : DrawSamples B degree)
    (columnDraw : DrawSamples D (degree - 1)) (polynomial : Polynomial ℝ) :
    |mixedProductSlope rowDraw columnDraw polynomial| =
      |(degree.factorial : ℝ) ^ 2 * polynomial.coeff degree *
        (∏ i : Fin degree, ((drawVector rowDraw i).natAbs : ℝ)) *
        ∏ j : Fin (degree - 1), ((drawVector columnDraw j).natAbs : ℝ)| := by
  simp only [mixedProductSlope, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, Finset.abs_prod, Nat.cast_natAbs, Int.cast_abs, abs_abs]

/-- Paper: a:classical-product-grid. The exact geometric endpoint
uses the nonnegative integer increment products required by divisor counting. -/
theorem mixedProductSlope_kernel {B D degree : ℕ} (rowDraw : DrawSamples B degree)
    (columnDraw : DrawSamples D (degree - 1)) (polynomial : Polynomial ℝ) (height : ℝ) :
    linearMinorKernel height (mixedProductSlope rowDraw columnDraw polynomial) =
      linearMinorKernel height ((degree.factorial : ℝ) ^ 2 * polynomial.coeff degree *
        (∏ i : Fin degree, ((drawVector rowDraw i).natAbs : ℝ)) *
        ∏ j : Fin (degree - 1), ((drawVector columnDraw j).natAbs : ℝ)) :=
  linearMinorKernel_eq_of_abs_eq height (mixedProductSlope_abs rowDraw columnDraw polynomial)

end
end GelfondSarnak.GRH
