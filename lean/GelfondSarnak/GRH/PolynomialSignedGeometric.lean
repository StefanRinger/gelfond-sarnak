import GelfondSarnak.GRH.PolynomialSignedRealization

/-!
# Geometric evaluation of the actual higher Type-II histories

The signed norm iteration is connected to the genuine mixed polynomial
cube. All original and shifted product cutoffs remain in the kernel.
The measure used for the final divisor sum is exactly the signed measure
which occurred in Cauchy--Schwarz.
-/

set_option autoImplicit false

namespace GelfondSarnak.GRH

noncomputable section

open Classical
open scoped BigOperators

/-- The two original Type-II boxes `[M,2M)` and `[Y,2Y)`, viewed as
integer boxes with their original natural normalizations. -/
def higherTypeIIContext (rowLength columnLength : ℕ)
    (hrow : 0 < rowLength) (hcolumn : 0 < columnLength) : SignedDifferenceContext :=
  signedIntervalContext (rowLength : ℤ) (columnLength : ℤ) rowLength columnLength hrow hcolumn

/-- The original product phase, extended by zero outside both original
boxes and the original product interval. -/
def signedProductKernel (context : SignedDifferenceContext)
    (products : Set ℤ) (polynomial : Polynomial ℝ) : ℤ → ℤ → ℂ :=
  productBoxCutoff (context.rows : Set ℤ) (context.columns : Set ℤ) products
    (fun row column => e (polynomial.eval ((row : ℝ) * (column : ℝ))))

/-- Paper: a:classical-prime-minor-leading. The product-cutoff
kernel has exactly the zero extension used in the full signed iteration. -/
theorem signedProductKernel_supported (context : SignedDifferenceContext)
    (products : Set ℤ) (polynomial : Polynomial ℝ) :
    context.Supported (signedProductKernel context products polynomial) := by
  intro row column houtside
  unfold signedProductKernel productBoxCutoff
  split_ifs with hinside
  · rcases houtside with hr | hc
    · exact (hr hinside.1).elim
    · exact (hc hinside.2.1).elim
  · rfl

/-- Paper: a:classical-typeII-second. The original row normalization
of the natural Type-II box is its given length. -/
theorem higherTypeIIContext_rows_card (rowLength columnLength : ℕ)
    (hrow : 0 < rowLength) (hcolumn : 0 < columnLength) :
    (higherTypeIIContext rowLength columnLength hrow hcolumn).rows.card = rowLength :=
  signed_interval_card (rowLength : ℤ) rowLength

/-- Paper: a:classical-typeII-second. The original column
normalization of the natural Type-II box is its given length. -/
theorem higherTypeIIContext_columns_card (rowLength columnLength : ℕ)
    (hrow : 0 < rowLength) (hcolumn : 0 < columnLength) :
    (higherTypeIIContext rowLength columnLength hrow hcolumn).columns.card = columnLength :=
  signed_interval_card (columnLength : ℤ) columnLength

/-- Paper: a:classical-prime-minor-leading. The integer and natural
versions of the original Type-II box give exactly the same finite sum. -/
theorem sum_integer_natural_box {β : Type*} [AddCommMonoid β] (length : ℕ) (value : ℤ → β) :
    (∑ point ∈ Finset.Ico (length : ℤ) ((length : ℤ) + (length : ℤ)), value point) =
      ∑ point ∈ Finset.Ico length (2 * length), value (point : ℤ) := by
  symm
  apply Finset.sum_bij (fun (point : ℕ) _ => (point : ℤ))
  · intro point hpoint
    have hp := Finset.mem_Ico.mp hpoint
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · intro first _ second _ heq
    exact_mod_cast heq
  · intro point hpoint
    have hp := Finset.mem_Ico.mp hpoint
    refine ⟨point.toNat, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro point _
    rfl

/-- Paper: a:classical-prime-minor-leading. Every actual full signed
history has the geometric final bound with its own original increment
product. The pure linear phase and the support interval are proved by
the previously established mixed-cube lemmas. -/
theorem higher_typeII_history_geometric (rowLength columnLength degree : ℕ)
    (hrow : 0 < rowLength) (hcolumn : 0 < columnLength) (hdegree : 2 ≤ degree)
    (products : Set ℤ) (hproducts : Set.OrdConnected products)
    (polynomial : Polynomial ℝ) (hpolynomial : polynomial.natDegree ≤ degree)
    (history : SignedDifferenceHistory (higherTypeIIExtensions degree ++ [.column, .row]))
    (hhistory : history ∈ signedHistoryFinset
      (higherTypeIIContext rowLength columnLength hrow hcolumn)
      (higherTypeIIExtensions degree ++ [.column, .row])) :
    let context := higherTypeIIContext rowLength columnLength hrow hcolumn
    let axes := higherTypeIIExtensions degree ++ [.column, .row]
    ‖signedRectangleMean context (signedHistoryKernel axes history
        (signedProductKernel context products polynomial))‖ ≤
      linearMinorKernel (columnLength : ℝ)
        ((degree.factorial : ℝ) ^ 2 * polynomial.coeff degree *
          ∏ i : Fin axes.length, ((signedHistoryVector axes history i).natAbs : ℝ)) /
        (columnLength : ℝ) := by
  let context := higherTypeIIContext rowLength columnLength hrow hcolumn
  let axes := higherTypeIIExtensions degree ++ [.column, .row]
  have hfull : ∀ axis, context.shifts axis =
      Finset.Ioo (-(context.width axis : ℤ)) (context.width axis : ℤ) :=
    signedIntervalContext_full_shifts (rowLength : ℤ) (columnLength : ℤ)
      rowLength columnLength hrow hcolumn
  have hexists := signed_history_draw_realization context hfull axes history hhistory
  have hcounts := higherTypeII_signed_counts degree hdegree
  change signedRowCount axes = degree ∧ signedColumnCount axes = degree - 1 at hcounts
  rw [hcounts.1, hcounts.2] at hexists
  obtain ⟨rowDraw, columnDraw, hkernel, hproduct⟩ := hexists
  have hcolumns : Set.OrdConnected (context.columns : Set ℤ) := by
    change Set.OrdConnected
      ((Finset.Ico (columnLength : ℤ) ((columnLength : ℤ) + (columnLength : ℤ)) : Finset ℤ) : Set ℤ)
    simpa using (Set.ordConnected_Ico : Set.OrdConnected
      (Set.Ico (columnLength : ℤ) ((columnLength : ℤ) + (columnLength : ℤ))))
  let bound := linearMinorKernel (columnLength : ℝ)
    ((degree.factorial : ℝ) ^ 2 * polynomial.coeff degree *
      ∏ i : Fin axes.length, ((signedHistoryVector axes history i).natAbs : ℝ))
  have hslope :
      (degree.factorial : ℝ) ^ 2 * polynomial.coeff degree *
        (∏ i : Fin degree, ((drawVector rowDraw i).natAbs : ℝ)) *
          (∏ j : Fin (degree - 1), ((drawVector columnDraw j).natAbs : ℝ)) =
      (degree.factorial : ℝ) ^ 2 * polynomial.coeff degree *
        ∏ i : Fin axes.length, ((signedHistoryVector axes history i).natAbs : ℝ) := by
    rw [mul_assoc, hproduct]
  have hrowBound (row : ℤ) :
      ‖∑ column ∈ context.columns, signedHistoryKernel axes history
          (signedProductKernel context products polynomial) row column‖ ≤ bound := by
    change ‖∑ column ∈ Finset.Ico (columnLength : ℤ)
        ((columnLength : ℤ) + (columnLength : ℤ)),
        signedHistoryKernel axes history (signedProductKernel context products polynomial)
          row column‖ ≤ bound
    rw [sum_integer_natural_box]
    simp_rw [hkernel]
    have h := actual_mixed_product_cube_geometric_bound (by omega : 1 ≤ degree)
      rowDraw columnDraw polynomial hpolynomial
      (context.rows : Set ℤ) (context.columns : Set ℤ) products hcolumns hproducts row columnLength
    rw [mixedProductSlope_kernel, hslope] at h
    exact h
  have hsum :
      ‖∑ row ∈ context.rows, ∑ column ∈ context.columns,
          signedHistoryKernel axes history (signedProductKernel context products polynomial)
            row column‖ ≤ (rowLength : ℝ) * bound := by
    calc
      _ ≤ ∑ row ∈ context.rows,
          ‖∑ column ∈ context.columns, signedHistoryKernel axes history
            (signedProductKernel context products polynomial) row column‖ := norm_sum_le _ _
      _ ≤ ∑ _row ∈ context.rows, bound := Finset.sum_le_sum (fun row _ => hrowBound row)
      _ = _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, context, higherTypeIIContext_rows_card]
  have hr : (0 : ℝ) < rowLength := by exact_mod_cast hrow
  have hc : (0 : ℝ) < columnLength := by exact_mod_cast hcolumn
  change ‖signedRectangleMean context _‖ ≤ bound / (columnLength : ℝ)
  rw [norm_signedRectangleMean, higherTypeIIContext_rows_card, higherTypeIIContext_columns_card]
  calc
    _ ≤ ((rowLength : ℝ) * (columnLength : ℝ))⁻¹ * ((rowLength : ℝ) * bound) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by field_simp [hr.ne', hc.ne'] <;> ring

/-- Paper: a:classical-prime-minor-leading. The complete concrete
history has precisely the printed `2s-1` displacement coordinates. -/
theorem higherTypeII_history_length (degree : ℕ) (hdegree : 2 ≤ degree) :
    (higherTypeIIExtensions degree ++ [SignedDifferenceAxis.column, SignedDifferenceAxis.row]).length = 2 * degree - 1 := by
  rw [List.length_append, higherTypeIIExtensions_length degree hdegree]
  simp only [List.length_cons, List.length_nil]
  omega

/-- Paper: a:classical-product-grid. The concrete Type-II history
normalization is exactly `M^s Y^(s-1)`. -/
theorem higherTypeII_history_product (rowLength columnLength degree : ℕ)
    (hrow : 0 < rowLength) (hcolumn : 0 < columnLength) (hdegree : 2 ≤ degree) :
    let context := higherTypeIIContext rowLength columnLength hrow hcolumn
    let axes := higherTypeIIExtensions degree ++ [.column, .row]
    (∏ i : Fin axes.length, signedHistoryWidths context axes i) =
      rowLength ^ degree * columnLength ^ (degree - 1) := by
  dsimp only
  rw [← signedHistoryWidthProduct_eq_prod, signedHistoryWidthProduct_eq_counts,
    (higherTypeII_signed_counts degree hdegree).1,
    (higherTypeII_signed_counts degree hdegree).2,
    higherTypeIIContext_rows_card, higherTypeIIContext_columns_card]

/-- Paper: a:classical-product-grid. The complete Type-II
zero-displacement cost is the actual `s/M + (s-1)/Y` union bound. -/
theorem higherTypeII_history_zero_cost (rowLength columnLength degree : ℕ)
    (hrow : 0 < rowLength) (hcolumn : 0 < columnLength) (hdegree : 2 ≤ degree) :
    let context := higherTypeIIContext rowLength columnLength hrow hcolumn
    let axes := higherTypeIIExtensions degree ++ [.column, .row]
    (∑ i : Fin axes.length, (signedHistoryWidths context axes i : ℝ)⁻¹) =
      (degree : ℝ) / (rowLength : ℝ) + ((degree - 1 : ℕ) : ℝ) / (columnLength : ℝ) := by
  dsimp only
  rw [signedHistory_reciprocal_widths,
    (higherTypeII_signed_counts degree hdegree).1,
    (higherTypeII_signed_counts degree hdegree).2,
    higherTypeIIContext_rows_card, higherTypeIIContext_columns_card]

/-- Paper: a:classical-prime-minor-leading. The full actual
Type-II norm iteration, geometric endpoint, signed zero-fiber count and
positive product count combine before any exponent optimization. -/
theorem higher_typeII_signed_divisor_bound (rowLength columnLength degree : ℕ)
    (hrow : 0 < rowLength) (hcolumn : 0 < columnLength) (hdegree : 2 ≤ degree)
    (products : Set ℤ) (hproducts : Set.OrdConnected products)
    (polynomial : Polynomial ℝ) (hpolynomial : polynomial.natDegree ≤ degree)
    (rowWeight columnWeight : ℤ → ℂ)
    (hrowWeight : ∀ row ∈ (higherTypeIIContext rowLength columnLength hrow hcolumn).rows,
      ‖rowWeight row‖ ≤ 1)
    (henergy : 0 < ∑ column ∈ (higherTypeIIContext rowLength columnLength hrow hcolumn).columns,
      ‖columnWeight column‖ ^ 2) :
    let context := higherTypeIIContext rowLength columnLength hrow hcolumn
    let range := rowLength ^ degree * columnLength ^ (degree - 1)
    signedBilinearNorm context (signedProductKernel context products polynomial)
        rowWeight columnWeight ^ (2 ^ (2 * degree - 1)) ≤
      signedExtensionConstant 2 (2 * degree - 3) *
        ((2 : ℝ) ^ (2 * degree - 2) *
            ((degree : ℝ) / (rowLength : ℝ) + ((degree - 1 : ℕ) : ℝ) / (columnLength : ℝ)) +
          (2 : ℝ) ^ (2 * degree - 1) *
            ((∑ product ∈ Finset.Icc 1 range,
                (Arithmetic.divisorCount (2 * degree - 1) product : ℝ) *
                  linearMinorKernel (columnLength : ℝ)
                    ((degree.factorial : ℝ) ^ 2 * polynomial.coeff degree * (product : ℝ))) /
              ((range : ℝ) * (columnLength : ℝ)))) := by
  let context := higherTypeIIContext rowLength columnLength hrow hcolumn
  let axes := higherTypeIIExtensions degree ++ [.column, .row]
  let alpha := (degree.factorial : ℝ) ^ 2 * polynomial.coeff degree
  let range := rowLength ^ degree * columnLength ^ (degree - 1)
  have hc : (0 : ℝ) < columnLength := by exact_mod_cast hcolumn
  have hfull : ∀ axis, context.shifts axis =
      Finset.Ioo (-(context.width axis : ℤ)) (context.width axis : ℤ) :=
    signedIntervalContext_full_shifts (rowLength : ℤ) (columnLength : ℤ)
      rowLength columnLength hrow hcolumn
  have hiteration := higher_typeII_signed_iteration context degree hdegree
    (signedProductKernel context products polynomial)
    (signedProductKernel_supported context products polynomial)
    rowWeight columnWeight hrowWeight henergy
  have hgeometric := signedHistoryAverage_mono_on context axes _ _ (fun history hhistory =>
    higher_typeII_history_geometric rowLength columnLength degree hrow hcolumn hdegree
      products hproducts polynomial hpolynomial history hhistory)
  have hgeometric' :
      signedHistoryAverage context axes (fun history =>
        ‖signedRectangleMean context (signedHistoryKernel axes history
          (signedProductKernel context products polynomial))‖) ≤
      (columnLength : ℝ)⁻¹ * signedHistoryAverage context axes (fun history =>
        linearMinorKernel (columnLength : ℝ)
          (alpha * ∏ i : Fin axes.length, ((signedHistoryVector axes history i).natAbs : ℝ))) := by
    simpa only [div_eq_mul_inv, mul_comm _ (columnLength : ℝ)⁻¹,
      signedHistoryAverage_mul, alpha] using hgeometric
  have hgrid := signed_history_kernel_sum_normalized context hfull axes
    (columnLength : ℝ) alpha hc.le
  have hprod : (∏ i : Fin axes.length, signedHistoryWidths context axes i) = range :=
    higherTypeII_history_product rowLength columnLength degree hrow hcolumn hdegree
  have hzero : (∑ i : Fin axes.length, (signedHistoryWidths context axes i : ℝ)⁻¹) =
      (degree : ℝ) / (rowLength : ℝ) + ((degree - 1 : ℕ) : ℝ) / (columnLength : ℝ) :=
    higherTypeII_history_zero_cost rowLength columnLength degree hrow hcolumn hdegree
  have hlength : axes.length = 2 * degree - 1 := higherTypeII_history_length degree hdegree
  have hgridBound :
      signedHistoryAverage context axes (fun history =>
        linearMinorKernel (columnLength : ℝ)
          (alpha * ∏ i : Fin axes.length, ((signedHistoryVector axes history i).natAbs : ℝ))) ≤
      (2 : ℝ) ^ (2 * degree - 2) * (columnLength : ℝ) *
          ((degree : ℝ) / (rowLength : ℝ) + ((degree - 1 : ℕ) : ℝ) / (columnLength : ℝ)) +
        (2 : ℝ) ^ (2 * degree - 1) *
          ((∑ product ∈ Finset.Icc 1 range,
            (Arithmetic.divisorCount (2 * degree - 1) product : ℝ) *
              linearMinorKernel (columnLength : ℝ) (alpha * (product : ℝ))) / (range : ℝ)) := by
    convert hgrid using 1
    rw [hprod, hzero, hlength]
    simp only [show 2 * degree - 1 - 1 = 2 * degree - 2 by omega]
  have hconst := (signedExtensionConstant_pos 2 (2 * degree - 3)).le
  apply hiteration.trans
  apply mul_le_mul_of_nonneg_left _ hconst
  calc
    _ ≤ (columnLength : ℝ)⁻¹ * signedHistoryAverage context axes (fun history =>
        linearMinorKernel (columnLength : ℝ)
          (alpha * ∏ i : Fin axes.length, ((signedHistoryVector axes history i).natAbs : ℝ))) := hgeometric'
    _ ≤ (columnLength : ℝ)⁻¹ *
        ((2 : ℝ) ^ (2 * degree - 2) * (columnLength : ℝ) *
          ((degree : ℝ) / (rowLength : ℝ) + ((degree - 1 : ℕ) : ℝ) / (columnLength : ℝ)) +
        (2 : ℝ) ^ (2 * degree - 1) *
          ((∑ product ∈ Finset.Icc 1 range,
            (Arithmetic.divisorCount (2 * degree - 1) product : ℝ) *
              linearMinorKernel (columnLength : ℝ) (alpha * (product : ℝ))) / (range : ℝ))) :=
      mul_le_mul_of_nonneg_left hgridBound (by positivity)
    _ = _ := by
      dsimp only [alpha, range]
      rw [mul_add]
      congr 1
      · field_simp [hc.ne'] <;> ring
      · simp only [div_eq_mul_inv, mul_inv_rev]
        ring

end

end GelfondSarnak.GRH
