import GelfondSarnak.GRH.PolynomialSignedHistoryGrid

/-!
# Actual draw witnesses for the signed mixed cube

Each individual signed displacement is realized by two original digit
indices only to use the previously proved polynomial cube identities.
The average remains the signed-history average throughout; the witnesses
do not induce or replace its measure.
-/

set_option autoImplicit false

namespace GelfondSarnak.GRH

noncomputable section

open Classical
open scoped BigOperators ComplexConjugate

/-- Paper: a:classical-prime-minor-leading. Every actual signed
displacement strictly inside a box length is a difference of two indices
of that same box. This is a pointwise realization, not a measure change. -/
theorem exists_drawDifference_eq_signed_shift (width : ℕ) (hwidth : 0 < width)
    (shift : ℤ) (hshift : shift ∈ Finset.Ioo (-(width : ℤ)) (width : ℤ)) :
    ∃ pair : Fin width × Fin width, drawDifference pair = shift := by
  have hb := Finset.mem_Ioo.mp hshift
  by_cases hnonnegative : 0 ≤ shift
  · refine ⟨(⟨shift.toNat, by omega⟩, ⟨0, hwidth⟩), ?_⟩
    simp only [drawDifference, drawStep]
    omega
  · refine ⟨(⟨0, hwidth⟩, ⟨(-shift).toNat, by omega⟩), ?_⟩
    simp only [drawDifference, drawStep]
    omega

/-- Paper: a:classical-prime-minor-leading. An actual multiplicative
cube distributes over a product with a conjugate, at every order and
without any unit-modulus assumption. -/
theorem drawCube_mul_conj {width order : ℕ} (draw : DrawSamples width order)
    (first second : ℤ → ℂ) (point : ℤ) :
    drawCube draw (fun n => first n * conj (second n)) point =
      drawCube draw first point * conj (drawCube draw second point) := by
  induction order generalizing point with
  | zero => rfl
  | succ order ih =>
      change
        drawCube draw.1 (fun n => first n * conj (second n)) point *
          conj (drawCube draw.1 (fun n => first n * conj (second n))
            (point + drawDifference draw.2)) =
        (drawCube draw.1 first point * conj (drawCube draw.1 first
          (point + drawDifference draw.2))) *
          conj (drawCube draw.1 second point * conj (drawCube draw.1 second
            (point + drawDifference draw.2)))
      rw [ih draw.1 point, ih draw.1 (point + drawDifference draw.2)]
      simp only [map_mul, starRingEnd_self_apply]
      ring

/-- Paper: a:classical-prime-minor-leading. A row difference commutes
through the entire original column cube, including all zero cutoffs. -/
theorem row_difference_drawCube_interchange {width order : ℕ}
    (draw : DrawSamples width order) (kernel : ℤ → ℤ → ℂ)
    (shift row column : ℤ) :
    signedAxisDifference .row shift
        (fun m n => drawCube draw (fun y => kernel m y) n) row column =
      drawCube draw (fun n => signedAxisDifference .row shift kernel row n) column := by
  exact (drawCube_mul_conj draw (fun n => kernel row n)
    (fun n => kernel (row + shift) n) column).symm

/-- The exact number of row differences in a displacement history. -/
def signedRowCount : List SignedDifferenceAxis → ℕ
  | [] => 0
  | .row :: previous => signedRowCount previous + 1
  | .column :: previous => signedRowCount previous

/-- The exact number of column differences in a displacement history. -/
def signedColumnCount : List SignedDifferenceAxis → ℕ
  | [] => 0
  | .row :: previous => signedColumnCount previous
  | .column :: previous => signedColumnCount previous + 1

/-- Paper: a:classical-prime-minor-leading. The original signed
history has actual row and column draw witnesses with the same mixed
kernel and exactly the same absolute increment product. Its measure
is still the signed measure, never the independent-pair draw law. -/
theorem signed_history_draw_realization (context : SignedDifferenceContext)
    (hfull : ∀ axis, context.shifts axis =
      Finset.Ioo (-(context.width axis : ℤ)) (context.width axis : ℤ))
    (axes : List SignedDifferenceAxis) (history : SignedDifferenceHistory axes)
    (hhistory : history ∈ signedHistoryFinset context axes) :
    ∃ rowDraw : DrawSamples context.rows.card (signedRowCount axes),
      ∃ columnDraw : DrawSamples context.columns.card (signedColumnCount axes),
        (∀ (kernel : ℤ → ℤ → ℂ) (row column : ℤ),
          signedHistoryKernel axes history kernel row column =
            drawCube columnDraw (fun n =>
              drawCube rowDraw (fun m => kernel m n) row) column) ∧
        ((∏ i : Fin (signedRowCount axes), ((drawVector rowDraw i).natAbs : ℝ)) *
            ∏ j : Fin (signedColumnCount axes), ((drawVector columnDraw j).natAbs : ℝ)) =
          ∏ i : Fin axes.length, ((signedHistoryVector axes history i).natAbs : ℝ) := by
  induction axes with
  | nil =>
      refine ⟨PUnit.unit, PUnit.unit, ?_, ?_⟩
      · intro kernel row column
        rfl
      · change ((∏ i : Fin 0, ((Fin.elim0 i : ℤ).natAbs : ℝ)) *
          ∏ j : Fin 0, ((Fin.elim0 j : ℤ).natAbs : ℝ)) =
            ∏ i : Fin 0, ((Fin.elim0 i : ℤ).natAbs : ℝ)
        simp only [Fin.prod_univ_zero, one_mul]
  | cons axis previous ih =>
      rcases history with ⟨old, shift⟩
      obtain ⟨hold, hshift⟩ := Finset.mem_product.mp hhistory
      obtain ⟨rowDraw, columnDraw, hkernel, hproduct⟩ := ih old hold
      cases axis with
      | row =>
          have hshift' : shift ∈ Finset.Ioo (-(context.rows.card : ℤ)) (context.rows.card : ℤ) := by
            simpa only [hfull, SignedDifferenceContext.width] using hshift
          obtain ⟨pair, hpair⟩ := exists_drawDifference_eq_signed_shift
            context.rows.card context.rowPositive shift hshift'
          refine ⟨(rowDraw, pair), columnDraw, ?_, ?_⟩
          · intro kernel row column
            change signedAxisDifference .row shift (signedHistoryKernel previous old kernel)
              row column = _
            have heq : signedHistoryKernel previous old kernel =
                fun m n => drawCube columnDraw (fun y => drawCube rowDraw
                  (fun x => kernel x y) m) n := by
              funext m n
              exact hkernel kernel m n
            rw [heq, row_difference_drawCube_interchange]
            congr 1
            funext n
            change _ = multiplicativeDifference (drawCube rowDraw (fun m => kernel m n))
              (drawDifference pair) row
            rw [hpair]
            rfl
          · change
              ((∏ i : Fin (signedRowCount previous + 1),
                (((Fin.cons (drawDifference pair) (drawVector rowDraw) :
                  Fin (signedRowCount previous + 1) → ℤ) i).natAbs : ℝ)) *
                ∏ j : Fin (signedColumnCount previous), ((drawVector columnDraw j).natAbs : ℝ)) =
              ∏ i : Fin (previous.length + 1),
                (((Fin.cons shift (signedHistoryVector previous old) :
                  Fin (previous.length + 1) → ℤ) i).natAbs : ℝ)
            simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, hpair]
            rw [mul_assoc, hproduct]
      | column =>
          have hshift' : shift ∈ Finset.Ioo (-(context.columns.card : ℤ))
              (context.columns.card : ℤ) := by
            simpa only [hfull, SignedDifferenceContext.width] using hshift
          obtain ⟨pair, hpair⟩ := exists_drawDifference_eq_signed_shift
            context.columns.card context.columnPositive shift hshift'
          refine ⟨rowDraw, (columnDraw, pair), ?_, ?_⟩
          · intro kernel row column
            change signedHistoryKernel previous old kernel row column *
                conj (signedHistoryKernel previous old kernel row (column + shift)) =
              drawCube columnDraw (fun n => drawCube rowDraw (fun m => kernel m n) row) column *
                conj (drawCube columnDraw (fun n => drawCube rowDraw
                  (fun m => kernel m n) row) (column + drawDifference pair))
            rw [hkernel, hkernel, hpair]
          · change
              ((∏ i : Fin (signedRowCount previous), ((drawVector rowDraw i).natAbs : ℝ)) *
                ∏ j : Fin (signedColumnCount previous + 1),
                  (((Fin.cons (drawDifference pair) (drawVector columnDraw) :
                    Fin (signedColumnCount previous + 1) → ℤ) j).natAbs : ℝ)) =
              ∏ i : Fin (previous.length + 1),
                (((Fin.cons shift (signedHistoryVector previous old) :
                  Fin (previous.length + 1) → ℤ) i).natAbs : ℝ)
            simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, hpair]
            calc
              _ = ((shift.natAbs : ℝ) *
                  ((∏ i : Fin (signedRowCount previous), ((drawVector rowDraw i).natAbs : ℝ)) *
                    ∏ j : Fin (signedColumnCount previous), ((drawVector columnDraw j).natAbs : ℝ))) := by
                ring
              _ = _ := by rw [hproduct]

/-- Paper: a:classical-prime-minor-leading. Row counts add over
concatenated original schedules. -/
theorem signedRowCount_append (first second : List SignedDifferenceAxis) :
    signedRowCount (first ++ second) = signedRowCount first + signedRowCount second := by
  induction first with
  | nil => simp only [List.nil_append, signedRowCount, zero_add]
  | cons axis previous ih =>
      cases axis <;> simp only [List.cons_append, signedRowCount, ih] <;> omega

/-- Paper: a:classical-prime-minor-leading. Column counts add over
concatenated original schedules. -/
theorem signedColumnCount_append (first second : List SignedDifferenceAxis) :
    signedColumnCount (first ++ second) = signedColumnCount first + signedColumnCount second := by
  induction first with
  | nil => simp only [List.nil_append, signedColumnCount, zero_add]
  | cons axis axisPrevious ih =>
      cases axis <;> simp only [List.cons_append, signedColumnCount, ih] <;> omega

/-- Paper: a:classical-prime-minor-leading. A row-only schedule has
the exact stated row count and zero column count. -/
theorem signed_counts_replicate_row (count : ℕ) :
    signedRowCount (List.replicate count .row) = count ∧
      signedColumnCount (List.replicate count .row) = 0 := by
  induction count with
  | zero => simp only [List.replicate_zero, signedRowCount, signedColumnCount, and_self]
  | succ count ih =>
      simp only [List.replicate_succ, signedRowCount, signedColumnCount, ih.1, ih.2, and_self]

/-- Paper: a:classical-prime-minor-leading. A column-only schedule
has the exact stated column count and zero row count. -/
theorem signed_counts_replicate_column (count : ℕ) :
    signedRowCount (List.replicate count .column) = 0 ∧
      signedColumnCount (List.replicate count .column) = count := by
  induction count with
  | zero => simp only [List.replicate_zero, signedRowCount, signedColumnCount, and_self]
  | succ count ih =>
      simp only [List.replicate_succ, signedRowCount, signedColumnCount, ih.1, ih.2, and_self]

/-- Paper: a:classical-prime-minor-leading. The concrete continuation
has exactly `s` row differences and `s-1` column differences. -/
theorem higherTypeII_signed_counts (degree : ℕ) (hdegree : 2 ≤ degree) :
    signedRowCount (higherTypeIIExtensions degree ++ [.column, .row]) = degree ∧
      signedColumnCount (higherTypeIIExtensions degree ++ [.column, .row]) = degree - 1 := by
  simp only [higherTypeIIExtensions, signedRowCount_append, signedColumnCount_append,
    (signed_counts_replicate_row _).1, (signed_counts_replicate_row _).2,
    (signed_counts_replicate_column _).1, (signed_counts_replicate_column _).2,
    signedRowCount, signedColumnCount]
  omega

/-- Paper: a:classical-product-grid. The exact history normalization
is the product of the original row and column powers. -/
theorem signedHistoryWidthProduct_eq_counts (context : SignedDifferenceContext)
    (axes : List SignedDifferenceAxis) :
    signedHistoryWidthProduct context axes =
      context.rows.card ^ signedRowCount axes *
        context.columns.card ^ signedColumnCount axes := by
  induction axes with
  | nil => simp only [signedHistoryWidthProduct, signedRowCount, signedColumnCount,
      pow_zero, one_mul]
  | cons axis previous ih =>
      cases axis <;> simp only [signedHistoryWidthProduct, SignedDifferenceContext.width,
        signedRowCount, signedColumnCount, ih, pow_succ] <;> ring

/-- Paper: a:classical-product-grid. The zero-displacement union
retains exactly one reciprocal original width for every coordinate. -/
theorem signedHistory_reciprocal_widths (context : SignedDifferenceContext)
    (axes : List SignedDifferenceAxis) :
    (∑ i : Fin axes.length, (signedHistoryWidths context axes i : ℝ)⁻¹) =
      (signedRowCount axes : ℝ) / (context.rows.card : ℝ) +
        (signedColumnCount axes : ℝ) / (context.columns.card : ℝ) := by
  induction axes with
  | nil => simp only [List.length_nil, Fin.sum_univ_zero, signedRowCount,
      signedColumnCount, Nat.cast_zero, zero_div, zero_add]
  | cons axis previous ih =>
      cases axis <;>
        simp only [signedHistoryWidths, signedHistoryAxes, List.length_cons, Fin.sum_univ_succ,
          Fin.cons_zero, Fin.cons_succ, SignedDifferenceContext.width,
          signedRowCount, signedColumnCount, Nat.cast_add, Nat.cast_one] at ih ⊢ <;>
        rw [ih] <;> ring

/-- Paper: a:classical-product-grid. Pointwise bounds are needed
only on the actual finite history set, with its unchanged original mass. -/
theorem signedHistoryAverage_mono_on (context : SignedDifferenceContext)
    (axes : List SignedDifferenceAxis) (first second : SignedDifferenceHistory axes → ℝ)
    (hbound : ∀ history ∈ signedHistoryFinset context axes, first history ≤ second history) :
    signedHistoryAverage context axes first ≤ signedHistoryAverage context axes second := by
  rw [signedHistoryAverage_eq_sum, signedHistoryAverage_eq_sum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum hbound) (Nat.cast_nonneg _)

end

end GelfondSarnak.GRH
