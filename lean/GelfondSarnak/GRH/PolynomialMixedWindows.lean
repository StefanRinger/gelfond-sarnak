import GelfondSarnak.GRH.PolynomialMixedDifferences
import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Actual common product windows after mixed differencing

All row shifts, column shifts, box restrictions and product restrictions
remain in the definition. For a fixed row the surviving column set is
order connected. In particular no irregular coefficient support is
silently inserted into the later geometric sum.
-/

set_option autoImplicit false

namespace GelfondSarnak.GRH

/-- The actual intersection of all shifted box and product restrictions.
The index types may be any types, so finite polynomial cubes are included. -/
def mixedProductWindow {ι κ : Type*} (rows columns products : Set ℤ)
    (row : ℤ) (rowShifts : ι → ℤ) (columnShifts : κ → ℤ) : Set ℤ :=
  {column | (∀ i, row + rowShifts i ∈ rows) ∧
    (∀ j, column + columnShifts j ∈ columns) ∧
      ∀ i j, (row + rowShifts i) * (column + columnShifts j) ∈ products}

/-- Paper: a:classical-prime-minor-leading. For every fixed row, the
actual intersection of all shifted box and product cutoffs is an interval.
Positive and negative row multipliers are both handled explicitly. -/
theorem mixedProductWindow_ordConnected {ι κ : Type*}
    (rows columns products : Set ℤ) (hcolumns : Set.OrdConnected columns)
    (hproducts : Set.OrdConnected products) (row : ℤ)
    (rowShifts : ι → ℤ) (columnShifts : κ → ℤ) :
    Set.OrdConnected (mixedProductWindow rows columns products row rowShifts columnShifts) := by
  refine ⟨fun first hfirst last hlast column hcolumn => ?_⟩
  refine ⟨hfirst.1, ?_, ?_⟩
  · intro j
    exact hcolumns.out (hfirst.2.1 j) (hlast.2.1 j)
      ⟨add_le_add hcolumn.1 le_rfl, add_le_add hcolumn.2 le_rfl⟩
  · intro i j
    by_cases hrow : 0 ≤ row + rowShifts i
    · exact hproducts.out (hfirst.2.2 i j) (hlast.2.2 i j)
        ⟨mul_le_mul_of_nonneg_left (add_le_add hcolumn.1 le_rfl) hrow,
          mul_le_mul_of_nonneg_left (add_le_add hcolumn.2 le_rfl) hrow⟩
    · have hrow' : row + rowShifts i ≤ 0 := (lt_of_not_ge hrow).le
      exact hproducts.out (hlast.2.2 i j) (hfirst.2.2 i j)
        ⟨mul_le_mul_of_nonpos_left (add_le_add hcolumn.2 le_rfl) hrow',
          mul_le_mul_of_nonpos_left (add_le_add hcolumn.1 le_rfl) hrow'⟩

end GelfondSarnak.GRH
