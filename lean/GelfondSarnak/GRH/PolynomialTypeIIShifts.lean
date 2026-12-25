import GelfondSarnak.GRH.PolynomialMixedCutoff

/-!
# Exact signed displacement grouping for the higher Type-II rectangles

Pairs and rectangles are reindexed by their actual integer differences.
Every original starting-point overlap is retained. The complete signed
shift boxes have normalized mass at most two, including the zero shift.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GelfondSarnak.GRH

noncomputable section

/-- The actual overlap of a finite integer set with its signed translate. -/
def shiftedOverlap (indices : Finset ℤ) (shift : ℤ) : Finset ℤ :=
  indices.filter (fun point => point + shift ∈ indices)

/-- Paper: a:classical-typeII-first. The exact pair fiber at one signed
displacement is the original set of admissible starting points. -/
theorem sum_pair_shift_fiber {β : Type*} [AddCommMonoid β]
    (indices : Finset ℤ) (shift : ℤ) (summand : ℤ → ℤ → β) :
    (∑ pair ∈ (indices.product indices).filter (fun pair => pair.2 - pair.1 = shift),
      summand pair.1 pair.2) =
      ∑ point ∈ shiftedOverlap indices shift, summand point (point + shift) := by
  apply Finset.sum_bij (fun pair _ => pair.1)
  · intro pair hpair
    obtain ⟨hp, hd⟩ := Finset.mem_filter.mp hpair
    obtain ⟨hfirst, hsecond⟩ := Finset.mem_product.mp hp
    exact Finset.mem_filter.mpr ⟨hfirst, by simpa only [show pair.1 + shift = pair.2 by omega] using hsecond⟩
  · intro first hfirst second hsecond heq
    have hfirstDiff := (Finset.mem_filter.mp hfirst).2
    have hsecondDiff := (Finset.mem_filter.mp hsecond).2
    exact Prod.ext heq (by omega)
  · intro point hpoint
    obtain ⟨hfirst, hsecond⟩ := Finset.mem_filter.mp hpoint
    refine ⟨(point, point + shift), ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hfirst, hsecond⟩, by simp⟩
  · intro pair hpair
    have hd := (Finset.mem_filter.mp hpair).2
    congr 1
    omega

/-- Paper: a:classical-typeII-first. Summing all pairs is exactly
summing all signed displacements and their retained overlap sets. -/
theorem sum_pairs_eq_sum_shifts {β : Type*} [AddCommMonoid β]
    (indices shifts : Finset ℤ)
    (hshifts : ∀ first ∈ indices, ∀ second ∈ indices, second - first ∈ shifts)
    (summand : ℤ → ℤ → β) :
    (∑ first ∈ indices, ∑ second ∈ indices, summand first second) =
      ∑ shift ∈ shifts, ∑ point ∈ shiftedOverlap indices shift,
        summand point (point + shift) := by
  calc
    _ = ∑ pair ∈ indices.product indices, summand pair.1 pair.2 := by
      exact (Finset.sum_product' indices indices summand).symm
    _ = ∑ shift ∈ shifts,
        ∑ pair ∈ (indices.product indices).filter (fun pair => pair.2 - pair.1 = shift),
          summand pair.1 pair.2 := by
      symm
      apply Finset.sum_fiberwise_of_maps_to
      intro pair hpair
      have hp := Finset.mem_product.mp hpair
      exact hshifts pair.1 hp.1 pair.2 hp.2
    _ = _ := by
      apply Finset.sum_congr rfl
      intro shift _
      exact sum_pair_shift_fiber indices shift summand

/-- Paper: a:classical-typeII-first. An actual integer interval of
length `length` has all its displacements strictly between `-length` and
`length`; no endpoint is dropped by the reindexing. -/
theorem interval_difference_mem_shift_box (start : ℤ) (length : ℕ)
    {first second : ℤ} (hfirst : first ∈ Finset.Ico start (start + (length : ℤ)))
    (hsecond : second ∈ Finset.Ico start (start + (length : ℤ))) :
    second - first ∈ Finset.Ioo (-(length : ℤ)) (length : ℤ) := by
  have hf := Finset.mem_Ico.mp hfirst
  have hs := Finset.mem_Ico.mp hsecond
  exact Finset.mem_Ioo.mpr ⟨by omega, by omega⟩

/-- Paper: a:classical-typeII-first. The complete finite pair sum on
an interval is exactly the signed-shift sum used in the paper. -/
theorem sum_interval_pairs_eq_sum_shifts {β : Type*} [AddCommMonoid β]
    (start : ℤ) (length : ℕ) (summand : ℤ → ℤ → β) :
    (∑ first ∈ Finset.Ico start (start + (length : ℤ)),
      ∑ second ∈ Finset.Ico start (start + (length : ℤ)), summand first second) =
      ∑ shift ∈ Finset.Ioo (-(length : ℤ)) (length : ℤ),
        ∑ point ∈ shiftedOverlap (Finset.Ico start (start + (length : ℤ))) shift,
          summand point (point + shift) :=
  sum_pairs_eq_sum_shifts _ _ (fun _ hf _ hs =>
    interval_difference_mem_shift_box start length hf hs) summand

/-- Paper: a:classical-typeII-second. The original four-index
rectangle sum is reindexed exactly by its row and column displacements.
The two overlap sets still contain all original box restrictions. -/
theorem sum_rectangles_eq_sum_shifts {β : Type*} [AddCommMonoid β]
    (rows columns rowShifts columnShifts : Finset ℤ)
    (hrows : ∀ first ∈ rows, ∀ second ∈ rows, second - first ∈ rowShifts)
    (hcolumns : ∀ first ∈ columns, ∀ second ∈ columns, second - first ∈ columnShifts)
    (summand : ℤ → ℤ → ℤ → ℤ → β) :
    (∑ first ∈ rows, ∑ second ∈ rows, ∑ left ∈ columns, ∑ right ∈ columns,
      summand first second left right) =
      ∑ rowShift ∈ rowShifts, ∑ columnShift ∈ columnShifts,
        ∑ row ∈ shiftedOverlap rows rowShift, ∑ column ∈ shiftedOverlap columns columnShift,
          summand row (row + rowShift) column (column + columnShift) := by
  rw [sum_pairs_eq_sum_shifts rows rowShifts hrows]
  apply Finset.sum_congr rfl
  intro rowShift _
  calc
    _ = ∑ row ∈ shiftedOverlap rows rowShift,
        ∑ columnShift ∈ columnShifts, ∑ column ∈ shiftedOverlap columns columnShift,
          summand row (row + rowShift) column (column + columnShift) := by
      apply Finset.sum_congr rfl
      intro row _
      exact sum_pairs_eq_sum_shifts columns columnShifts hcolumns (summand row (row + rowShift))
    _ = _ := Finset.sum_comm

/-- Paper: a:classical-typeII-second. Actual interval rectangles have
the exact two-displacement expansion, retaining both zero displacements. -/
theorem sum_interval_rectangles_eq_sum_shifts {β : Type*} [AddCommMonoid β]
    (rowStart columnStart : ℤ) (rowLength columnLength : ℕ)
    (summand : ℤ → ℤ → ℤ → ℤ → β) :
    (∑ first ∈ Finset.Ico rowStart (rowStart + (rowLength : ℤ)),
      ∑ second ∈ Finset.Ico rowStart (rowStart + (rowLength : ℤ)),
        ∑ left ∈ Finset.Ico columnStart (columnStart + (columnLength : ℤ)),
          ∑ right ∈ Finset.Ico columnStart (columnStart + (columnLength : ℤ)),
            summand first second left right) =
      ∑ rowShift ∈ Finset.Ioo (-(rowLength : ℤ)) (rowLength : ℤ),
        ∑ columnShift ∈ Finset.Ioo (-(columnLength : ℤ)) (columnLength : ℤ),
          ∑ row ∈ shiftedOverlap (Finset.Ico rowStart (rowStart + (rowLength : ℤ))) rowShift,
            ∑ column ∈ shiftedOverlap
                (Finset.Ico columnStart (columnStart + (columnLength : ℤ))) columnShift,
              summand row (row + rowShift) column (column + columnShift) :=
  sum_rectangles_eq_sum_shifts _ _ _ _
    (fun _ hf _ hs => interval_difference_mem_shift_box rowStart rowLength hf hs)
    (fun _ hf _ hs => interval_difference_mem_shift_box columnStart columnLength hf hs) summand

/-- Paper: a:classical-typeII-second. The entire signed shift box has
at most twice the original interval length, including length zero. -/
theorem signed_shift_box_card_le (length : ℕ) :
    (Finset.Ioo (-(length : ℤ)) (length : ℤ)).card ≤ 2 * length := by
  rw [Int.card_Ioo]
  omega

/-- Paper: a:classical-typeII-second. The paper's displacement averaging
has total mass at most two; it is not silently treated as a probability law. -/
theorem signed_shift_box_normalized_card_le_two (length : ℕ) (hlength : 0 < length) :
    ((Finset.Ioo (-(length : ℤ)) (length : ℤ)).card : ℝ) / (length : ℝ) ≤ 2 := by
  have hlengthReal : (0 : ℝ) < length := by exact_mod_cast hlength
  apply (div_le_iff₀ hlengthReal).mpr
  exact_mod_cast signed_shift_box_card_le length

end
end GelfondSarnak.GRH
