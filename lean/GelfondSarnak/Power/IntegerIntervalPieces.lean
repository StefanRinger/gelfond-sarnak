import GelfondSarnak.Differencing.Interval
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Set.OrdConnected

/-! # Exact signed integer pieces with an explicit final endpoint

A nonempty finite order-connected integer set is its actual closed minimum-to-maximum interval. Its
sum is the half-open interval sum ending before the maximum, plus that last original point. The
associated real interval therefore never extends to an unchecked successor of the maximum.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Set
open scoped BigOperators

namespace GelfondSarnak.PowerTransfer

/-- The exact natural length between two ordered signed integer endpoints. -/
theorem integer_span_toNat_end (first last : ℤ) (horder : first ≤ last) :
    first + ((last - first).toNat : ℤ) = last := by
  rw [Int.toNat_of_nonneg (sub_nonneg.mpr horder)]
  ring

/-- The same endpoint identity on the real domain of a derivative chain. -/
theorem integer_span_toNat_real_end (first last : ℤ) (horder : first ≤ last) :
    (first : ℝ) + ((last - first).toNat : ℝ) = (last : ℝ) := by
  exact_mod_cast integer_span_toNat_end first last horder

/-- Paper: b:sp-analytic. The original half-open integer interval
is exactly the image of its natural offset range, including empty intervals. -/
theorem integer_Ico_eq_image_range (first last : ℤ) (horder : first ≤ last) :
    Finset.Ico first last =
      (Finset.range (last - first).toNat).image (fun n : ℕ => first + (n : ℤ)) := by
  classical
  have hspan : ((last - first).toNat : ℤ) = last - first :=
    Int.toNat_of_nonneg (sub_nonneg.mpr horder)
  ext n
  constructor
  · intro hn
    obtain ⟨hnlow, hnhigh⟩ := Finset.mem_Ico.mp hn
    have hoffset : ((n - first).toNat : ℤ) = n - first :=
      Int.toNat_of_nonneg (sub_nonneg.mpr hnlow)
    apply Finset.mem_image.mpr
    refine ⟨(n - first).toNat, Finset.mem_range.mpr ?_, ?_⟩
    · omega
    · omega
  · intro hn
    obtain ⟨offset, hoffset, rfl⟩ := Finset.mem_image.mp hn
    have hoffsetBound : (offset : ℤ) < ((last - first).toNat : ℤ) := by
      exact_mod_cast Finset.mem_range.mp hoffset
    have hoffsetNonnegative : (0 : ℤ) ≤ offset := Int.natCast_nonneg offset
    apply Finset.mem_Ico.mpr
    omega

/-- Paper: b:sp-analytic. The actual signed integer half-open sum is precisely the
`intervalSum`, with the original start. -/
theorem integer_Ico_sum_eq_intervalSum (first last : ℤ) (horder : first ≤ last)
    (value : ℤ → ℂ) :
    (∑ n ∈ Finset.Ico first last, value n) =
      intervalSum first (last - first).toNat value := by
  rw [integer_Ico_eq_image_range first last horder]
  unfold intervalSum
  apply Finset.sum_image
  intro n _ m _ heq
  have hcast : (n : ℤ) = m := add_left_cancel heq
  exact_mod_cast hcast

/-- Paper: b:sp-analytic. The closed integer interval retains its
last actual point separately, so the preceding continuous domain ends at
`last` and never requires a bound at `last + 1`. -/
theorem integer_Icc_sum_eq_intervalSum_add_last (first last : ℤ)
    (horder : first ≤ last) (value : ℤ → ℂ) :
    (∑ n ∈ Finset.Icc first last, value n) =
      intervalSum first (last - first).toNat value + value last := by
  have hset : Finset.Icc first last = insert last (Finset.Ico first last) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hset, Finset.sum_insert (by simp)]
  rw [integer_Ico_sum_eq_intervalSum first last horder]
  exact add_comm _ _

/-- Paper: b:sp-analytic. A nonempty genuine integer interval
piece equals its true minimum-to-maximum closed interval. -/
theorem int_finset_eq_Icc_extrema (sample : Finset ℤ)
    (hconnected : Set.OrdConnected (sample : Set ℤ)) (hnonempty : sample.Nonempty) :
    sample = Finset.Icc (sample.min' hnonempty) (sample.max' hnonempty) := by
  apply Finset.Subset.antisymm
  · intro n hn
    exact Finset.mem_Icc.mpr
      ⟨Finset.min'_le sample n hn, Finset.le_max' sample n hn⟩
  · intro n hn
    exact hconnected.out (Finset.min'_mem sample hnonempty)
      (Finset.max'_mem sample hnonempty) (Finset.mem_Icc.mp hn)

/-- Paper: b:sp-analytic. The actual sum on any nonempty finite
integer interval piece has exactly one explicit final endpoint. -/
theorem int_finset_sum_eq_intervalSum_add_last (sample : Finset ℤ)
    (hconnected : Set.OrdConnected (sample : Set ℤ)) (hnonempty : sample.Nonempty)
    (value : ℤ → ℂ) :
    (∑ n ∈ sample, value n) =
      intervalSum (sample.min' hnonempty)
        (sample.max' hnonempty - sample.min' hnonempty).toNat value +
          value (sample.max' hnonempty) := by
  calc
    _ = ∑ n ∈ Finset.Icc (sample.min' hnonempty) (sample.max' hnonempty), value n :=
      congrArg (fun points : Finset ℤ => ∑ n ∈ points, value n)
        (int_finset_eq_Icc_extrema sample hconnected hnonempty)
    _ = _ := integer_Icc_sum_eq_intervalSum_add_last _ _
      (Finset.min'_le sample _ (Finset.max'_mem sample hnonempty)) value

/-- Paper: b:sp-analytic. The original `intervalSum A L` has exactly the signed integer
sample set `Ico A (A+L)`. -/
theorem integer_original_sum_eq_intervalSum (A : ℤ) (L : ℕ) (value : ℤ → ℂ) :
    (∑ n ∈ Finset.Ico A (A + (L : ℤ)), value n) = intervalSum A L value := by
  simpa only [add_sub_cancel_left, Int.toNat_natCast] using
    integer_Ico_sum_eq_intervalSum A (A + (L : ℤ)) (by omega) value

/-- The original signed integer sample interval is order-connected. -/
theorem integer_original_ordConnected (A : ℤ) (L : ℕ) :
    Set.OrdConnected ((Finset.Ico A (A + (L : ℤ)) : Finset ℤ) : Set ℤ) := by
  simpa only [Finset.coe_Ico] using
    (Set.ordConnected_Ico : Set.OrdConnected (Set.Ico A (A + (L : ℤ))))

end GelfondSarnak.PowerTransfer
