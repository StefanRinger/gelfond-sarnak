module

public import GelfondSarnak.Targets.AffineSignPatterns
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-! # Explicit coordinate elimination on an actual affine hyperplane

The pivot coordinate is solved using its genuine nonzero coefficient.
Every remaining affine form is restricted by the resulting explicit
coefficient formula. The parametrization covers exactly the original
zero hyperplane, and the remaining coordinate count drops by one.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Targets

/-- The actual original coordinates other than the selected pivot. -/
abbrev AffineHyperplaneRest {ι : Type*} (pivot : ι) := { i : ι // i ≠ pivot }

/-- Restriction to the actual nonpivot coordinate family. -/
def affineHyperplaneRestrict {ι : Type*} (pivot : ι) (x : ι → ℝ) :
    AffineHyperplaneRest pivot → ℝ := fun index => x index.val

/-- Paper: b:cons-few-words, b:cor-digit-normality, b:cons-few-words. The original finite coordinate
sum splits exactly into its pivot and its actual remaining coordinates. -/
theorem sum_eq_pivot_add_affineHyperplaneRest {ι : Type*} [Fintype ι]
    (pivot : ι) (value : ι → ℝ) :
    (∑ index : ι, value index) = value pivot +
      ∑ index : AffineHyperplaneRest pivot, value index.val := by
  have hsum := Finset.sum_erase_add (Finset.univ : Finset ι) value (Finset.mem_univ pivot)
  rw [Finset.sum_subtype ((Finset.univ : Finset ι).erase pivot)
    (p := fun index : ι => index ≠ pivot) (by intro index; simp)] at hsum
  simpa only [add_comm] using hsum.symm

/-- Paper: b:cons-few-words, b:cor-digit-normality, b:cons-few-words. Removing an actual pivot
reduces the number of original real coordinates by exactly one. -/
theorem affineHyperplaneRest_card_add_one {ι : Type*} [Fintype ι] (pivot : ι) :
    Fintype.card (AffineHyperplaneRest pivot) + 1 = Fintype.card ι := by
  have hcard := Fintype.card_subtype_compl (fun index : ι => index = pivot)
  rw [Fintype.card_subtype_eq] at hcard
  have hpositive : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨pivot⟩
  have hcard' : Fintype.card (AffineHyperplaneRest pivot) = Fintype.card ι - 1 := by
    convert hcard
  omega

/-- Paper: b:cons-few-words, b:cor-digit-normality, b:cons-few-words. The actual remaining
coordinate type has strictly smaller dimension whenever a pivot is supplied. -/
theorem affineHyperplaneRest_card_lt {ι : Type*} [Fintype ι] (pivot : ι) :
    Fintype.card (AffineHyperplaneRest pivot) < Fintype.card ι := by
  have hcard := affineHyperplaneRest_card_add_one pivot
  omega

namespace RealAffineForm

/-- The explicit original point on a pivot hyperplane. The displayed
division is used only with a nonzero pivot coefficient in the geometric
conclusions below. Every other coordinate is unchanged. -/
def hyperplanePoint {ι : Type*} [Fintype ι] (hyperplane : RealAffineForm ι)
    (pivot : ι) (y : AffineHyperplaneRest pivot → ℝ) : ι → ℝ :=
  fun index => if hindex : index = pivot then
    -(hyperplane.constant + ∑ rest : AffineHyperplaneRest pivot,
      hyperplane.coefficient rest.val * y rest) / hyperplane.coefficient pivot
  else y ⟨index, hindex⟩

/-- Paper: b:cons-few-words, b:cor-digit-normality, b:cons-few-words. The actual pivot coordinate is
the explicit solution of the original affine equation. -/
theorem hyperplanePoint_pivot {ι : Type*} [Fintype ι]
    (hyperplane : RealAffineForm ι) (pivot : ι)
    (y : AffineHyperplaneRest pivot → ℝ) :
    hyperplane.hyperplanePoint pivot y pivot =
      -(hyperplane.constant + ∑ rest : AffineHyperplaneRest pivot,
        hyperplane.coefficient rest.val * y rest) / hyperplane.coefficient pivot := by
  unfold hyperplanePoint
  split_ifs with h
  · rfl
  · exact absurd rfl h

/-- Paper: b:cons-few-words, b:cor-digit-normality, b:cons-few-words. Every actual nonpivot
coordinate is preserved exactly by the original hyperplane parametrization. -/
theorem hyperplanePoint_rest {ι : Type*} [Fintype ι]
    (hyperplane : RealAffineForm ι) (pivot : ι)
    (y : AffineHyperplaneRest pivot → ℝ) (rest : AffineHyperplaneRest pivot) :
    hyperplane.hyperplanePoint pivot y rest.val = y rest := by
  simp only [hyperplanePoint, dif_neg rest.property]

/-- Paper: b:cons-few-words, b:cor-digit-normality, b:cons-few-words. Restricting the actual
parametrized point returns the complete supplied remaining coordinate vector. -/
theorem restrict_hyperplanePoint {ι : Type*} [Fintype ι]
    (hyperplane : RealAffineForm ι) (pivot : ι)
    (y : AffineHyperplaneRest pivot → ℝ) :
    affineHyperplaneRestrict pivot (hyperplane.hyperplanePoint pivot y) = y := by
  funext rest
  exact hyperplanePoint_rest hyperplane pivot y rest

/-- The actual affine form after eliminating the original pivot:
b' = b-a_p*b_H/a_Hp and a'_i = a_i-a_p*a_Hi/a_Hp. -/
def eliminateCoordinate {ι : Type*} (hyperplane : RealAffineForm ι)
    (pivot : ι) (form : RealAffineForm ι) : RealAffineForm (AffineHyperplaneRest pivot) where
  constant := form.constant - form.coefficient pivot * hyperplane.constant /
    hyperplane.coefficient pivot
  coefficient := fun rest => form.coefficient rest.val -
    form.coefficient pivot * hyperplane.coefficient rest.val / hyperplane.coefficient pivot

/-- Paper: b:cons-few-words, b:cor-digit-normality, b:cons-few-words. The eliminated coefficients
give exactly the original other form evaluated at the explicit parametrized point. This is an
algebraic identity, with no sign-pattern hypothesis. -/
theorem eval_eliminateCoordinate {ι : Type*} [Fintype ι]
    (hyperplane : RealAffineForm ι) (pivot : ι) (form : RealAffineForm ι)
    (y : AffineHyperplaneRest pivot → ℝ) :
    (hyperplane.eliminateCoordinate pivot form).eval y =
      form.eval (hyperplane.hyperplanePoint pivot y) := by
  have hsum : (∑ rest : AffineHyperplaneRest pivot,
      (form.coefficient rest.val - form.coefficient pivot *
        hyperplane.coefficient rest.val / hyperplane.coefficient pivot) * y rest) =
      (∑ rest : AffineHyperplaneRest pivot, form.coefficient rest.val * y rest) -
        (form.coefficient pivot / hyperplane.coefficient pivot) *
          ∑ rest : AffineHyperplaneRest pivot, hyperplane.coefficient rest.val * y rest := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro rest _hrest
    ring
  rw [eval, eval, sum_eq_pivot_add_affineHyperplaneRest pivot]
  simp only [eliminateCoordinate, hyperplanePoint_pivot, hyperplanePoint_rest]
  rw [hsum]
  ring

/-- Paper: b:cons-few-words, b:cor-digit-normality, b:cons-few-words. A genuinely nonzero original
pivot coefficient makes every parametrized point lie on the actual zero hyperplane. -/
theorem eval_hyperplanePoint {ι : Type*} [Fintype ι]
    (hyperplane : RealAffineForm ι) (pivot : ι)
    (hpivot : hyperplane.coefficient pivot ≠ 0)
    (y : AffineHyperplaneRest pivot → ℝ) :
    hyperplane.eval (hyperplane.hyperplanePoint pivot y) = 0 := by
  rw [eval, sum_eq_pivot_add_affineHyperplaneRest pivot]
  simp only [hyperplanePoint_pivot, hyperplanePoint_rest]
  field_simp [hpivot]
  <;> ring

/-- Paper: b:cons-few-words, b:cor-digit-normality, b:cons-few-words. Every actual point of the
original zero hyperplane is recovered from its literal remaining coordinates. -/
theorem hyperplanePoint_restrict {ι : Type*} [Fintype ι]
    (hyperplane : RealAffineForm ι) (pivot : ι)
    (hpivot : hyperplane.coefficient pivot ≠ 0) (x : ι → ℝ)
    (hx : hyperplane.eval x = 0) :
    hyperplane.hyperplanePoint pivot (affineHyperplaneRestrict pivot x) = x := by
  funext index
  by_cases hindex : index = pivot
  · subst index
    rw [hyperplanePoint_pivot]
    have hzero := hx
    rw [eval, sum_eq_pivot_add_affineHyperplaneRest pivot] at hzero
    simp only [affineHyperplaneRestrict]
    apply (div_eq_iff hpivot).mpr
    nlinarith [hzero]
  · simp only [hyperplanePoint, dif_neg hindex, affineHyperplaneRestrict]

/-- Paper: b:cons-few-words, b:cor-digit-normality, b:cons-few-words. The explicit parametrization
is surjective onto exactly the original zero hyperplane. -/
theorem exists_hyperplanePoint_iff {ι : Type*} [Fintype ι]
    (hyperplane : RealAffineForm ι) (pivot : ι)
    (hpivot : hyperplane.coefficient pivot ≠ 0) (x : ι → ℝ) :
    (∃ y : AffineHyperplaneRest pivot → ℝ, hyperplane.hyperplanePoint pivot y = x) ↔
      hyperplane.eval x = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    exact eval_hyperplanePoint hyperplane pivot hpivot y
  · intro hx
    exact ⟨affineHyperplaneRestrict pivot x,
      hyperplanePoint_restrict hyperplane pivot hpivot x hx⟩

/-- Paper: b:cons-few-words, b:cor-digit-normality, b:cons-few-words. The actual remaining
coordinate space is explicitly equivalent to the original zero hyperplane. -/
def hyperplaneEquiv {ι : Type*} [Fintype ι]
    (hyperplane : RealAffineForm ι) (pivot : ι)
    (hpivot : hyperplane.coefficient pivot ≠ 0) :
    (AffineHyperplaneRest pivot → ℝ) ≃ { x : ι → ℝ // hyperplane.eval x = 0 } where
  toFun := fun y => ⟨hyperplane.hyperplanePoint pivot y,
    eval_hyperplanePoint hyperplane pivot hpivot y⟩
  invFun := fun x => affineHyperplaneRestrict pivot x.val
  left_inv := restrict_hyperplanePoint hyperplane pivot
  right_inv := fun x => Subtype.ext
    (hyperplanePoint_restrict hyperplane pivot hpivot x.val x.property)

end RealAffineForm
end GelfondSarnak.Targets
