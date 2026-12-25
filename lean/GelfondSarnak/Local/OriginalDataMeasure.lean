module

public import GelfondSarnak.Targets.Local
public import GelfondSarnak.Probability.FiniteMeasure
public import GelfondSarnak.Local.FiniteArcMarginals

@[expose] public section

/-! # The literal finite data and outer-sample measure of the local window theorem -/

set_option autoImplicit false
noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators

namespace GelfondSarnak.Local
open Targets Probability

/-- The data mass times the original uniform outer sample, with no
normalization by total data mass and no conditioning on a good event. -/
def originalLocalMeasure {shape : LocalShape} {count : ℕ}
    (data : LocalData shape count) (N : ℝ) : Measure (Fin count × Fin (localOuterLength N)) :=
  finiteWeightMeasure (fun p => data.mass p.1 / (localOuterLength N : ℝ))

instance originalLocalMeasure_finite {shape : LocalShape} {count : ℕ}
    (data : LocalData shape count) (N : ℝ) : IsFiniteMeasure (originalLocalMeasure data N) :=
  finiteWeightMeasure_finite _

/-- Paper: original data measures in b:local-window.
The measure integral is exactly the original data sum and uniform outer mean. -/
theorem originalLocalMeasure_integral {shape : LocalShape} {count : ℕ}
    (data : LocalData shape count) (N : ℝ)
    (f : Fin count × Fin (localOuterLength N) → ℝ) :
    (∫ p, f p ∂originalLocalMeasure data N) =
      ∑ i, data.mass i * ((∑ x : Fin (localOuterLength N), f (i, x)) / localOuterLength N) := by
  rw [originalLocalMeasure, finiteWeightMeasure_integral
    (fun p : Fin count × Fin (localOuterLength N) => data.mass p.1 / (localOuterLength N : ℝ))
    (fun p => div_nonneg (data.mass_nonneg p.1) (Nat.cast_nonneg _)),
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Paper: original data measures in b:local-window.
At every nonempty outer scale the total original mass is unchanged. -/
theorem originalLocalMeasure_mass {shape : LocalShape} {count : ℕ}
    (data : LocalData shape count) (N : ℝ) (hL : 0 < localOuterLength N) :
    (originalLocalMeasure data N).real univ = ∑ i, data.mass i := by
  have hLr : (localOuterLength N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hL)
  have h := originalLocalMeasure_integral data N (fun _ => 1)
  simpa only [integral_const, smul_eq_mul, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_self hLr] using h

/-- Paper: b:sp-marg, b:sp-mix. The finite exceptional mass is its original measure. -/
theorem originalLocalMeasure_event {shape : LocalShape} {count : ℕ}
    (data : LocalData shape count) (N : ℝ)
    (event : Finset (Fin count × Fin (localOuterLength N))) :
    (originalLocalMeasure data N).real (event : Set _) = localEventMass data N event := by
  have h := originalLocalMeasure_integral data N ((event : Set _).indicator (fun _ => 1))
  rw [integral_indicator (Set.toFinite _).measurableSet, setIntegral_const] at h
  simpa only [localEventMass, Set.indicator_apply, Finset.mem_coe, smul_eq_mul, mul_one] using h

/-- The literal original offset before any tree substitution. -/
def originalOffset {shape : LocalShape} {fixed : LocalFixed shape} {epsilon N : ℝ}
    (grid : LocalGrid fixed epsilon N) {count : ℕ} (data : LocalData shape count)
    (label : LocalLabel shape) (p : Fin count × Fin (localOuterLength N)) : ℝ :=
  (((data.datum p.1).polynomial label).eval (p.2.val : ℝ) -
    ((data.datum p.1).polynomial fixed.reference).eval (p.2.val : ℝ)) / grid.targetModulus

/-- Paper: b:sp-base. The offset mass is the marginal of the same original data measure used
by the local slope tests. -/
theorem originalLocalMeasure_offset {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) {count : ℕ}
    (data : LocalData shape count) (label : LocalLabel shape) (I : CircleArc) :
    (originalLocalMeasure data N).real {p | I.contains (originalOffset grid data label p)} =
      localOffsetMass grid data label I := by
  have h := originalLocalMeasure_integral data N
    ({p | I.contains (originalOffset grid data label p)}.indicator (fun _ => 1))
  rw [integral_indicator (Set.toFinite _).measurableSet, setIntegral_const] at h
  simpa only [localOffsetMass, originalOffset, Set.indicator_apply, Set.mem_setOf_eq, smul_eq_mul, mul_one] using h

/-- Paper: b:sp-base. Restricting to any good event preserves the
original upper marginal bound and never requires renormalization. -/
theorem originalLocalMeasure_offset_restrict {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) {count : ℕ}
    (data : LocalData shape count) (htests : LocalOffsetTests grid data)
    (label : LocalLabel shape) (hlabel : label ∈ fixed.retained) (hne : label ≠ fixed.reference)
    (E : Set (Fin count × Fin (localOuterLength N))) (I : CircleArc) :
    (originalLocalMeasure data N).real (E ∩ {p | I.contains (originalOffset grid data label p)}) ≤
      fixed.offsetBound * (I.length + ((localRadix fixed epsilon N : ℝ) ^ 3)⁻¹) := by
  apply (measureReal_mono inter_subset_right).trans
  rw [originalLocalMeasure_offset]
  exact htests label hlabel hne I

end GelfondSarnak.Local
