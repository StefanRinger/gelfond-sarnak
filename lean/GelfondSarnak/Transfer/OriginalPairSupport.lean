module

public import GelfondSarnak.Transfer.OriginalPairHypotheses

@[expose] public section

/-! # Original bad centers may have zero outer mass without changing any law -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Targets PolynomialRows

/-- Paper: b:sp-trans. The exact mean bound and original outer
mass budget can be combined before choosing numerical constants. This
retains the endpoint correction for a real ambient scale. -/
theorem originalPairData_mass_le_constant {shape : LocalShape} {K U : ℕ}
    (outer : Fin K → ℝ) (houter : ∀ n, 0 ≤ outer n)
    (weight : Fin K → Fin U → ℝ) (hweight : ∀ n u, 0 ≤ weight n u)
    (datum : Fin K → Fin U → LocalDatum shape) {budget meanBound : ℝ}
    (hbound : 0 ≤ meanBound) (hbudget : (∑ n, outer n) ≤ budget)
    (hmean : ∀ n, 0 < outer n → Drawing.weightMean (weight n) ≤ meanBound) :
    (∑ i, (originalPairData outer houter weight hweight datum).mass i) ≤ meanBound * budget := by
  rw [originalPairData_mass]
  calc
    _ ≤ ∑ n, outer n * meanBound := by
      apply Finset.sum_le_sum
      intro n _
      by_cases hn : 0 < outer n
      · exact mul_le_mul_of_nonneg_left (hmean n hn) (houter n)
      · have hz : outer n = 0 := le_antisymm (le_of_not_gt hn) (houter n)
        simp only [hz, zero_mul, le_refl]
    _ = meanBound * ∑ n, outer n := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbudget hbound

/-- Paper: b:sp-trans. Only centers with positive original
outer mass need the genuine mean bound. In particular, deleting the
original bad centers does not require controlling their weight means. -/
theorem originalPairData_mass_le_on_support {shape : LocalShape} {K U : ℕ}
    (outer : Fin K → ℝ) (houter : ∀ n, 0 ≤ outer n)
    (weight : Fin K → Fin U → ℝ) (hweight : ∀ n u, 0 ≤ weight n u)
    (datum : Fin K → Fin U → LocalDatum shape) {budget : ℝ}
    (hbudget : (∑ n, outer n) ≤ budget)
    (hmean : ∀ n, 0 < outer n → Drawing.weightMean (weight n) ≤ 2) :
    (∑ i, (originalPairData outer houter weight hweight datum).mass i) ≤ 2 * budget := by
  rw [originalPairData_mass]
  calc
    _ ≤ ∑ n, outer n * 2 := by
      apply Finset.sum_le_sum
      intro n _
      by_cases hn : 0 < outer n
      · exact mul_le_mul_of_nonneg_left (hmean n hn) (houter n)
      · have hz : outer n = 0 := le_antisymm (le_of_not_gt hn) (houter n)
        simp only [hz, zero_mul, le_refl]
    _ = 2 * ∑ n, outer n := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbudget (by norm_num)

/-- Paper: b:sp-marg, b:sp-mix, b:sp-trans. The original bad
centers carry zero outer mass; all probability and normalization inputs
are needed only at positive centers. Their original weights are never
renormalized by the success event. -/
theorem originalPairData_event_bound_on_support {shape : LocalShape} {K U : ℕ}
    (outer : Fin K → ℝ) (houter : ∀ n, 0 ≤ outer n)
    (weight : Fin K → Fin U → ℝ) (hweight : ∀ n u, 0 ≤ weight n u)
    (datum : Fin K → Fin U → LocalDatum shape) (N : ℝ)
    (hU : 0 < U) (hZ : 0 < localOuterLength N)
    (hsum : ∀ n, 0 < outer n → 0 < ∑ u, weight n u)
    (hmean : ∀ n, 0 < outer n → Drawing.weightMean (weight n) ≤ 2)
    (law : Fin K → FiniteLaw (Fin U))
    (hlaw : ∀ n, 0 < outer n → ∀ u, (law n).weight u = weight n u / ∑ j, weight n j)
    (event : Fin K → Fin U → Fin (localOuterLength N) → Prop)
    {error budget : ℝ} (herror : 0 ≤ error) (hbudget : (∑ n, outer n) ≤ budget)
    (hfailure : letI : Nonempty (Fin (localOuterLength N)) := ⟨⟨0,hZ⟩⟩
      ∀ n, 0 < outer n → ((law n).prod (FiniteLaw.uniform (Fin (localOuterLength N)))).real
        (fun p => if event n p.1 p.2 then 1 else 0) ≤ error) :
    localEventMass (originalPairData outer houter weight hweight datum) N (originalPairEvent N event) ≤
      2 * budget * error := by
  letI : Nonempty (Fin (localOuterLength N)) := ⟨⟨0,hZ⟩⟩
  rw [originalPairData_event_mass]
  calc
    _ ≤ ∑ n, outer n * (2 * error) := by
      apply Finset.sum_le_sum
      intro n _
      by_cases hn : 0 < outer n
      · apply mul_le_mul_of_nonneg_left _ (houter n)
        have h := original_weighted_event_bound hU (weight n) (hweight n) (hsum n hn) (hmean n hn)
          (law n) (hlaw n hn) (FiniteLaw.uniform (Fin (localOuterLength N)))
          (fun p => event n p.1 p.2) herror (hfailure n hn)
        simpa only [FiniteLaw.uniform_real, Fintype.card_fin, div_eq_mul_inv, mul_comm] using h
      · have hz : outer n = 0 := le_antisymm (le_of_not_gt hn) (houter n)
        simp only [hz, zero_mul, le_refl]
    _ = (∑ n, outer n) * (2 * error) := (Finset.sum_mul ..).symm
    _ ≤ budget * (2 * error) := mul_le_mul_of_nonneg_right hbudget (by positivity)
    _ = _ := by ring

/-- Paper: b:sp-marg, b:sp-mix, b:sp-trans. The actual probability
exception bound for every original center supplies the unchanged local
slope tests. The original constraint means contribute the proved factor
two, and all lower labels and heights use one common original event. -/
theorem originalPairData_slope_tests_on_support {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) {K U : ℕ}
    (outer : Fin K → ℝ) (houter : ∀ n, 0 ≤ outer n)
    (weight : Fin K → Fin U → ℝ) (hweight : ∀ n u, 0 ≤ weight n u)
    (datum : Fin K → Fin U → LocalDatum shape)
    (slope : Fin K → Fin U → Fin (localOuterLength N) → LocalLabel shape → ℝ)
    (hU : 0 < U) (hZ : 0 < localOuterLength N)
    (hsum : ∀ n, 0 < outer n → 0 < ∑ u, weight n u)
    (hmean : ∀ n, 0 < outer n → Drawing.weightMean (weight n) ≤ 2)
    (law : Fin K → FiniteLaw (Fin U))
    (hlaw : ∀ n, 0 < outer n → ∀ u, (law n).weight u = weight n u / ∑ j, weight n j)
    (event : Fin K → Fin U → Fin (localOuterLength N) → Prop)
    {errorConstant budget : ℝ} (herror : 0 ≤ errorConstant)
    (hbudget : (∑ n, outer n) ≤ budget)
    (hconstant : 2 * budget * errorConstant ≤ fixed.badBound)
    (hfailure : letI : Nonempty (Fin (localOuterLength N)) := ⟨⟨0,hZ⟩⟩
      ∀ n, 0 < outer n → ((law n).prod (FiniteLaw.uniform (Fin (localOuterLength N)))).real
        (fun p => if event n p.1 p.2 then 1 else 0) ≤
          errorConstant / (localRadix fixed epsilon N : ℝ))
    (hgood : ∀ n u, 0 < outer n → 0 < weight n u →
      ∀ x : Fin (localOuterLength N), ¬ event n u x →
      OriginalLowerTests (fun label : LocalLabel shape => grid.lowerHeight label.2.1)
        (LocalNear grid) (localRadix fixed epsilon N) (slope n u x)
        (fun label height => (localBaseRadix fixed epsilon N label.2.1 : ℝ) ^ height)
        fixed.reference grid.targetModulus) :
    LocalSlopeTests grid (originalPairData outer houter weight hweight datum)
      (originalPairSlopes N slope) := by
  apply localSlopeTests_of_original_event grid _ _ (originalPairEvent N event)
  · calc
      _ ≤ 2 * budget * (errorConstant / (localRadix fixed epsilon N : ℝ)) :=
        originalPairData_event_bound_on_support outer houter weight hweight datum N hU hZ hsum hmean law hlaw
          event (div_nonneg herror (Nat.cast_nonneg _)) hbudget hfailure
      _ = (2 * budget * errorConstant) / (localRadix fixed epsilon N : ℝ) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hconstant (Nat.cast_nonneg _)
  · intro i hi x hx
    have hp := originalPairData_positive outer houter weight hweight datum hU i hi
    have hx' : ¬ event (originalPairEnumeration K U i).1 (originalPairEnumeration K U i).2 x := by
      simpa only [originalPairEvent, Finset.mem_filter, Finset.mem_univ, true_and] using hx
    exact hgood _ _ hp.1 hp.2 x hx'

/-- Paper: b:sp-trans. The concrete original pair measure, root
tests, affine identity and common lower-test event give all hypotheses
of A. For the actual singleton retained family the offset tests are
proved empty, so no additional offset law is assumed. -/
theorem originalPairData_hypotheses_on_support {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    (hretained : fixed.retained = {fixed.reference}) {K U : ℕ}
    (outer : Fin K → ℝ) (houter : ∀ n, 0 ≤ outer n)
    (weight : Fin K → Fin U → ℝ) (hweight : ∀ n u, 0 ≤ weight n u)
    (datum : Fin K → Fin U → LocalDatum shape)
    (slope : Fin K → Fin U → Fin (localOuterLength N) → LocalLabel shape → ℝ)
    (hU : 0 < U) {budget : ℝ} (hbudget : (∑ n, outer n) ≤ budget)
    (hmean : ∀ n, 0 < outer n → Drawing.weightMean (weight n) ≤ 2)
    (hmass : 2 * budget ≤ fixed.massBound)
    (hroot : ∀ n u, 0 < outer n → 0 < weight n u →
      ((datum n u).returnModulus : ℝ) ≤ Real.rpow N (19 / 25 : ℝ) ∧
        LocalRootTests grid (datum n u))
    (haffine : LocalAffineForm grid (originalPairData outer houter weight hweight datum)
      (originalPairSlopes N slope))
    (hslope : LocalSlopeTests grid (originalPairData outer houter weight hweight datum)
      (originalPairSlopes N slope)) :
    LocalHypotheses grid (originalPairData outer houter weight hweight datum) := by
  refine ⟨(originalPairData_mass_le_on_support outer houter weight hweight datum hbudget hmean).trans hmass,
    ?_, ⟨originalPairSlopes N slope, haffine, hslope⟩,
    singleton_retained_offset_tests grid hretained _⟩
  intro i hi
  have hp := originalPairData_positive outer houter weight hweight datum hU i hi
  exact hroot _ _ hp.1 hp.2

end GelfondSarnak.Transfer
