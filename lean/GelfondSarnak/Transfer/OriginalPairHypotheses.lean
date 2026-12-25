module

public import GelfondSarnak.Transfer.OriginalPairData
public import GelfondSarnak.Transfer.PolynomialDataMeasure
public import GelfondSarnak.Transfer.PolynomialRows.Slopes.LocalTests

@[expose] public section

/-! # The original weighted pairs satisfy the exact local hypotheses -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Targets PolynomialRows

/-- The original slopes transported only by finite enumeration. -/
def originalPairSlopes {shape : LocalShape} {K U : ℕ} (N : ℝ)
    (slope : Fin K → Fin U → Fin (localOuterLength N) → LocalLabel shape → ℝ) :
    LocalSlopes shape (Fintype.card (Fin K × Fin U)) N :=
  fun i x => slope (originalPairEnumeration K U i).1 (originalPairEnumeration K U i).2 x

/-- Paper: b:sp-trans. Positive original data mass forces both
original nonnegative factors to be positive; no atom is removed or
renormalized to obtain this support statement. -/
theorem originalPairData_positive {shape : LocalShape} {K U : ℕ}
    (outer : Fin K → ℝ) (houter : ∀ n, 0 ≤ outer n)
    (weight : Fin K → Fin U → ℝ) (hweight : ∀ n u, 0 ≤ weight n u)
    (datum : Fin K → Fin U → LocalDatum shape) (hU : 0 < U)
    (i : Fin (Fintype.card (Fin K × Fin U)))
    (hi : 0 < (originalPairData outer houter weight hweight datum).mass i) :
    0 < outer (originalPairEnumeration K U i).1 ∧
      0 < weight (originalPairEnumeration K U i).1 (originalPairEnumeration K U i).2 := by
  have hUreal : (0 : ℝ) < U := by exact_mod_cast hU
  have hp : 0 < outer (originalPairEnumeration K U i).1 *
      weight (originalPairEnumeration K U i).1 (originalPairEnumeration K U i).2 := by
    have h := (lt_div_iff₀ hUreal).mp hi
    simpa only [zero_mul] using h
  constructor
  · nlinarith [houter (originalPairEnumeration K U i).1,
      hweight (originalPairEnumeration K U i).1 (originalPairEnumeration K U i).2]
  · nlinarith [houter (originalPairEnumeration K U i).1,
      hweight (originalPairEnumeration K U i).1 (originalPairEnumeration K U i).2]

/-- Paper: b:sp-marg, b:sp-mix, b:sp-trans. The actual probability
exception bound for every original center supplies the unchanged local
slope tests. The original constraint means contribute the proved factor
two, and all lower labels and heights use one common original event. -/
theorem originalPairData_slope_tests {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) {K U : ℕ}
    (outer : Fin K → ℝ) (houter : ∀ n, 0 ≤ outer n)
    (weight : Fin K → Fin U → ℝ) (hweight : ∀ n u, 0 ≤ weight n u)
    (datum : Fin K → Fin U → LocalDatum shape)
    (slope : Fin K → Fin U → Fin (localOuterLength N) → LocalLabel shape → ℝ)
    (hU : 0 < U) (hZ : 0 < localOuterLength N)
    (hsum : ∀ n, 0 < ∑ u, weight n u)
    (hmean : ∀ n, Drawing.weightMean (weight n) ≤ 2)
    (law : Fin K → FiniteLaw (Fin U))
    (hlaw : ∀ n u, (law n).weight u = weight n u / ∑ j, weight n j)
    (event : Fin K → Fin U → Fin (localOuterLength N) → Prop)
    {errorConstant budget : ℝ} (herror : 0 ≤ errorConstant)
    (hbudget : (∑ n, outer n) ≤ budget)
    (hconstant : 2 * budget * errorConstant ≤ fixed.badBound)
    (hfailure : letI : Nonempty (Fin (localOuterLength N)) := ⟨⟨0,hZ⟩⟩
      ∀ n, ((law n).prod (FiniteLaw.uniform (Fin (localOuterLength N)))).real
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
        originalPairData_event_bound outer houter weight hweight datum N hU hZ hsum hmean law hlaw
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
theorem originalPairData_hypotheses {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    (hretained : fixed.retained = {fixed.reference}) {K U : ℕ}
    (outer : Fin K → ℝ) (houter : ∀ n, 0 ≤ outer n)
    (weight : Fin K → Fin U → ℝ) (hweight : ∀ n u, 0 ≤ weight n u)
    (datum : Fin K → Fin U → LocalDatum shape)
    (slope : Fin K → Fin U → Fin (localOuterLength N) → LocalLabel shape → ℝ)
    (hU : 0 < U) {budget : ℝ} (hbudget : (∑ n, outer n) ≤ budget)
    (hmean : ∀ n, Drawing.weightMean (weight n) ≤ 2)
    (hmass : 2 * budget ≤ fixed.massBound)
    (hroot : ∀ n u, 0 < outer n → 0 < weight n u →
      ((datum n u).returnModulus : ℝ) ≤ Real.rpow N (19 / 25 : ℝ) ∧
        LocalRootTests grid (datum n u))
    (haffine : LocalAffineForm grid (originalPairData outer houter weight hweight datum)
      (originalPairSlopes N slope))
    (hslope : LocalSlopeTests grid (originalPairData outer houter weight hweight datum)
      (originalPairSlopes N slope)) :
    LocalHypotheses grid (originalPairData outer houter weight hweight datum) := by
  refine ⟨(originalPairData_mass_le outer houter weight hweight datum hbudget hmean).trans hmass,
    ?_, ⟨originalPairSlopes N slope, haffine, hslope⟩,
    singleton_retained_offset_tests grid hretained _⟩
  intro i hi
  have hp := originalPairData_positive outer houter weight hweight datum hU i hi
  exact hroot _ _ hp.1 hp.2

end GelfondSarnak.Transfer
