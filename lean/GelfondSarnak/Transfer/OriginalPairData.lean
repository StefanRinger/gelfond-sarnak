module

public import GelfondSarnak.Transfer.PolynomialRows.Slopes.OriginalMass
public import GelfondSarnak.Targets.Local

@[expose] public section

/-! # The original weighted center/draw pairs as literal local theorem data -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Targets PolynomialRows

/-- Enumerating the original center and drawing coordinates changes no atom. -/
def originalPairEnumeration (K U : ℕ) : Fin (Fintype.card (Fin K × Fin U)) ≃ Fin K × Fin U :=
  (Fintype.equivFin (Fin K × Fin U)).symm

/-- The literal original mass outer(n) times W(n,u)/U, with the original
polynomial datum at the same pair. Zero-mass atoms are retained. -/
def originalPairData {shape : LocalShape} {K U : ℕ}
    (outer : Fin K → ℝ) (houter : ∀ n, 0 ≤ outer n)
    (weight : Fin K → Fin U → ℝ) (hweight : ∀ n u, 0 ≤ weight n u)
    (datum : Fin K → Fin U → LocalDatum shape) : LocalData shape (Fintype.card (Fin K × Fin U)) where
  mass i := outer (originalPairEnumeration K U i).1 *
    weight (originalPairEnumeration K U i).1 (originalPairEnumeration K U i).2 / U
  mass_nonneg i := div_nonneg (mul_nonneg (houter _) (hweight _ _)) (Nat.cast_nonneg _)
  datum i := datum (originalPairEnumeration K U i).1 (originalPairEnumeration K U i).2

/-- Paper: b:sp-avoid, b:sp-trans. The total original local
data mass is exactly the outer mass times the unchanged weight mean. -/
theorem originalPairData_mass {shape : LocalShape} {K U : ℕ}
    (outer : Fin K → ℝ) (houter : ∀ n, 0 ≤ outer n)
    (weight : Fin K → Fin U → ℝ) (hweight : ∀ n u, 0 ≤ weight n u)
    (datum : Fin K → Fin U → LocalDatum shape) :
    (∑ i, (originalPairData outer houter weight hweight datum).mass i) =
      ∑ n, outer n * Drawing.weightMean (weight n) := by
  rw [Fintype.sum_equiv (originalPairEnumeration K U)
    (fun i => (originalPairData outer houter weight hweight datum).mass i)
    (fun p => outer p.1 * weight p.1 p.2 / U) (by intro i; rfl), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro n _
  simp only [Drawing.weightMean, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro u _
  ring

/-- Paper: b:sp-avoid, b:sp-trans. The true original
near-one constraint means give the required local mass budget. -/
theorem originalPairData_mass_le {shape : LocalShape} {K U : ℕ}
    (outer : Fin K → ℝ) (houter : ∀ n, 0 ≤ outer n)
    (weight : Fin K → Fin U → ℝ) (hweight : ∀ n u, 0 ≤ weight n u)
    (datum : Fin K → Fin U → LocalDatum shape) {budget : ℝ}
    (hbudget : (∑ n, outer n) ≤ budget) (hmean : ∀ n, Drawing.weightMean (weight n) ≤ 2) :
    (∑ i, (originalPairData outer houter weight hweight datum).mass i) ≤ 2 * budget := by
  rw [originalPairData_mass]
  calc
    _ ≤ ∑ n, outer n * 2 := Finset.sum_le_sum (fun n _ => mul_le_mul_of_nonneg_left (hmean n) (houter n))
    _ = 2 * ∑ n, outer n := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbudget (by norm_num)

/-- The original common bad event on the same center, drawing and outer
sample, transported only by finite enumeration. -/
def originalPairEvent {K U : ℕ} (N : ℝ)
    (event : Fin K → Fin U → Fin (localOuterLength N) → Prop) :
    Finset (Fin (Fintype.card (Fin K × Fin U)) × Fin (localOuterLength N)) :=
  Finset.univ.filter (fun p => event (originalPairEnumeration K U p.1).1
    (originalPairEnumeration K U p.1).2 p.2)

/-- Paper: b:sp-marg, b:sp-mix, b:sp-trans. The local exceptional
mass is exactly the paper's original weighted center/draw mass and
original uniform x mean, before restricting to good pairs. -/
theorem originalPairData_event_mass {shape : LocalShape} {K U : ℕ}
    (outer : Fin K → ℝ) (houter : ∀ n, 0 ≤ outer n)
    (weight : Fin K → Fin U → ℝ) (hweight : ∀ n u, 0 ≤ weight n u)
    (datum : Fin K → Fin U → LocalDatum shape) (N : ℝ)
    (event : Fin K → Fin U → Fin (localOuterLength N) → Prop) :
    localEventMass (originalPairData outer houter weight hweight datum) N (originalPairEvent N event) =
      ∑ n, outer n * ((∑ u, weight n u *
        ((∑ x : Fin (localOuterLength N), if event n u x then (1 : ℝ) else 0) / localOuterLength N)) / U) := by
  unfold localEventMass
  simp only [originalPairEvent, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Fintype.sum_equiv (originalPairEnumeration K U)
    (fun i => (originalPairData outer houter weight hweight datum).mass i *
      ((∑ x : Fin (localOuterLength N), if event (originalPairEnumeration K U i).1
        (originalPairEnumeration K U i).2 x then (1 : ℝ) else 0) / localOuterLength N))
    (fun p => (outer p.1 * weight p.1 p.2 / U) *
      ((∑ x : Fin (localOuterLength N), if event p.1 p.2 x then (1 : ℝ) else 0) / localOuterLength N))
    (by intro i; rfl), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro n _
  simp only [Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  ring_nf
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Paper: b:sp-marg, b:sp-mix, b:sp-trans. Actual probability
failure bounds for every original center give the exact local bad-mass
bound, with only the proved factor two from the original weight means. -/
theorem originalPairData_event_bound {shape : LocalShape} {K U : ℕ}
    (outer : Fin K → ℝ) (houter : ∀ n, 0 ≤ outer n)
    (weight : Fin K → Fin U → ℝ) (hweight : ∀ n u, 0 ≤ weight n u)
    (datum : Fin K → Fin U → LocalDatum shape) (N : ℝ)
    (hU : 0 < U) (hZ : 0 < localOuterLength N)
    (hsum : ∀ n, 0 < ∑ u, weight n u)
    (hmean : ∀ n, Drawing.weightMean (weight n) ≤ 2)
    (law : Fin K → FiniteLaw (Fin U))
    (hlaw : ∀ n u, (law n).weight u = weight n u / ∑ j, weight n j)
    (event : Fin K → Fin U → Fin (localOuterLength N) → Prop)
    {error budget : ℝ} (herror : 0 ≤ error) (hbudget : (∑ n, outer n) ≤ budget)
    (hfailure : letI : Nonempty (Fin (localOuterLength N)) := ⟨⟨0,hZ⟩⟩
      ∀ n, ((law n).prod (FiniteLaw.uniform (Fin (localOuterLength N)))).real
        (fun p => if event n p.1 p.2 then 1 else 0) ≤ error) :
    localEventMass (originalPairData outer houter weight hweight datum) N (originalPairEvent N event) ≤
      2 * budget * error := by
  letI : Nonempty (Fin (localOuterLength N)) := ⟨⟨0,hZ⟩⟩
  rw [originalPairData_event_mass]
  have h := original_weighted_fiber_event_bound hU outer houter weight hweight hsum hmean law hlaw
    (FiniteLaw.uniform (Fin (localOuterLength N))) (fun n p => event n p.1 p.2) herror hbudget hfailure
  simpa only [FiniteLaw.uniform_real, Fintype.card_fin, div_eq_mul_inv, mul_comm] using h

/-- Paper: b:sp-trans. The complete local contraction quantity
is exactly the original weighted center/draw sum; its allowed amplitude
remains independent of both local inner sample variables. -/
theorem originalPairData_contraction {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) (weights : LocalWeights shape) {K U : ℕ}
    (outer : Fin K → ℝ) (houter : ∀ n, 0 ≤ outer n)
    (weight : Fin K → Fin U → ℝ) (hweight : ∀ n u, 0 ≤ weight n u)
    (datum : Fin K → Fin U → LocalDatum shape) (amplitude : Fin K → Fin U → ℂ) :
    localContractionQuantity fixed epsilon N weights (originalPairData outer houter weight hweight datum)
      (fun i => amplitude (originalPairEnumeration K U i).1 (originalPairEnumeration K U i).2) =
      ∑ n, outer n * ((∑ u, weight n u *
        ‖amplitude n u * localInnerMean fixed epsilon N weights (datum n u)‖) / U) := by
  unfold localContractionQuantity
  rw [Fintype.sum_equiv (originalPairEnumeration K U)
    (fun i => (originalPairData outer houter weight hweight datum).mass i *
      ‖amplitude (originalPairEnumeration K U i).1 (originalPairEnumeration K U i).2 *
        localInnerMean fixed epsilon N weights ((originalPairData outer houter weight hweight datum).datum i)‖)
    (fun p => (outer p.1 * weight p.1 p.2 / U) *
      ‖amplitude p.1 p.2 * localInnerMean fixed epsilon N weights (datum p.1 p.2)‖)
    (by intro i; rfl), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro n _
  simp only [Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  ring

end GelfondSarnak.Transfer
