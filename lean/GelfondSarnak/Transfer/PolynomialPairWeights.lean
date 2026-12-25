module

public import GelfondSarnak.Transfer.OriginalIntervalMass
public import GelfondSarnak.Transfer.PolynomialRows.ConstraintMeans

@[expose] public section

/-! # Exact original pair weights, their height, and their endpoint mass budget -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open PolynomialRows Parameters Filter Drawing

/-- Paper: b:sp-avoid, b:sp-trans. The actual original
constraint weight is nonnegative everywhere, and its height is the
original `N^G` bound even at centers later deleted as exceptional. -/
theorem polynomial_constraintWeight_bounds {κ : Type*} [Fintype κ]
    (order : κ → ℕ) (cutoff B denominator D M : ℕ)
    (hcutoff : 1 ≤ cutoff) (hB : cutoff + 10 ≤ B)
    (hcount : ∑ a, order a ≤ B)
    (hdenominator : 1 ≤ denominator) (hD : 1 ≤ D) (hM : 1 ≤ M)
    (horder : ∀ a, order a ≤ cutoff) (hMD : M ∣ D ^ 2)
    {N : ℝ} (hN : 1 ≤ N) (value : κ → ℝ)
    (target : ConstraintLabel order → ℝ) (u : ℤ) :
    let coordinates := constraintCoordinates order cutoff denominator D M
      hdenominator hD hM horder hMD
    let radius := constraintRadius order cutoff N
    0 ≤ coordinates.weight radius value target u ∧
      coordinates.weight radius value target u ≤ N ^ (weightG cutoff B : ℝ) := by
  dsimp only
  have hradius := constraintRadius_pos order cutoff (zero_lt_one.trans_le hN)
  have hb := productTentWeight_bounds (constraintRadius order cutoff N) hradius
    ((constraintCoordinates order cutoff denominator D M hdenominator hD hM horder hMD).coordinate
      value target u)
  refine ⟨hb.1, hb.2.trans ?_⟩
  exact inverseRadiusProduct_weight_bound hcutoff hB
    ((constraintLabel_card order).trans_le hcount) hN _
    (constraintRadius_lower order cutoff hN horder)

/-- Paper: b:sp-avoid, b:sp-adm, b:sp-trans. The same genuine
weight means used by row selection provide positive total mass and the
four-thirds mean bound needed for the real interval endpoint correction.
The threshold precedes all original values, targets and integer origins. -/
theorem eventually_polynomial_constraintWeight_mean_bounds {κ : Type*} [Fintype κ]
    (order : κ → ℕ) (cutoff B : ℕ) (hcutoff : 1 ≤ cutoff)
    (hB : cutoff + 10 ≤ B) (horderPos : ∀ a, 1 ≤ order a)
    (horder : ∀ a, order a ≤ cutoff) (hcount : ∑ a, order a ≤ B)
    {tau zeta : ℝ} (htau : 0 < tau) (hzeta : 0 < zeta)
    (hsmall : zeta ≤ tau / (1000 * B * weightF cutoff B)) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (denominator D M : ℕ) (hdenominator : 1 ≤ denominator)
        (hD : 1 ≤ D) (hM : 1 ≤ M) (hMD : M ∣ D ^ 2),
      (denominator : ℝ) ≤ (Y ^ zeta) ^ (rowOmega cutoff ^ 4) →
      (D : ℝ) ≤ (Y ^ zeta) ^ ((weightC cutoff : ℝ) + 1) →
      ∀ value : κ → ℝ,
      RowNonresonance value ((Y ^ zeta) ^ (weightF cutoff B : ℝ)) (Y ^ (-tau)) →
      ∀ (target : ConstraintLabel order → ℝ) (A : ℤ),
      let coordinates := constraintCoordinates order cutoff denominator D M
        hdenominator hD hM horder hMD
      let radius := constraintRadius order cutoff (Y ^ zeta)
      let weight := intervalWeight A ⌊Y ^ (2 * tau)⌋₊
        (coordinates.weight radius value target)
      1 / 2 ≤ weightMean weight ∧ weightMean weight ≤ 4 / 3 ∧
        0 < ∑ u, weight u := by
  have hG : (0 : ℝ) < weightG cutoff B := by
    exact_mod_cast (show 0 < weightG cutoff B from
      lt_of_lt_of_le Nat.zero_lt_one (weight_parameters_pos hcutoff hB).2.1)
  filter_upwards [eventually_floor_rpow_bounds (show 0 < 2 * tau by positivity),
    (tendsto_rpow_atTop hzeta).eventually
      (eventually_rpow_neg_le (show 0 < 10 * (weightG cutoff B : ℝ) by positivity)
        (by norm_num : (0 : ℝ) < 1 / 6)),
    eventually_paper_constraint_means order cutoff B hcutoff hB
      horderPos horder hcount htau hzeta hsmall] with Y hU herror hmeans
  intro denominator D M hdenominator hD hM hMD hdenominatorHeight hDheight value hvalue target A
  dsimp only
  have hm := (hmeans denominator D M hdenominator hD hM hMD hdenominatorHeight hDheight
    value hvalue target A).1
  have hthird : ‖intervalMean A ⌊Y ^ (2 * tau)⌋₊
      (fun u => ((constraintCoordinates order cutoff denominator D M hdenominator hD hM horder hMD).weight
        (constraintRadius order cutoff (Y ^ zeta)) value target u : ℂ)) - 1‖ ≤ 1 / 3 := by
    apply hm.trans
    linarith
  have hhalf := hthird.trans (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2)
  refine ⟨intervalWeight_mean_lower A _ _ hhalf, ?_, intervalWeight_mass_pos A hU.1 _ hhalf⟩
  exact (intervalWeight_mean_le_one_add A _ _ hthird).trans (by norm_num)

end GelfondSarnak.Transfer
