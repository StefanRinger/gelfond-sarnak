module

public import GelfondSarnak.Transfer.WeightBudget
public import GelfondSarnak.Transfer.WeightMass

@[expose] public section

/-! The exact common-weight mean statements with all numerical budgets discharged. -/
set_option autoImplicit false
namespace GelfondSarnak.Transfer
noncomputable section
open Filter Parameters

/-- Paper: b:sp-small, b:sp-adm.
At every original admissible row tuple the actual tent weight has mean
`1 + O(N^(-10 G₀))`, with the explicit constant two. The threshold is chosen
before the row values, targets, radii, multipliers and interval origin. -/
theorem eventually_row_weight_mean {ι κ : Type*} [Fintype ι] [Fintype κ]
    {r B : ℕ} (hr : 1 ≤ r) (hB : r + 10 ≤ B) (hcard : Fintype.card ι ≤ B) :
    ∀ᶠ N : ℝ in atTop, ∀ R : ℝ, N ^ (weightK r B : ℝ) ≤ R →
      ∀ L : ℕ, R ^ 2 / 2 ≤ (L : ℝ) →
      ∀ data : RowCoordinates ι κ, (∀ i, data.order i ≤ r) →
        (∀ i, (data.multiplier i : ℝ) ≤ N ^ (((weightC r : ℝ) + 3) * r)) →
      ∀ radius : ι → ℝ, (∀ i, N ^ (-(weightH r * r : ℕ) : ℝ) ≤ radius i) →
        (∀ i, radius i ≤ 1 / 2) →
      ∀ value : κ → ℝ, RowNonresonance value (N ^ (weightF r B : ℝ)) R⁻¹ →
      ∀ target : ι → ℝ, ∀ A : ℤ,
        ‖intervalMean A L (fun u => (data.weight radius value target u : ℂ)) - 1‖ ≤
          2 * N ^ (-(10 * (weightG r B : ℝ))) := by
  have hp := weight_parameters_pos hr hB
  have hG : (0 : ℝ) < weightG r B := by exact_mod_cast hp.2.1
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_weight_row_budget hr hB,
    eventually_weight_mean_error hr hB hcard,
    eventually_constant_le_rpow (by positivity : 0 < 40 * (weightG r B : ℝ)) 2]
    with N hN hbudget hmean hcutoff R hR L hL data horder hmultiplier radius hradius hrhalf value tests target A
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  obtain ⟨hdiff, hLpos, hRpos, hbudget, hlinear, _⟩ := hbudget R hR L hL
  have hrpositive (i : ι) : 0 < radius i := (Real.rpow_pos_of_pos hNpos _).trans_le (hradius i)
  have hH : 1 ≤ ⌊N ^ (40 * weightG r B : ℝ)⌋₊ := (Nat.one_le_floor_iff _).mpr (by linarith)
  exact (data.weight_mean_one value target radius hrpositive hrhalf hdiff hLpos hH A horder
    (Real.rpow_nonneg hNpos.le _) (inv_pos.mpr hRpos) hmultiplier tests hbudget hlinear).trans
      (hmean radius hradius)

/-- Paper: b:sp-lin, b:sp-avoid.
The original shifted linear tests give cancellation of the actual product
weight with explicit constant two and the paper's `N^(-10 G₀)` margin.
All tests, including the zero vector, retain their original cutoff. -/
theorem eventually_row_weight_twisted_mean {ι κ : Type*} [Fintype ι] [Fintype κ]
    {r B : ℕ} (hr : 1 ≤ r) (hB : r + 10 ≤ B) (hcard : Fintype.card ι ≤ B) :
    ∀ᶠ N : ℝ in atTop, ∀ R : ℝ, N ^ (weightK r B : ℝ) ≤ R →
      ∀ L : ℕ, R ^ 2 / 2 ≤ (L : ℝ) →
      ∀ data : RowCoordinates ι κ, (∀ i, data.order i ≤ r) →
        (∀ i, (data.multiplier i : ℝ) ≤ N ^ (((weightC r : ℝ) + 3) * r)) →
      ∀ radius : ι → ℝ, (∀ i, N ^ (-(weightH r * r : ℕ) : ℝ) ≤ radius i) →
        (∀ i, radius i ≤ 1 / 2) →
      ∀ value : κ → ℝ, RowNonresonance value (N ^ (weightF r B : ℝ)) R⁻¹ →
      ∀ linearMultiplier : κ → ℕ,
        (∀ i, data.order i = 1 → data.multiplier i = linearMultiplier (data.row i)) →
      ∀ twist : ℝ, LinearRowAvoidance value linearMultiplier
        (⌊N ^ (40 * weightG r B : ℝ)⌋₊ : ℝ) twist (R ^ (-(3 / 2 : ℝ))) →
      ∀ target : ι → ℝ, ∀ A : ℤ,
        ‖intervalMean A L (fun u => (data.weight radius value target u : ℂ) * e (twist * u))‖ ≤
          2 * N ^ (-(10 * (weightG r B : ℝ))) := by
  have hp := weight_parameters_pos hr hB
  have hG : (0 : ℝ) < weightG r B := by exact_mod_cast hp.2.1
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_weight_row_budget hr hB,
    eventually_weight_mean_error hr hB hcard,
    eventually_constant_le_rpow (by positivity : 0 < 40 * (weightG r B : ℝ)) 2]
    with N hN hbudget hmean hcutoff R hR L hL data horder hmultiplier radius hradius hrhalf value tests
      linearMultiplier hlinear twist avoid target A
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  obtain ⟨hdiff, hLpos, hRpos, hbudget, _, hlinearError⟩ := hbudget R hR L hL
  have hrpositive (i : ι) : 0 < radius i := (Real.rpow_pos_of_pos hNpos _).trans_le (hradius i)
  have hH : 1 ≤ ⌊N ^ (40 * weightG r B : ℝ)⌋₊ := (Nat.one_le_floor_iff _).mpr (by linarith)
  exact (data.weight_twisted_mean value target radius hrpositive hrhalf linearMultiplier hlinear
    twist hdiff hLpos hH A horder (Real.rpow_nonneg hNpos.le _) (inv_pos.mpr hRpos)
    (Real.rpow_pos_of_pos hRpos _) hmultiplier tests avoid hbudget hlinearError).trans
      (hmean radius hradius)

/-- Paper: b:sp-adm, b:sp-move.
Both original and correctly normalized doubled-radius weights have mean
one with the same uniform power saving. No new admissibility test is needed
for the companion weight. -/
theorem eventually_common_weight_means {ι κ : Type*} [Fintype ι] [Fintype κ]
    {r B : ℕ} (hr : 1 ≤ r) (hB : r + 10 ≤ B) (hcard : Fintype.card ι ≤ B) :
    ∀ᶠ N : ℝ in atTop, ∀ R : ℝ, N ^ (weightK r B : ℝ) ≤ R →
      ∀ L : ℕ, R ^ 2 / 2 ≤ (L : ℝ) →
      ∀ data : RowCoordinates ι κ, (∀ i, data.order i ≤ r) →
        (∀ i, (data.multiplier i : ℝ) ≤ N ^ (((weightC r : ℝ) + 3) * r)) →
      ∀ radius : ι → ℝ, (∀ i, N ^ (-(weightH r * r : ℕ) : ℝ) ≤ radius i) →
        (∀ i, radius i ≤ 1 / 4) →
      ∀ value : κ → ℝ, RowNonresonance value (N ^ (weightF r B : ℝ)) R⁻¹ →
      ∀ target : ι → ℝ, ∀ A : ℤ,
        ‖intervalMean A L (fun u => (data.weight radius value target u : ℂ)) - 1‖ ≤
          2 * N ^ (-(10 * (weightG r B : ℝ))) ∧
        ‖intervalMean A L (fun u => (data.weight (fun i => 2 * radius i) value target u : ℂ)) - 1‖ ≤
          2 * N ^ (-(10 * (weightG r B : ℝ))) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_row_weight_mean (κ := κ) hr hB hcard]
    with N hN hmean R hR L hL data horder hmultiplier radius hradius hrquarter value tests target A
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hrpositive (i : ι) : 0 < radius i := (Real.rpow_pos_of_pos hNpos _).trans_le (hradius i)
  exact ⟨hmean R hR L hL data horder hmultiplier radius hradius (fun i => by have := hrquarter i; linarith)
      value tests target A,
    hmean R hR L hL data horder hmultiplier (fun i => 2 * radius i)
      (fun i => by have := hradius i; have := hrpositive i; linarith)
      (fun i => by have := hrquarter i; linarith) value tests target A⟩

end
end GelfondSarnak.Transfer
