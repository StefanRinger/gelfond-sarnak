module

public import GelfondSarnak.Transfer.CommonWeightMeans

@[expose] public section

/-! Return to the original dyadic scale and the paper's small positive exponents. -/
set_option autoImplicit false
namespace GelfondSarnak.Transfer
noncomputable section
open Filter Parameters

/-- Paper: b:sp-small.
The paper's exact bound on zeta implies the scale comparison used by all
common-weight estimates. -/
theorem weight_scale_comparison {r B : ℕ} (hr : 1 ≤ r) (hB : r + 10 ≤ B)
    {Y tau zeta : ℝ} (hY : 1 ≤ Y) (hzeta : zeta ≤ tau / (1000 * B * weightF r B)) :
    (Y ^ zeta) ^ (weightK r B : ℝ) ≤ Y ^ tau := by
  have hp := weight_parameters_pos hr hB
  have hK : (0 : ℝ) < weightK r B := by exact_mod_cast hp.2.2.2.2.2
  have hden : 1000 * (B : ℝ) * weightF r B = (weightK r B : ℝ) := by simp [weightK]
  rw [hden] at hzeta
  rw [← Real.rpow_mul (zero_le_one.trans hY)]
  exact Real.rpow_le_rpow_of_exponent_le hY ((le_div_iff₀ hK).mp hzeta)

/-- The actual sample length has the square lower bound after its integer floor. -/
theorem eventually_weight_length {tau : ℝ} (htau : 0 < tau) :
    ∀ᶠ Y : ℝ in atTop, (Y ^ tau) ^ 2 / 2 ≤ (⌊Y ^ (2 * tau)⌋₊ : ℝ) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_constant_le_rpow (by positivity : 0 < 2 * tau) 2] with Y hY hscale
  have hh := half_le_floor hscale
  rw [rpow_nat_power (zero_le_one.trans hY)]
  simpa only [Nat.cast_ofNat, mul_comm tau 2] using hh

/-- Negative powers are exactly the original `Y^(-tau)` row separation. -/
theorem weight_inverse_scale {Y tau : ℝ} (hY : 0 < Y) :
    (Y ^ tau)⁻¹ = Y ^ (-tau) := (Real.rpow_neg hY.le _).symm

/-- The shifted linear separation retains precisely the paper's `3 tau / 2`. -/
theorem weight_shifted_scale {Y tau : ℝ} (hY : 0 < Y) :
    (Y ^ tau) ^ (-(3 / 2 : ℝ)) = Y ^ (-(3 * tau / 2)) := by
  rw [← Real.rpow_mul hY.le]
  congr 1
  ring

/-- Paper: b:sp-small, b:sp-adm.
At the actual choices `N=Y^zeta` and `U=floor(Y^(2 tau))`, both common
weights have the paper's uniform mean-one estimate at every original
admissible integer. The entire threshold precedes all coordinate data. -/
theorem eventually_paper_weight_means {ι κ : Type*} [Fintype ι] [Fintype κ]
    {r B : ℕ} (hr : 1 ≤ r) (hB : r + 10 ≤ B) (hcard : Fintype.card ι ≤ B)
    {tau zeta : ℝ} (htau : 0 < tau) (hzeta : 0 < zeta)
    (hsmall : zeta ≤ tau / (1000 * B * weightF r B)) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ data : RowCoordinates ι κ, (∀ i, data.order i ≤ r) →
        (∀ i, (data.multiplier i : ℝ) ≤ (Y ^ zeta) ^ (((weightC r : ℝ) + 3) * r)) →
      ∀ radius : ι → ℝ, (∀ i, (Y ^ zeta) ^ (-(weightH r * r : ℕ) : ℝ) ≤ radius i) →
        (∀ i, radius i ≤ 1 / 4) →
      ∀ value : κ → ℝ, RowNonresonance value ((Y ^ zeta) ^ (weightF r B : ℝ)) (Y ^ (-tau)) →
      ∀ target : ι → ℝ, ∀ A : ℤ,
        ‖intervalMean A ⌊Y ^ (2 * tau)⌋₊ (fun u => (data.weight radius value target u : ℂ)) - 1‖ ≤
          2 * (Y ^ zeta) ^ (-(10 * (weightG r B : ℝ))) ∧
        ‖intervalMean A ⌊Y ^ (2 * tau)⌋₊
          (fun u => (data.weight (fun i => 2 * radius i) value target u : ℂ)) - 1‖ ≤
          2 * (Y ^ zeta) ^ (-(10 * (weightG r B : ℝ))) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_weight_length htau,
    (tendsto_rpow_atTop hzeta).eventually (eventually_common_weight_means (κ := κ) hr hB hcard)]
    with Y hY hL hmean data horder hmultiplier radius hradius hrquarter value tests target A
  apply hmean (Y ^ tau) (weight_scale_comparison hr hB hY hsmall) _ hL data horder hmultiplier
    radius hradius hrquarter value _ target A
  simpa only [weight_inverse_scale (zero_lt_one.trans_le hY)] using tests

/-- Paper: b:sp-lin, b:sp-avoid.
The original `Y`-scaled hypotheses give the complete shifted common-weight
estimate, uniformly in the target vector, linear twist and interval origin. -/
theorem eventually_paper_weight_twisted_mean {ι κ : Type*} [Fintype ι] [Fintype κ]
    {r B : ℕ} (hr : 1 ≤ r) (hB : r + 10 ≤ B) (hcard : Fintype.card ι ≤ B)
    {tau zeta : ℝ} (htau : 0 < tau) (hzeta : 0 < zeta)
    (hsmall : zeta ≤ tau / (1000 * B * weightF r B)) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ data : RowCoordinates ι κ, (∀ i, data.order i ≤ r) →
        (∀ i, (data.multiplier i : ℝ) ≤ (Y ^ zeta) ^ (((weightC r : ℝ) + 3) * r)) →
      ∀ radius : ι → ℝ, (∀ i, (Y ^ zeta) ^ (-(weightH r * r : ℕ) : ℝ) ≤ radius i) →
        (∀ i, radius i ≤ 1 / 4) →
      ∀ value : κ → ℝ, RowNonresonance value ((Y ^ zeta) ^ (weightF r B : ℝ)) (Y ^ (-tau)) →
      ∀ linearMultiplier : κ → ℕ,
        (∀ i, data.order i = 1 → data.multiplier i = linearMultiplier (data.row i)) →
      ∀ twist : ℝ, LinearRowAvoidance value linearMultiplier
        (⌊(Y ^ zeta) ^ (40 * weightG r B : ℝ)⌋₊ : ℝ) twist (Y ^ (-(3 * tau / 2))) →
      ∀ target : ι → ℝ, ∀ A : ℤ,
        ‖intervalMean A ⌊Y ^ (2 * tau)⌋₊
          (fun u => (data.weight radius value target u : ℂ) * e (twist * u))‖ ≤
          2 * (Y ^ zeta) ^ (-(10 * (weightG r B : ℝ))) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_weight_length htau,
    (tendsto_rpow_atTop hzeta).eventually (eventually_row_weight_twisted_mean (κ := κ) hr hB hcard)]
    with Y hY hL hmean data horder hmultiplier radius hradius hrquarter value tests
      linearMultiplier hlinear twist avoid target A
  apply hmean (Y ^ tau) (weight_scale_comparison hr hB hY hsmall) _ hL data horder hmultiplier
    radius hradius (fun i => by have := hrquarter i; linarith) value _ linearMultiplier hlinear twist _ target A
  · simpa only [weight_inverse_scale (zero_lt_one.trans_le hY)] using tests
  · simpa only [weight_shifted_scale (zero_lt_one.trans_le hY)] using avoid

end
end GelfondSarnak.Transfer
