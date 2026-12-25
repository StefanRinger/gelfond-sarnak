module

public import GelfondSarnak.Transfer.WeightScales

@[expose] public section

/-! The exact original weight height and the uniform common Fourier tail. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer
noncomputable section
open Filter Parameters Classical

/-- The actual product weight is nonnegative and bounded by its full Fourier mass. -/
theorem productTentWeight_bounds {ι : Type*} [Fintype ι]
    (radius : ι → ℝ) (hr : ∀ i, 0 < radius i) (x : ι → UnitAddCircle) :
    0 ≤ productTentWeight radius x ∧ productTentWeight radius x ≤ inverseRadiusProduct radius := by
  exact ⟨Finset.prod_nonneg (fun i _ => normalizedTent_nonneg (hr i) _),
    Finset.prod_le_prod₀ (fun i _ => normalizedTent_nonneg (hr i) _)
      (fun i _ => normalizedTent_le_inv (hr i) _)⟩

/-- Paper: b:sp-small.
Every original coordinate list of the allowed size has weight and Fourier
mass at most the paper's `N^G₀`; the coordinates need not share one radius. -/
theorem inverseRadiusProduct_weight_bound {ι : Type*} [Fintype ι]
    {r B : ℕ} (hr : 1 ≤ r) (hB : r + 10 ≤ B) (hcard : Fintype.card ι ≤ B)
    {N : ℝ} (hN : 1 ≤ N) (radius : ι → ℝ)
    (hradius : ∀ i, N ^ (-(weightH r * r : ℕ) : ℝ) ≤ radius i) :
    inverseRadiusProduct radius ≤ N ^ (weightG r B : ℝ) := by
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hi (i : ι) : (radius i)⁻¹ ≤ N ^ ((weightH r * r : ℕ) : ℝ) := by
    apply inv_le_of_inv_le₀ (Real.rpow_pos_of_pos hNpos _)
    simpa only [Real.rpow_neg hNpos.le] using hradius i
  have hexp : weightH r * r * Fintype.card ι ≤ weightG r B :=
    (Nat.mul_le_mul_left _ hcard).trans (weight_radius_margin hr hB)
  calc
    inverseRadiusProduct radius ≤ ∏ _i : ι, N ^ ((weightH r * r : ℕ) : ℝ) :=
      Finset.prod_le_prod₀ (fun i _ => inv_nonneg.mpr
        ((Real.rpow_pos_of_pos hNpos _).trans_le (hradius i)).le) (fun i _ => hi i)
    _ = N ^ (((weightH r * r : ℕ) : ℝ) * (Fintype.card ι : ℝ)) := by
      simp only [Finset.prod_const, Finset.card_univ, rpow_nat_power hNpos.le]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN (by exact_mod_cast hexp)

/-- Every individual tail keeps the actual radius lower bound and exact
factor-two floor loss. -/
theorem weight_individual_tail_bound {N : ℝ} (hN : 0 < N) (a h : ℝ)
    (hcutoff : 2 ≤ N ^ h) {radius : ℝ} (hradius : N ^ (-a) ≤ radius) :
    2 / (radius * (⌊N ^ h⌋₊ : ℝ)) ≤ 4 * N ^ (a - h) := by
  have hrpos : 0 < radius := (Real.rpow_pos_of_pos hN _).trans_le hradius
  have hf := half_le_floor hcutoff
  have hfpos : (0 : ℝ) < ⌊N ^ h⌋₊ := lt_of_lt_of_le (by positivity) hf
  calc
    _ ≤ 2 / (N ^ (-a) * (N ^ h / 2)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul hradius hf (by positivity) hrpos.le)
    _ = _ := by
      rw [Real.rpow_sub hN, Real.rpow_neg hN.le]
      field_simp [(Real.rpow_pos_of_pos hN h).ne', (Real.rpow_pos_of_pos hN a).ne']
      ring

/-- Paper: b:sp-adm, b:sp-lin.
The true Fourier mass and the entire multidimensional tail leave the
paper's `N^(-10 G₀)` margin, uniformly in every allowed radius list. -/
theorem eventually_weight_mean_error {ι : Type*} [Fintype ι]
    {r B : ℕ} (hr : 1 ≤ r) (hB : r + 10 ≤ B) (hcard : Fintype.card ι ≤ B) :
    ∀ᶠ N : ℝ in atTop, ∀ radius : ι → ℝ,
      (∀ i, N ^ (-(weightH r * r : ℕ) : ℝ) ≤ radius i) →
      inverseRadiusProduct radius * N ^ (-(12 * (weightG r B : ℝ))) +
        inverseRadiusProduct radius * ∑ i, 2 / (radius i * (⌊N ^ (40 * weightG r B : ℝ)⌋₊ : ℝ)) ≤
          2 * N ^ (-(10 * (weightG r B : ℝ))) := by
  have hp := weight_parameters_pos hr hB
  have htail := weight_tail_margin hr hB
  have hG : (0 : ℝ) < weightG r B := by exact_mod_cast hp.2.1
  have hexp : (weightG r B : ℝ) + (weightH r * r : ℕ) - 40 * weightG r B <
      -(10 * (weightG r B : ℝ)) := by
    have hh : ((weightH r * r : ℕ) : ℝ) + 11 * weightG r B + 1 ≤ 40 * weightG r B := by exact_mod_cast htail
    linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_constant_le_rpow (by positivity : 0 < 40 * (weightG r B : ℝ)) 2,
    eventually_const_mul_rpow_le (4 * (B : ℝ)) hexp]
    with N hN hcutoff htail radius hradius
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hmass := inverseRadiusProduct_weight_bound hr hB hcard hN radius hradius
  have hmass0 : 0 ≤ inverseRadiusProduct radius := Finset.prod_nonneg
    (fun i _ => inv_nonneg.mpr ((Real.rpow_pos_of_pos hNpos _).trans_le (hradius i)).le)
  have hfirst : inverseRadiusProduct radius * N ^ (-(12 * (weightG r B : ℝ))) ≤
      N ^ (-(10 * (weightG r B : ℝ))) := by
    calc
      _ ≤ N ^ (weightG r B : ℝ) * N ^ (-(12 * (weightG r B : ℝ))) :=
        mul_le_mul_of_nonneg_right hmass (Real.rpow_nonneg hNpos.le _)
      _ = N ^ (-(11 * (weightG r B : ℝ))) := by rw [← Real.rpow_add hNpos]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hsum : (∑ i, 2 / (radius i * (⌊N ^ (40 * weightG r B : ℝ)⌋₊ : ℝ))) ≤
      (4 * B) * N ^ (((weightH r * r : ℕ) : ℝ) - 40 * weightG r B) := by
    calc
      _ ≤ ∑ _i : ι, 4 * N ^ (((weightH r * r : ℕ) : ℝ) - 40 * weightG r B) :=
        Finset.sum_le_sum (fun i _ => weight_individual_tail_bound hNpos _ _ hcutoff (hradius i))
      _ = (Fintype.card ι : ℝ) * (4 * N ^ (((weightH r * r : ℕ) : ℝ) - 40 * weightG r B)) := by simp
      _ ≤ (B : ℝ) * (4 * N ^ (((weightH r * r : ℕ) : ℝ) - 40 * weightG r B)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = _ := by ring
  have hsecond : inverseRadiusProduct radius *
      (∑ i, 2 / (radius i * (⌊N ^ (40 * weightG r B : ℝ)⌋₊ : ℝ))) ≤
      N ^ (-(10 * (weightG r B : ℝ))) := by
    calc
      _ ≤ N ^ (weightG r B : ℝ) *
          ((4 * B) * N ^ (((weightH r * r : ℕ) : ℝ) - 40 * weightG r B)) :=
        mul_le_mul hmass hsum (Finset.sum_nonneg (fun i _ => by
          apply div_nonneg (by norm_num)
          exact mul_nonneg ((Real.rpow_pos_of_pos hNpos _).trans_le (hradius i)).le (Nat.cast_nonneg _)))
          (Real.rpow_nonneg hNpos.le _)
      _ = (4 * B) * N ^ ((weightG r B : ℝ) + (weightH r * r : ℕ) - 40 * weightG r B) := by
        rw [mul_left_comm, ← Real.rpow_add hNpos]
        congr 2
        ring
      _ ≤ _ := htail
  linarith

end
end GelfondSarnak.Transfer
