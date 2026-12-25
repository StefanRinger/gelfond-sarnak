module

public import GelfondSarnak.Transfer.WeightScales

@[expose] public section

/-! The paper's exact common-weight parameters satisfy every numerical mode budget. -/
set_option autoImplicit false
namespace GelfondSarnak.Transfer
noncomputable section
open Filter Parameters

/-- Paper: b:sp-small, b:sp-adm, b:sp-lin.
Above one threshold depending only on the local shape, the exact paper
parameters satisfy the complete Fourier budget for every original long
interval. The shifted linear input uses precisely the exponent `3/2`.
No row values, targets, radii, frequencies, or test functions enter this
threshold. -/
theorem eventually_weight_row_budget {r B : ℕ} (hr : 1 ≤ r) (hB : r + 10 ≤ B) :
    ∀ᶠ N : ℝ in atTop, ∀ R : ℝ, N ^ (weightK r B : ℝ) ≤ R →
      ∀ L : ℕ, R ^ 2 / 2 ≤ (L : ℝ) →
        0 < ⌊N ^ (weightJ r B : ℝ)⌋₊ ∧ 0 < L ∧ 0 < R ∧
        RowFourierBudget r ⌊N ^ (weightJ r B : ℝ)⌋₊ L
          (⌊N ^ (40 * weightG r B : ℝ)⌋₊ : ℝ)
          (N ^ (((weightC r : ℝ) + 3) * r)) (N ^ (weightF r B : ℝ))
          R⁻¹ (N ^ (-(12 * (weightG r B : ℝ)))) ∧
        1 / (2 * L * R⁻¹) ≤ N ^ (-(12 * (weightG r B : ℝ))) ∧
        1 / (2 * L * R ^ (-(3 / 2 : ℝ))) ≤ N ^ (-(12 * (weightG r B : ℝ))) := by
  have hp := weight_parameters_pos hr hB
  have hd := weight_differencing_margin hr hB
  have hf := weight_frequency_margin hr hB
  have hl := weight_length_margin hr hB
  have hJ : (0 : ℝ) < weightJ r B := by exact_mod_cast hp.2.2.1
  have hzeroexp : -(weightJ r B : ℝ) < -(weightModePower r B : ℝ) := by
    apply neg_lt_neg
    exact_mod_cast (by omega : weightModePower r B < weightJ r B)
  have hendexp : (weightJ r B : ℝ) - 2 * weightK r B < -(weightModePower r B : ℝ) := by
    have hh : (weightJ r B : ℝ) + weightModePower r B + 2 ≤ 2 * weightK r B := by exact_mod_cast hl.1
    linarith
  have hlinexp : -(weightK r B : ℝ) < -(weightModePower r B : ℝ) := by
    apply neg_lt_neg
    exact_mod_cast (by omega : weightModePower r B < weightK r B)
  have hfreqexp : (r : ℝ) * weightJ r B + 40 * weightG r B + ((weightC r : ℝ) + 3) * r < weightF r B := by
    have hh : (r : ℝ) * weightJ r B + 40 * weightG r B + ((weightC r : ℝ) + 3) * r + 1 ≤ weightF r B := by exact_mod_cast hf
    linarith
  have hhalfexp : -(weightK r B : ℝ) / 2 < -(12 * (weightG r B : ℝ)) := by
    have hpow : 2 ≤ 2 ^ r := by simpa using Nat.pow_le_pow_right (by omega : 0 < 2) hr
    have hM : 24 * weightG r B ≤ weightModePower r B := by
      unfold weightModePower
      nlinarith [Nat.mul_le_mul_left (12 * weightG r B) hpow]
    have hh : (24 : ℝ) * weightG r B < weightK r B := by exact_mod_cast (by omega : 24 * weightG r B < weightK r B)
    linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_constant_le_rpow hJ 2,
    eventually_const_mul_rpow_le (6 * (r : ℝ)) hzeroexp,
    eventually_const_mul_rpow_le (36 * (2 : ℝ) ^ r) hendexp,
    eventually_const_mul_rpow_le 3 hlinexp,
    eventually_const_mul_rpow_le (r.factorial : ℝ) hfreqexp,
    eventually_const_mul_rpow_le 1 hhalfexp]
    with N hN hdiff hzero hend hlin hfreq hshift R hR L hL
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hRpos : 0 < R := (Real.rpow_pos_of_pos hNpos _).trans_le hR
  have hLpos : 0 < L := by
    have : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hL
    exact_mod_cast this
  have hdiffpos : 0 < ⌊N ^ (weightJ r B : ℝ)⌋₊ := Nat.floor_pos.mpr (by linarith)
  have herror : 0 ≤ N ^ (-(12 * (weightG r B : ℝ))) := Real.rpow_nonneg hNpos.le _
  have herror_one : N ^ (-(12 * (weightG r B : ℝ))) ≤ 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hN
      (neg_nonpos.mpr (by positivity) : -(12 * (weightG r B : ℝ)) ≤ 0)
  have hlinear_raw : 1 / (2 * L * R⁻¹) ≤ N ^ (-(weightK r B : ℝ)) := by
    have hh := linear_error_of_square_length hRpos hL 1
    norm_num only [neg_mul, one_mul, sub_self, Real.rpow_neg_one] at hh
    calc
      _ ≤ R⁻¹ := by simpa using hh
      _ ≤ (N ^ (weightK r B : ℝ))⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hNpos _) hR
      _ = _ := (Real.rpow_neg hNpos.le _).symm
  have hpower := weight_mode_error_power hNpos.le r B
  push_cast at hpower
  have hmode : RowFourierBudget r ⌊N ^ (weightJ r B : ℝ)⌋₊ L
      (⌊N ^ (40 * weightG r B : ℝ)⌋₊ : ℝ)
      (N ^ (((weightC r : ℝ) + 3) * r)) (N ^ (weightF r B : ℝ))
      R⁻¹ (N ^ (-(12 * (weightG r B : ℝ)))) := by
    apply rowFourierBudget_of_uniform hr (by omega) (Nat.cast_nonneg _) (by positivity) herror herror_one
    · exact (row_frequency_floor_bound hNpos r _ _ _).trans hfreq
    · rw [hpower]
      have hh := zero_error_of_floor hNpos hdiff r
      linarith
    · rw [hpower]
      have hh := endpoint_error_of_square_length hNpos hRpos hL hR
        (Nat.floor_le (Real.rpow_nonneg hNpos.le (weightJ r B : ℝ))) r
      linarith
    · rw [hpower]
      linarith
  have hlin_le : 1 / (2 * L * R⁻¹) ≤ N ^ (-(12 * (weightG r B : ℝ))) := by
    apply hlinear_raw.trans
    apply Real.rpow_le_rpow_of_exponent_le hN
    have hM : 12 * weightG r B ≤ weightModePower r B := by
      have hp : 1 ≤ 2 ^ r := Nat.one_le_pow' r 1
      unfold weightModePower
      nlinarith [Nat.mul_le_mul_left (12 * weightG r B) hp]
    apply neg_le_neg
    exact_mod_cast (by omega : 12 * weightG r B ≤ weightK r B)
  refine ⟨hdiffpos, hLpos, hRpos, hmode, hlin_le, ?_⟩
  have hh := linear_error_of_square_length hRpos hL (3 / 2)
  have hbase := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hNpos _) hR
    (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  rw [← Real.rpow_mul hNpos.le] at hbase
  have hshift' : N ^ (-(weightK r B : ℝ) / 2) ≤ N ^ (-(12 * (weightG r B : ℝ))) := by simpa only [one_mul] using hshift
  have hbase' : R ^ ((3 / 2 : ℝ) - 2) ≤ N ^ (-(weightK r B : ℝ) / 2) := by
    convert hbase using 1 <;> congr 1 <;> ring
  exact hh.trans (hbase'.trans hshift')

end
end GelfondSarnak.Transfer
