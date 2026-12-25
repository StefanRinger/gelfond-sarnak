import GelfondSarnak.Power.OriginalPairFamily
import GelfondSarnak.Parameters.PowerBudgets

/-! # The original Type-II pair density from the actual finite union

The actual product rectangle is divided by its unchanged ambient M^2.
The original lower multiplier scale controls the single-point loss in
each level count. A strict fixed exponent reserve absorbs the genuine
finite frequency-box cost and its explicit fixed constant.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Filter Set
open scoped BigOperators

namespace GelfondSarnak.PowerTransfer

/-- Paper: b:sp-sep. The original finite
pair-union expression has the required ambient-scale saving. All fixed
constants and exponent reserves precede the actual scale and cutoff.
This numerical statement assumes no exceptional-set estimate. -/
theorem eventually_original_pair_union_budget (d : ℕ)
    {K Cbox b zeta F tau : ℝ} (hK : 0 < K) (hCbox : 0 ≤ Cbox)
    (hzeta : 0 ≤ zeta) (hF : 0 ≤ F) (htau : 0 < tau)
    (hscaleMargin : tau / 10 ≤ b / 2) (hfrequencyMargin : 2 * zeta * F < tau / 100) :
    ∀ᶠ Y : ℝ in atTop, ∀ (M : ℝ) (H : ℕ),
      Y ^ (b / 2) ≤ M → (H : ℝ) ≤ (Y ^ zeta) ^ F →
      (((d : ℝ) + 1) * (((2 * H + 1) ^ 2 : ℕ) : ℝ) * (Cbox * M) *
        (2 * Y ^ (-(tau / 10)) * M / K + 1)) / M ^ 2 ≤ Y ^ (-(tau / 20)) := by
  let constant := 9 * ((d : ℝ) + 1) * Cbox * (2 / K + 1)
  have hexponent : 2 * zeta * F - tau / 10 < -(tau / 20) := by linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Parameters.eventually_const_mul_rpow_le constant hexponent] with Y hY hbudget
  intro M H hMscale hH
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hM : 0 < M := (Real.rpow_pos_of_pos hYpos (b / 2)).trans_le hMscale
  have hcutoff : (H : ℝ) ≤ Y ^ (zeta * F) := by
    simpa only [← Real.rpow_mul hYpos.le] using hH
  have hpowerOne : 1 ≤ Y ^ (zeta * F) :=
    Real.one_le_rpow hY (mul_nonneg hzeta hF)
  have hbase : 2 * (H : ℝ) + 1 ≤ 3 * Y ^ (zeta * F) := by linarith
  have hbox : (((2 * H + 1) ^ 2 : ℕ) : ℝ) ≤ 9 * Y ^ (2 * zeta * F) := by
    calc
      _ = (2 * (H : ℝ) + 1) ^ 2 := by push_cast; rfl
      _ ≤ (3 * Y ^ (zeta * F)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hbase 2
      _ = 9 * (Y ^ (zeta * F) * Y ^ (zeta * F)) := by ring
      _ = _ := by
        rw [← Real.rpow_add hYpos]
        congr 1
        congr 1
        ring
  have hinverse : 1 / M ≤ Y ^ (-(tau / 10)) := by
    calc
      _ ≤ 1 / Y ^ (b / 2) := div_le_div_of_nonneg_left (by norm_num)
        (Real.rpow_pos_of_pos hYpos _) hMscale
      _ = Y ^ (-(b / 2)) := by rw [Real.rpow_neg hYpos.le, one_div]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hY (neg_le_neg hscaleMargin)
  have hratio : 2 * Y ^ (-(tau / 10)) / K + 1 / M ≤
      (2 / K + 1) * Y ^ (-(tau / 10)) := by
    calc
      _ ≤ 2 * Y ^ (-(tau / 10)) / K + Y ^ (-(tau / 10)) := by linarith
      _ = _ := by ring
  have hcombined := mul_le_mul_of_nonneg_left
    (mul_le_mul hbox hratio (by positivity) (by positivity))
    (mul_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1) hCbox)
  have hpower : Y ^ (2 * zeta * F) * Y ^ (-(tau / 10)) =
      Y ^ (2 * zeta * F - tau / 10) := by
    rw [← Real.rpow_add hYpos, sub_eq_add_neg]
  calc
    _ = (((d : ℝ) + 1) * Cbox) *
        ((((2 * H + 1) ^ 2 : ℕ) : ℝ) * (2 * Y ^ (-(tau / 10)) / K + 1 / M)) := by
      field_simp [hM.ne', hK.ne']
      <;> ring
    _ ≤ (((d : ℝ) + 1) * Cbox) *
        ((9 * Y ^ (2 * zeta * F)) * ((2 / K + 1) * Y ^ (-(tau / 10)))) := hcombined
    _ = constant * Y ^ (2 * zeta * F - tau / 10) := by
      rw [← hpower]
      dsimp only [constant]
      ring
    _ ≤ _ := hbudget

/-- Paper: b:sp-sep. The literal original
bad-pair set has the paper's ambient M^2 density saving after inserting
the genuine rectangle caps and actual frequency cutoff. The shared
threshold precedes both original sets, M and H; no pair-test or bad-mass
estimate remains as an input. -/
theorem eventually_originalPowerPairFamily_bad_density (c : ℝ) (d : ℕ)
    (hc : (d : ℝ) < c) {Cbox b zeta F tau : ℝ} (hCbox : 0 ≤ Cbox)
    (hzeta : 0 ≤ zeta) (hF : 0 ≤ F) (htau : 0 < tau)
    (hscaleMargin : tau / 10 ≤ b / 2) (hfrequencyMargin : 2 * zeta * F < tau / 100) :
    ∀ᶠ Y : ℝ in atTop, ∀ (M : ℝ) (H : ℕ) (first second : Finset ℤ),
      Y ^ (b / 2) ≤ M → (H : ℝ) ≤ (Y ^ zeta) ^ F →
      (first.card : ℝ) ≤ Cbox * M → (second.card : ℝ) ≤ Cbox * M →
      (∀ n ∈ first, (n : ℝ) ∈ Icc (M / 4) (4 * M)) →
      (∀ n ∈ second, (n : ℝ) ∈ Icc (M / 4) (4 * M)) →
      ((originalPowerPairFamilyBad c d M H (Y ^ (-(tau / 10)))
          first second).card : ℝ) / M ^ 2 ≤ Y ^ (-(tau / 20)) := by
  have hK := originalPairFamilyDerivativeConstant_pos hc
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_original_pair_union_budget d hK hCbox hzeta hF htau
      hscaleMargin hfrequencyMargin] with Y hY hbudget
  intro M H first second hMscale hH hfirstCard hsecondCard hfirst hsecond
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hM : 0 < M := (Real.rpow_pos_of_pos hYpos (b / 2)).trans_le hMscale
  have heta : 0 ≤ Y ^ (-(tau / 10)) := Real.rpow_nonneg hYpos.le _
  have hcount := originalPowerPairFamilyBad_card_le c d hc hM heta H first second
    hfirst hsecond
  have hmax : max (first.card : ℝ) (second.card : ℝ) ≤ Cbox * M :=
    max_le hfirstCard hsecondCard
  have hcap : ((d : ℝ) + 1) * (((2 * H + 1) ^ 2 : ℕ) : ℝ) *
      max (first.card : ℝ) (second.card : ℝ) *
        (2 * Y ^ (-(tau / 10)) * M / originalPairFamilyDerivativeConstant c d + 1) ≤
      ((d : ℝ) + 1) * (((2 * H + 1) ^ 2 : ℕ) : ℝ) * (Cbox * M) *
        (2 * Y ^ (-(tau / 10)) * M / originalPairFamilyDerivativeConstant c d + 1) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmax (by positivity)) (by positivity)
  exact (div_le_div_of_nonneg_right (hcount.trans hcap) (pow_nonneg hM.le 2)).trans
    (hbudget M H hMscale hH)

end GelfondSarnak.PowerTransfer
