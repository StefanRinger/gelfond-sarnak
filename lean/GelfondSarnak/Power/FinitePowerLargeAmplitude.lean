import GelfondSarnak.Power.FinitePowerDerivativeOrder
import GelfondSarnak.Power.FinitePowerGoodCells
import GelfondSarnak.Power.LargeAmplitudeOriginalInterval
import GelfondSarnak.Power.FirstDerivativeLargeAmplitude
import GelfondSarnak.Power.FinitePowerGoodIntervals

/-! # Actual large-amplitude finite power phases on original intervals

The derivative order is chosen from the actual amplitude. The genuine
scaled power jet supplies the derivative chain, its original good cell
supplies the signed lower bound, and the actual root index proves the
required monotonicity. No exponential-sum estimate is an input.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Filter Set
open scoped BigOperators

namespace GelfondSarnak.PowerTransfer

/-- The genuine derivative jet of the original Fourier-multiplied phase. -/
def finitePowerFourierJet {s : ℕ} (c : ℝ) (amplitude : Fin s → ℝ)
    (Y frequency : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  frequency * scaledFinitePowerJet c amplitude Y k x

/-- Paper: b:sp-analytic. Multiplying
the actual normalized power phase by its original Fourier frequency
preserves every link of its genuine derivative chain. -/
theorem finitePowerFourierJet_chain {s : ℕ} (c : ℝ)
    (amplitude : Fin s → ℝ) {Y : ℝ} (hY : 0 < Y) (frequency : ℝ)
    (order : ℕ) {a b : ℝ} (ha : 0 < a) :
    DerivativeChainOn (finitePowerFourierJet c amplitude Y frequency) order a b := by
  have hchain := scaledFinitePowerJet_chain c amplitude hY order (b := b) ha
  constructor
  · intro k hk
    exact continuousOn_const.mul (hchain.continuous k hk)
  · intro k hk x hx
    exact (hchain.derivative k hk x hx).const_mul frequency

/-- Paper: b:sp-analytic. The actual
signed good cell gives the full derivative lower bound after the original
scale conversion, while the original coefficient cap gives its fixed
uniform upper bound. -/
theorem finitePowerFourierJet_good_signedBounds {s r k : ℕ}
    (c : ℝ) (amplitude : Fin s → ℝ) {Y W frequency alpha a b : ℝ}
    (hY : 0 < Y) (hW : 0 ≤ W) (hfrequency : 0 ≤ frequency) (hk : k ≤ r)
    (hamplitude : ∀ index, |amplitude index| ≤ W)
    (hscale : W / Y ^ k = Y ^ (-alpha))
    (index : FinitePowerSublevelIndex c amplitude k) (positive : Bool)
    (hgood : ∀ x ∈ Icc a b, x / Y ∈ finitePowerGoodCell c amplitude k 1 3
      (Y ^ (-(1 / 100 : ℝ)) * W) index positive) :
    SignedBoundsOn (finitePowerFourierJet c amplitude Y frequency k) (Ioo a b)
      (frequency * Y ^ (-alpha - 1 / 100))
      (frequency * finitePowerAllDerivativeUpperConstant c s r * Y ^ (-alpha)) := by
  have hgap : (Y ^ (-(1 / 100 : ℝ)) * W) / Y ^ k =
      Y ^ (-alpha - 1 / 100) := by
    calc
      _ = Y ^ (-(1 / 100 : ℝ)) * (W / Y ^ k) := by ring
      _ = Y ^ (-(1 / 100 : ℝ)) * Y ^ (-alpha) := by rw [hscale]
      _ = _ := by rw [← Real.rpow_add hY]; congr 1; ring
  have hupper (x : ℝ) (hx : x ∈ Ioo a b) :
      |finitePowerFourierJet c amplitude Y frequency k x| ≤
        frequency * finitePowerAllDerivativeUpperConstant c s r * Y ^ (-alpha) := by
    have hbox := (hgood x ⟨hx.1.le, hx.2.le⟩).1
    have hxlow : Y ≤ x := by
      simpa only [one_mul] using (le_div_iff₀ hY).mp hbox.1
    have hxhigh : x ≤ 3 * Y := (div_le_iff₀ hY).mp hbox.2
    have hbound := scaledFinitePowerJet_abs_bound_all c s r k hk amplitude
      hY hW hamplitude hxlow hxhigh
    have hscaled : finitePowerAllDerivativeUpperConstant c s r * W / Y ^ k =
        finitePowerAllDerivativeUpperConstant c s r * Y ^ (-alpha) := by
      rw [mul_div_assoc, hscale]
    rw [hscaled] at hbound
    rw [finitePowerFourierJet, abs_mul, abs_of_nonneg hfrequency]
    exact (mul_le_mul_of_nonneg_left hbound hfrequency).trans_eq (by ring)
  cases positive with
  | false =>
      right
      intro x hx
      have hsign : finitePowerJet c amplitude 0 k (x / Y) ≤
          -(Y ^ (-(1 / 100 : ℝ)) * W) := by
        have h := (hgood x ⟨hx.1.le, hx.2.le⟩).2.2
        exact (show finitePowerJet c amplitude 0 k (x / Y) <
          -(Y ^ (-(1 / 100 : ℝ)) * W) by
            simpa only [Bool.false_eq_true, ite_false] using h).le
      have hsign' := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hsign (pow_nonneg hY.le k)) hfrequency
      refine ⟨(abs_le.mp (hupper x hx)).1, ?_⟩
      simpa only [finitePowerFourierJet, scaledFinitePowerJet, neg_div, hgap, mul_neg]
        using hsign'
  | true =>
      left
      intro x hx
      have hsign : Y ^ (-(1 / 100 : ℝ)) * W ≤
          finitePowerJet c amplitude 0 k (x / Y) := by
        have h := (hgood x ⟨hx.1.le, hx.2.le⟩).2.2
        exact (show Y ^ (-(1 / 100 : ℝ)) * W <
          finitePowerJet c amplitude 0 k (x / Y) by
            simpa only [ite_true] using h).le
      have hsign' := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hsign (pow_nonneg hY.le k)) hfrequency
      refine ⟨?_, (abs_le.mp (hupper x hx)).2⟩
      simpa only [finitePowerFourierJet, scaledFinitePowerJet, hgap] using hsign'

/-- Paper: b:sp-analytic. The true
common root index proves monotonicity on each original good interval.
Both the spatial scale and the Fourier multiplier are transported with
their actual signs; monotonicity is not supplied as an assumption. -/
theorem finitePowerFourierJet_good_monotone {s k : ℕ}
    (c : ℝ) (amplitude : Fin s → ℝ) {Y frequency a b level : ℝ}
    (hY : 0 < Y) (hfrequency : 0 ≤ frequency) (hab : a ≤ b)
    (index : FinitePowerSublevelIndex c amplitude k) (positive : Bool)
    (hgood : ∀ x ∈ Icc a b,
      x / Y ∈ finitePowerGoodCell c amplitude k 1 3 level index positive) :
    MonotoneOn (finitePowerFourierJet c amplitude Y frequency k) (Ioo a b) ∨
      AntitoneOn (finitePowerFourierJet c amplitude Y frequency k) (Ioo a b) := by
  have hfirst := hgood a ⟨le_rfl, hab⟩
  have hroot (x : ℝ) (hx : x ∈ Icc (a / Y) (b / Y)) :
      Transfer.rootCellIndex (finitePowerRootCut c amplitude (k + 1)) x =
        Transfer.rootCellIndex (finitePowerRootCut c amplitude (k + 1)) (a / Y) := by
    have hxoriginal : Y * x ∈ Icc a b := by
      constructor
      · simpa only [mul_comm Y x] using (div_le_iff₀ hY).mp hx.1
      · simpa only [mul_comm Y x] using (le_div_iff₀ hY).mp hx.2
    have h := (hgood (Y * x) hxoriginal).2.1
    have hscaled : Y * x / Y = x := by field_simp [hY.ne']
    rw [hscaled] at h
    exact h.trans hfirst.2.1.symm
  have hmonotonicity := finitePowerJet_monotone_or_antitone_on_root_cell c amplitude 0 k
    (a := a / Y) (b := b / Y)
    (by simpa only [add_zero] using zero_lt_one.trans_le hfirst.1.1)
    (fun x hx => by simpa only [add_zero] using hroot x hx)
  have hscaled (x : ℝ) (hx : x ∈ Ioo a b) : x / Y ∈ Icc (a / Y) (b / Y) :=
    ⟨div_le_div_of_nonneg_right hx.1.le hY.le,
      div_le_div_of_nonneg_right hx.2.le hY.le⟩
  rcases hmonotonicity with hmono | hanti
  · left
    intro x hx y hy hxy
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right
        (hmono (hscaled x hx) (hscaled y hy) (div_le_div_of_nonneg_right hxy hY.le))
        (pow_nonneg hY.le k)) hfrequency
  · right
    intro x hx y hy hxy
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right
        (hanti (hscaled x hx) (hscaled y hy) (div_le_div_of_nonneg_right hxy hY.le))
        (pow_nonneg hY.le k)) hfrequency

/-- Paper: b:sp-analytic. Every actual
good interval for the derivative order selected by the original amplitude
has the full ten-kappa Fourier saving. One threshold precedes all amplitudes,
frequencies, root indices, signs, starts and lengths. The first derivative
case uses its genuine improved exponent and the original first derivative
test; all higher cases use the theorem for the original intervals. -/
theorem eventually_finitePower_good_interval_large (c : ℝ) (s r : ℕ) (hr : 2 ≤ r) :
    ∀ᶠ Y : ℝ in atTop, ∀ (amplitude : Fin s → ℝ) (W frequency : ℝ)
      (A : ℤ) (L : ℕ),
      Y ^ (1 / 2 : ℝ) < W → W ≤ Y ^ (r - 1) →
      (∀ index, |amplitude index| ≤ W) →
      1 ≤ frequency → frequency ≤ Y ^ (4 * largeDerivativeKappa r) →
      ∀ (index : FinitePowerSublevelIndex c amplitude (finitePowerDerivativeOrder Y W))
        (positive : Bool),
      (∀ x ∈ Icc (A : ℝ) ((A : ℝ) + L), x / Y ∈
        finitePowerGoodCell c amplitude (finitePowerDerivativeOrder Y W) 1 3
          (Y ^ (-(1 / 100 : ℝ)) * W) index positive) →
      ‖intervalSum A L
        (fun y => e (frequency * scaledFinitePowerJet c amplitude Y 0 (y : ℝ)))‖ ≤
        3 * Y ^ (1 - 10 * largeDerivativeKappa r) := by
  let C := finitePowerAllDerivativeUpperConstant c s r
  have hC : 0 < C := finitePowerAllDerivativeUpperConstant_pos c s r
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    eventual_firstDerivative_large_original_interval_tenKappa r hr C hC.le,
    eventual_largeDerivative_all_orders_tenKappa r C hC.le] with Y hY hfirst hhigher
  intro amplitude W frequency A L hWlower hWupper hamplitude hfrequency hfrequencyUpper
    index positive hgood
  have hYpos : 0 < Y := zero_lt_one.trans hY
  have hWpos : 0 < W := (Real.rpow_pos_of_pos hYpos (1 / 2 : ℝ)).trans hWlower
  have hfrequency0 : 0 ≤ frequency := zero_le_one.trans hfrequency
  let k := finitePowerDerivativeOrder Y W
  let alpha := finitePowerDerivativeAlpha Y W
  have horder := finitePowerDerivativeOrder_bounds_nat hr hY hWlower hWupper
  have hkone : 1 ≤ k := horder.1
  have hkmax : k ≤ r := horder.2.1
  have hscale := finitePowerDerivative_scale hY hWpos
  have hlength : (A : ℝ) ≤ (A : ℝ) + L := le_add_of_nonneg_right (Nat.cast_nonneg L)
  have hleft := (hgood A ⟨le_rfl, hlength⟩).1.1
  have hright := (hgood ((A : ℝ) + L) ⟨hlength, le_rfl⟩).1.2
  have hAlower : Y ≤ (A : ℝ) := by
    simpa only [one_mul] using (le_div_iff₀ hYpos).mp hleft
  have hApositive : 0 < (A : ℝ) := hYpos.trans_le hAlower
  have hLupper : (L : ℝ) ≤ 2 * Y := by
    have hAright := (div_le_iff₀ hYpos).mp hright
    linarith
  have hchain := finitePowerFourierJet_chain c amplitude hYpos frequency k
    (b := (A : ℝ) + L) hApositive
  have hb := finitePowerFourierJet_good_signedBounds c amplitude hYpos hWpos.le
    hfrequency0 horder.2.1 hamplitude hscale index positive hgood
  have hm := finitePowerFourierJet_good_monotone c amplitude hYpos hfrequency0
    hlength index positive hgood
  by_cases hk : k = 1
  · have halpha := finitePowerDerivativeAlpha_lt_half_of_order_one hY hWlower hk
    have hlower : frequency * Y ^ (-(51 / 100 : ℝ)) ≤
        frequency * Y ^ (-alpha - 1 / 100) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hY.le (by dsimp only [alpha]; linarith)) hfrequency0
    have hupper : frequency * C * Y ^ (-alpha) ≤
        frequency * C * Y ^ (-(1 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hY.le (by dsimp only [alpha]; linarith [horder.2.2.1]))
        (mul_nonneg hfrequency0 hC.le)
    have hb' : SignedBoundsOn (finitePowerFourierJet c amplitude Y frequency 1)
        (Ioo (A : ℝ) ((A : ℝ) + L))
        (frequency * Y ^ (-(51 / 100 : ℝ)))
        (frequency * C * Y ^ (-(1 / 4 : ℝ))) := by
      have hbk : SignedBoundsOn (finitePowerFourierJet c amplitude Y frequency 1)
          (Ioo (A : ℝ) ((A : ℝ) + L))
          (frequency * Y ^ (-alpha - 1 / 100))
          (frequency * C * Y ^ (-alpha)) := by
        simpa only [show finitePowerDerivativeOrder Y W = 1 from hk] using hb
      rcases hbk with hbk | hbk
      · left
        intro x hx
        exact ⟨hlower.trans (hbk x hx).1, (hbk x hx).2.trans hupper⟩
      · right
        intro x hx
        exact ⟨(neg_le_neg hupper).trans (hbk x hx).1,
          (hbk x hx).2.trans (neg_le_neg hlower)⟩
    have h := hfirst frequency A L (finitePowerFourierJet c amplitude Y frequency)
      hfrequency hfrequencyUpper (by simpa only [hk] using hchain) hb'
      (by simpa only [show finitePowerDerivativeOrder Y W = 1 from hk] using hm)
    change ‖intervalSum A L
      (fun y => e (frequency * scaledFinitePowerJet c amplitude Y 0 (y : ℝ)))‖ ≤ _ at h
    nlinarith [Real.rpow_nonneg hYpos.le (1 - 10 * largeDerivativeKappa r)]
  · have hk2 : 2 ≤ k := by omega
    have hrestore : k - 1 + 1 = k := by omega
    have h := hhigher (k - 1) (by omega) (by omega)
      alpha frequency A L (finitePowerFourierJet c amplitude Y frequency)
      horder.2.2.1 horder.2.2.2.le hfrequency hfrequencyUpper hLupper
      (by simpa only [hrestore] using hchain)
      (by simpa only [hrestore] using hb)
      (by simpa only [hrestore] using hm)
    simpa only [finitePowerFourierJet] using h

/-- Paper: b:sp-analytic. One fixed
root-cell budget covers every actual derivative order at most r. -/
def finitePowerLargeCellCount (s r : ℕ) : ℕ :=
  2 * ((r + 2) * (s - 1)) + 1

/-- Paper: b:sp-analytic. The actual
order-dependent root count is below the fixed original family budget. -/
theorem finitePowerLargeCellCount_bound (s r k : ℕ) (hk : k ≤ r) :
    2 * ((k + 2) * (s - 1)) + 1 ≤ finitePowerLargeCellCount s r := by
  unfold finitePowerLargeCellCount
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2
    (Nat.mul_le_mul_right (s - 1) (Nat.add_le_add_right hk 2))) 1

/-- Paper: b:sp-analytic. The finite
maximum reserve for the proved sublevel constants precedes every actual
amplitude, scale, chosen order and original interval. -/
def finitePowerAllSublevelConstant (c : ℝ) (s r : ℕ) : ℝ :=
  1 + ∑ k : Fin (r + 1),
    |((2 : ℝ) ^ r * finitePowerIntervalConstant c s k.val) ^ (1 / (r : ℝ))|

/-- Paper: b:sp-analytic. The fixed
sublevel reserve is positive without any moving input. -/
theorem finitePowerAllSublevelConstant_pos (c : ℝ) (s r : ℕ) :
    0 < finitePowerAllSublevelConstant c s r := by
  have hsum : 0 ≤ ∑ k : Fin (r + 1),
      |((2 : ℝ) ^ r * finitePowerIntervalConstant c s k.val) ^ (1 / (r : ℝ))| :=
    Finset.sum_nonneg (fun k _ => abs_nonneg _)
  unfold finitePowerAllSublevelConstant
  linarith

/-- Paper: b:sp-analytic. Every actual
sublevel diameter constant is below the already fixed finite reserve. -/
theorem finitePower_sublevel_constant_le_all (c : ℝ) (s r k : ℕ) (hk : k ≤ r) :
    ((2 : ℝ) ^ r * finitePowerIntervalConstant c s k) ^ (1 / (r : ℝ)) ≤
      finitePowerAllSublevelConstant c s r := by
  have hsingle :
      |((2 : ℝ) ^ r * finitePowerIntervalConstant c s k) ^ (1 / (r : ℝ))| ≤
      ∑ j : Fin (r + 1),
        |((2 : ℝ) ^ r * finitePowerIntervalConstant c s j.val) ^ (1 / (r : ℝ))| := by
    let idx : Fin (r + 1) := ⟨k, by omega⟩
    have hidx : idx.val = k := rfl
    rw [← hidx]
    exact Finset.single_le_sum
      (f := fun j : Fin (r + 1) =>
        |((2 : ℝ) ^ r * finitePowerIntervalConstant c s j.val) ^ (1 / (r : ℝ))|)
      (fun j _ => abs_nonneg _)
      (Finset.mem_univ idx)
  have h := (le_abs_self _).trans hsingle
  unfold finitePowerAllSublevelConstant
  linarith

/-- Paper: b:sp-analytic. The original
ten-kappa gain fits inside the proved bad-center exponent reserve. -/
theorem finitePower_large_saving_bounds {r : ℕ} (hr : 2 ≤ r) :
    0 < 10 * largeDerivativeKappa r ∧
      10 * largeDerivativeKappa r ≤ 1 / (100 * (r : ℝ)) ∧
      0 ≤ 1 - 10 * largeDerivativeKappa r := by
  have hrReal : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hpow : (1 : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) := by
    exact_mod_cast one_le_pow₀ (by decide : (1 : ℕ) ≤ 2) (n := r)
  have hpowPos : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := zero_lt_one.trans_le hpow
  have hmargin := largeDerivative_exponent_margins
    (n := 1) (by omega) (by omega : 1 ≤ r) false
  have hk : 0 < largeDerivativeKappa r := hmargin.2.1
  refine ⟨mul_pos (by norm_num) hk, ?_, by linarith [hmargin.2.2.1]⟩
  calc
    10 * largeDerivativeKappa r =
        1 / (100 * (r : ℝ) * ((2 ^ r : ℕ) : ℝ)) := by
      unfold largeDerivativeKappa
      field_simp [hrReal.ne', hpowPos.ne']
      ring
    _ ≤ 1 / (100 * (r : ℝ)) :=
      one_div_le_one_div_of_le (by positivity)
        (by simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 100 * (r : ℝ)))

/-- Paper: b:sp-analytic. The actual
sublevel set at `Y^(-1/100) * W` has a fixed original-scale bad-center
budget. The supplied maximum is an attained coefficient amplitude. -/
theorem finitePower_bad_centers_large_bound {c : ℝ}
    (hc : c ∉ Set.range (Int.cast : ℤ → ℝ)) {s r : ℕ}
    (hs : 1 ≤ s) (hsr : s ≤ r) (hr : 2 ≤ r)
    (amplitude : Fin s → ℝ) (k : ℕ) (hk : k ≤ r) {Y W : ℝ}
    (hY : 1 ≤ Y) (hW : 0 < W) (hmaximum : ∃ index, |amplitude index| = W)
    (sample : Finset ℤ)
    (hbox : ∀ n ∈ sample, (n : ℝ) / Y ∈ Icc (1 : ℝ) 3) :
    ((finitePowerBadCenters c amplitude k sample Y
      (Y ^ (-(1 / 100 : ℝ)) * W)).card : ℝ) ≤
      (finitePowerLargeCellCount s r : ℝ) * (finitePowerAllSublevelConstant c s r + 1) *
        Y ^ (1 - 10 * largeDerivativeKappa r) := by
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hbudget := finitePower_large_saving_bounds hr
  have hB := finitePowerAllSublevelConstant_pos c s r
  have hpowerOne : 1 ≤ Y ^ (1 - 10 * largeDerivativeKappa r) :=
    Real.one_le_rpow hY hbudget.2.2
  have hw : 0 ≤ Y ^ (-(1 / 100 : ℝ)) := Real.rpow_nonneg hYpos.le _
  have hroot : (Y ^ (-(1 / 100 : ℝ))) ^ (1 / (r : ℝ)) ≤
      Y ^ (-(10 * largeDerivativeKappa r)) := by
    rw [← Real.rpow_mul hYpos.le]
    apply Real.rpow_le_rpow_of_exponent_le hY
    have heq : (-(1 / 100 : ℝ)) * (1 / (r : ℝ)) = -(1 / (100 * (r : ℝ))) := by ring
    rw [heq]
    exact neg_le_neg hbudget.2.1
  have hdiameter :
      ((2 : ℝ) ^ r * finitePowerIntervalConstant c s k) ^ (1 / (r : ℝ)) *
        (Y ^ (-(1 / 100 : ℝ))) ^ (1 / (r : ℝ)) ≤
      finitePowerAllSublevelConstant c s r * Y ^ (-(10 * largeDerivativeKappa r)) :=
    mul_le_mul (finitePower_sublevel_constant_le_all c s r k hk) hroot
      (Real.rpow_nonneg hw _) hB.le
  have hscaled : Y * (finitePowerAllSublevelConstant c s r *
      Y ^ (-(10 * largeDerivativeKappa r))) =
      finitePowerAllSublevelConstant c s r * Y ^ (1 - 10 * largeDerivativeKappa r) := by
    calc
      _ = finitePowerAllSublevelConstant c s r * (Y ^ (1 : ℝ) *
          Y ^ (-(10 * largeDerivativeKappa r))) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hYpos]; congr 2
  have hcell : Y *
      (((2 : ℝ) ^ r * finitePowerIntervalConstant c s k) ^ (1 / (r : ℝ)) *
        (Y ^ (-(1 / 100 : ℝ))) ^ (1 / (r : ℝ))) + 1 ≤
      (finitePowerAllSublevelConstant c s r + 1) *
        Y ^ (1 - 10 * largeDerivativeKappa r) := by
    calc
      _ ≤ Y * (finitePowerAllSublevelConstant c s r *
          Y ^ (-(10 * largeDerivativeKappa r))) +
          Y ^ (1 - 10 * largeDerivativeKappa r) :=
        add_le_add (mul_le_mul_of_nonneg_left hdiameter hYpos.le) hpowerOne
      _ = _ := by rw [hscaled]; ring
  have hcount : ((2 * ((k + 2) * (s - 1)) + 1 : ℕ) : ℝ) ≤
      (finitePowerLargeCellCount s r : ℝ) := by
    exact_mod_cast finitePowerLargeCellCount_bound s r k hk
  have hconstant := finitePowerIntervalConstant_pos hc hs k
  have hcounting := finitePower_bad_centers_card_le hc hs hsr amplitude k hW hw
    hmaximum sample hYpos hbox
  apply hcounting.trans
  calc
    _ ≤ (finitePowerLargeCellCount s r : ℝ) *
        ((finitePowerAllSublevelConstant c s r + 1) *
          Y ^ (1 - 10 * largeDerivativeKappa r)) :=
      mul_le_mul hcount hcell (by positivity) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- The complete fixed constant for all genuine large-amplitude intervals. -/
def finitePowerLargeAmplitudeConstant (c : ℝ) (s r : ℕ) : ℝ :=
  (finitePowerLargeCellCount s r : ℝ) * (finitePowerAllSublevelConstant c s r + 9)

/-- Paper: b:sp-analytic. The final
original-sum constant is positive and fixed before all moving data. -/
theorem finitePowerLargeAmplitudeConstant_pos (c : ℝ) (s r : ℕ) :
    0 < finitePowerLargeAmplitudeConstant c s r := by
  have hcount : 0 < finitePowerLargeCellCount s r := by
    unfold finitePowerLargeCellCount
    omega
  have hconstant := finitePowerAllSublevelConstant_pos c s r
  unfold finitePowerLargeAmplitudeConstant
  exact mul_pos (by exact_mod_cast hcount) (by linarith)

/-- Paper: b:sp-analytic. The actual
finite power combination has a large-amplitude saving on every original
integer interval inside `[Y,3Y]`. Its attained coefficient maximum chooses
the genuine derivative order. The proof sums the actual disjoint good
pieces and the proved original bad-center count, retaining their final
endpoints. -/
theorem eventually_finitePower_large_amplitude_sum {c : ℝ}
    (hc : c ∉ Set.range (Int.cast : ℤ → ℝ)) (s r : ℕ)
    (hs : 1 ≤ s) (hsr : s ≤ r) (hr : 2 ≤ r) :
    ∀ᶠ Y : ℝ in atTop, ∀ (amplitude : Fin s → ℝ) (W frequency : ℝ)
      (A : ℤ) (L : ℕ),
      Y ^ (1 / 2 : ℝ) < W → W ≤ Y ^ (r - 1) →
      (∀ index, |amplitude index| ≤ W) → (∃ index, |amplitude index| = W) →
      1 ≤ frequency → frequency ≤ Y ^ (4 * largeDerivativeKappa r) →
      Y ≤ (A : ℝ) → (A : ℝ) + L ≤ 3 * Y →
      ‖intervalSum A L
        (fun y => e (frequency * scaledFinitePowerJet c amplitude Y 0 (y : ℝ)))‖ ≤
        finitePowerLargeAmplitudeConstant c s r *
          Y ^ (1 - 10 * largeDerivativeKappa r) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    eventually_finitePower_good_interval_large c s r hr] with Y hY hlocal
  intro amplitude W frequency A L hWlower hWupper hamplitude hmaximum
    hfrequency hfrequencyUpper hAlower hAright
  have hYpos : 0 < Y := zero_lt_one.trans hY
  have hWpos : 0 < W := (Real.rpow_pos_of_pos hYpos (1 / 2 : ℝ)).trans hWlower
  let k := finitePowerDerivativeOrder Y W
  let level := Y ^ (-(1 / 100 : ℝ)) * W
  let sample : Finset ℤ := Finset.Ico A (A + (L : ℤ))
  let value : ℤ → ℂ :=
    fun y => e (frequency * scaledFinitePowerJet c amplitude Y 0 (y : ℝ))
  have horder := finitePowerDerivativeOrder_bounds_nat hr hY hWlower hWupper
  have hk : k ≤ r := horder.2.1
  have hlevel : 0 ≤ level := mul_nonneg (Real.rpow_nonneg hYpos.le _) hWpos.le
  have hbox : ∀ n ∈ sample, (n : ℝ) / Y ∈ Icc (1 : ℝ) 3 := by
    intro n hn
    have hninterval := Finset.mem_Ico.mp hn
    have hnlow : (A : ℝ) ≤ n := by exact_mod_cast hninterval.1
    have hnhigh : (n : ℝ) ≤ ((A + (L : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast hninterval.2.le
    rw [Int.cast_add, Int.cast_natCast] at hnhigh
    constructor
    · apply (le_div_iff₀ hYpos).mpr
      simpa only [one_mul] using hAlower.trans hnlow
    · exact (div_le_iff₀ hYpos).mpr (hnhigh.trans hAright)
  have hsample : Set.OrdConnected (sample : Set ℤ) := integer_original_ordConnected A L
  have hpowerOne : 1 ≤ Y ^ (1 - 10 * largeDerivativeKappa r) :=
    Real.one_le_rpow hY.le (finitePower_large_saving_bounds hr).2.2
  have hbadCount := finitePower_bad_centers_large_bound hc hs hsr hr amplitude k hk
    hY.le hWpos hmaximum sample hbox
  have hbadNorm : ‖∑ n ∈ finitePowerBadCenters c amplitude k sample Y level, value n‖ ≤
      (finitePowerLargeCellCount s r : ℝ) * (finitePowerAllSublevelConstant c s r + 1) *
        Y ^ (1 - 10 * largeDerivativeKappa r) := by
    calc
      _ ≤ ∑ n ∈ finitePowerBadCenters c amplitude k sample Y level, ‖value n‖ :=
        norm_sum_le _ _
      _ = ((finitePowerBadCenters c amplitude k sample Y level).card : ℝ) := by
        simp only [value, norm_e, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ _ := hbadCount
  have hgoodPiece (index : FinitePowerGoodIndex c amplitude k) :
      ‖∑ n ∈ finitePowerGoodCenters c amplitude k sample Y level index, value n‖ ≤
        4 * Y ^ (1 - 10 * largeDerivativeKappa r) := by
    by_cases hnonempty : (finitePowerGoodCenters c amplitude k sample Y level index).Nonempty
    · obtain ⟨first, last, hfirstLast, hpiece, hcell⟩ :=
        finitePowerGoodCenters_interval_data c amplitude k sample hYpos level index
          hsample hnonempty
      have hdomain : ∀ x ∈ Icc (first : ℝ)
          ((first : ℝ) + ((last - first).toNat : ℝ)), x / Y ∈
          finitePowerGoodCell c amplitude k 1 3 level index.2 index.1 := by
        intro x hx
        exact hcell x (by
          simpa only [integer_span_toNat_real_end first last hfirstLast] using hx)
      have hcentral := hlocal amplitude W frequency first (last - first).toNat
        hWlower hWupper hamplitude hfrequency hfrequencyUpper index.2 index.1 hdomain
      have hlastNorm : ‖value last‖ = 1 := by simp only [value, norm_e]
      rw [hpiece, integer_Icc_sum_eq_intervalSum_add_last first last hfirstLast value]
      calc
        _ ≤ ‖intervalSum first (last - first).toNat value‖ + ‖value last‖ :=
          norm_add_le _ _
        _ ≤ 3 * Y ^ (1 - 10 * largeDerivativeKappa r) + 1 :=
          add_le_add hcentral hlastNorm.le
        _ ≤ _ := by linarith
    · have hempty : finitePowerGoodCenters c amplitude k sample Y level index = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hnonempty
      rw [hempty]
      simp only [Finset.sum_empty, norm_zero]
      positivity
  have hindexCountNat : Fintype.card (FinitePowerGoodIndex c amplitude k) ≤
      2 * finitePowerLargeCellCount s r :=
    (finitePowerGoodIndex_card_le c amplitude k).trans
      (Nat.mul_le_mul_left 2 (finitePowerLargeCellCount_bound s r k hk))
  have hindexCount : (Fintype.card (FinitePowerGoodIndex c amplitude k) : ℝ) ≤
      2 * (finitePowerLargeCellCount s r : ℝ) := by exact_mod_cast hindexCountNat
  have hgoodNorm : ‖∑ index : FinitePowerGoodIndex c amplitude k,
      ∑ n ∈ finitePowerGoodCenters c amplitude k sample Y level index, value n‖ ≤
      (2 * (finitePowerLargeCellCount s r : ℝ)) *
        (4 * Y ^ (1 - 10 * largeDerivativeKappa r)) := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _index : FinitePowerGoodIndex c amplitude k,
          4 * Y ^ (1 - 10 * largeDerivativeKappa r) :=
        Finset.sum_le_sum (fun index _ => hgoodPiece index)
      _ = (Fintype.card (FinitePowerGoodIndex c amplitude k) : ℝ) *
          (4 * Y ^ (1 - 10 * largeDerivativeKappa r)) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hindexCount (by positivity)
  change ‖intervalSum A L value‖ ≤ _
  rw [finitePower_original_intervalSum_eq_bad_good c amplitude k A L Y hlevel hbox value]
  calc
    _ ≤ ‖∑ n ∈ finitePowerBadCenters c amplitude k sample Y level, value n‖ +
        ‖∑ index : FinitePowerGoodIndex c amplitude k,
          ∑ n ∈ finitePowerGoodCenters c amplitude k sample Y level index, value n‖ :=
      norm_add_le _ _
    _ ≤ (finitePowerLargeCellCount s r : ℝ) * (finitePowerAllSublevelConstant c s r + 1) *
        Y ^ (1 - 10 * largeDerivativeKappa r) +
        (2 * (finitePowerLargeCellCount s r : ℝ)) *
          (4 * Y ^ (1 - 10 * largeDerivativeKappa r)) :=
      add_le_add hbadNorm hgoodNorm
    _ = _ := by unfold finitePowerLargeAmplitudeConstant; ring

/-- Paper: b:sp-analytic. In particular,
every positive original integer Fourier mode below the paper's cutoff
has the same fixed large-amplitude original-sum saving. -/
theorem eventually_finitePower_large_integer_fourier {c : ℝ}
    (hc : c ∉ Set.range (Int.cast : ℤ → ℝ)) (s r : ℕ)
    (hs : 1 ≤ s) (hsr : s ≤ r) (hr : 2 ≤ r) :
    ∀ᶠ Y : ℝ in atTop, ∀ (amplitude : Fin s → ℝ) (W : ℝ) (frequency : ℤ)
      (A : ℤ) (L : ℕ),
      Y ^ (1 / 2 : ℝ) < W → W ≤ Y ^ (r - 1) →
      (∀ index, |amplitude index| ≤ W) → (∃ index, |amplitude index| = W) →
      1 ≤ frequency → (frequency : ℝ) ≤ Y ^ (4 * largeDerivativeKappa r) →
      Y ≤ (A : ℝ) → (A : ℝ) + L ≤ 3 * Y →
      ‖intervalSum A L
        (fun y => e ((frequency : ℝ) * scaledFinitePowerJet c amplitude Y 0 (y : ℝ)))‖ ≤
        finitePowerLargeAmplitudeConstant c s r *
          Y ^ (1 - 10 * largeDerivativeKappa r) := by
  filter_upwards [eventually_finitePower_large_amplitude_sum hc s r hs hsr hr] with Y hY
  intro amplitude W frequency A L hWlower hWupper hamplitude hmaximum
    hfrequency hfrequencyUpper hAlower hAright
  exact hY amplitude W (frequency : ℝ) A L hWlower hWupper hamplitude hmaximum
    (by exact_mod_cast hfrequency) hfrequencyUpper hAlower hAright

end GelfondSarnak.PowerTransfer
