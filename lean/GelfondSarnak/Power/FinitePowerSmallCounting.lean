import GelfondSarnak.Power.FinitePowerSmallAmplitude
import GelfondSarnak.Power.FinitePowerGoodIntervals
import GelfondSarnak.Power.SmallAmplitudeBudgets

/-! # The actual small-amplitude finite-power count

The original integer sample is partitioned by its true first-derivative
root cells. Bad centers use the proved sublevel diameter. Each nonempty
good piece is counted on its genuine minimum-to-maximum real interval.
All counts retain the ambient denominator `Y`, and all constants precede
the actual amplitudes, sample, scale and small exponent.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Set
open scoped BigOperators

namespace GelfondSarnak.PowerTransfer

/-- The fixed constant for the actual small-amplitude count. -/
def finitePowerSmallCountConstant (c : ℝ) (s r : ℕ) : ℝ :=
  let cells : ℝ := (2 * (3 * (s - 1)) + 1 : ℕ)
  let diameter := ((2 : ℝ) ^ r * finitePowerIntervalConstant c s 1) ^ (1 / (r : ℝ))
  cells * (diameter + 1) + 2 * cells * (6 * (2 * finitePowerDerivativeUpperConstant c s 1 + 3))

/-- Paper: b:sp-analytic. Every original event count is bounded
by the actual bad population and the event counts on its disjoint good
pieces. The event itself is unchanged throughout the exact partition. -/
theorem finitePower_event_count_le_bad_good {s : ℕ} (c : ℝ)
    (amplitude : Fin s → ℝ) (k : ℕ) (sample : Finset ℤ) (Y : ℝ)
    {level : ℝ} (hlevel : 0 ≤ level)
    (hbox : ∀ n ∈ sample, (n : ℝ) / Y ∈ Icc (1 : ℝ) 3)
    (event : ℤ → Prop) :
    (sample.filter event).card ≤
      (finitePowerBadCenters c amplitude k sample Y level).card +
        ∑ index : FinitePowerGoodIndex c amplitude k,
          ((finitePowerGoodCenters c amplitude k sample Y level index).filter event).card := by
  have hsplit : (sample.filter event).card =
      ((finitePowerBadCenters c amplitude k sample Y level).filter event).card +
        ∑ index : FinitePowerGoodIndex c amplitude k,
          ((finitePowerGoodCenters c amplitude k sample Y level index).filter event).card := by
    simpa only [Finset.sum_boole, Nat.cast_id] using
      sum_finitePower_bad_good c amplitude k sample Y hlevel hbox
        (fun n => if event n then (1 : ℕ) else 0)
  rw [hsplit]
  exact Nat.add_le_add_right (Finset.card_filter_le _ _) _

/-- Paper: b:sp-analytic. In the genuine
small-amplitude range, the original finite-power phase has the stated
near-integer saving on any original integer interval inside `[Y,3Y]`.
Its constant is independent of amplitudes, scale, interval and `tau`. -/
theorem finitePower_small_amplitude_near_integer_count {c : ℝ}
    (hc : c ∉ Set.range (Int.cast : ℤ → ℝ)) {s r : ℕ}
    (hs : 1 ≤ s) (hsr : s ≤ r) (amplitude : Fin s → ℝ)
    (sample : Finset ℤ) (horiginal : Set.OrdConnected (sample : Set ℤ))
    {Y W tau : ℝ} (hY : 1 ≤ Y) (htau : 0 < tau) (htauUpper : tau ≤ 1)
    (hWlower : Y ^ (-(tau / 3)) ≤ W) (hWupper : W ≤ Y ^ (1 / 2 : ℝ))
    (hamplitude : ∀ index, |amplitude index| ≤ W)
    (hmaximum : ∃ index, |amplitude index| = W)
    (hbox : ∀ n ∈ sample, (n : ℝ) / Y ∈ Icc (1 : ℝ) 3) :
    ((sample.filter (fun n : ℤ =>
      circleNorm (scaledFinitePowerJet c amplitude Y 0 n) ≤ Y ^ (-tau))).card : ℝ) / Y ≤
        finitePowerSmallCountConstant c s r * Y ^ (-(tau / (4 * (r : ℝ)))) := by
  let w := Y ^ (-(tau / 4))
  let eta := Y ^ (-tau)
  let saving := Y ^ (-(tau / (4 * (r : ℝ))))
  let cells : ℝ := (2 * (3 * (s - 1)) + 1 : ℕ)
  let diameter := ((2 : ℝ) ^ r * finitePowerIntervalConstant c s 1) ^ (1 / (r : ℝ))
  let C := finitePowerDerivativeUpperConstant c s 1
  let event : ℤ → Prop := fun n => circleNorm (scaledFinitePowerJet c amplitude Y 0 n) ≤ eta
  have hr : 1 ≤ r := hs.trans hsr
  have hrreal : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hrpos : (0 : ℝ) < r := by linarith
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hWpos : 0 < W := (Real.rpow_pos_of_pos hYpos _).trans_le hWlower
  have hwpos : 0 < w := Real.rpow_pos_of_pos hYpos _
  have heta : 0 ≤ eta := Real.rpow_nonneg hYpos.le _
  have hsaving : 0 ≤ saving := Real.rpow_nonneg hYpos.le _
  have hC : 0 < C := finitePowerDerivativeUpperConstant_pos c s 1
  have hcells : 0 ≤ cells := by positivity
  have hroot : w ^ (1 / (r : ℝ)) = saving := by
    dsimp [w, saving]
    rw [← Real.rpow_mul hYpos.le]
    congr 1
    field_simp
  have hdelta : tau / (4 * (r : ℝ)) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * (r : ℝ))).mpr
    nlinarith
  have hinverse : 1 / Y ≤ saving := by
    calc
      _ = Y ^ (-1 : ℝ) := by rw [Real.rpow_neg hYpos.le, Real.rpow_one, one_div]
      _ ≤ saving := Real.rpow_le_rpow_of_exponent_le hY (by linarith)
  have hbad :
      ((finitePowerBadCenters c amplitude 1 sample Y (w * W)).card : ℝ) / Y ≤
        cells * (diameter + 1) * saving := by
    have hraw := finitePower_bad_centers_card_le hc hs hsr amplitude 1 hWpos hwpos.le
      hmaximum sample hYpos hbox
    have hraw' :
        ((finitePowerBadCenters c amplitude 1 sample Y (w * W)).card : ℝ) ≤
          cells * (Y * (diameter * saving) + 1) := by
      simpa only [hroot] using hraw
    calc
      _ ≤ (cells * (Y * (diameter * saving) + 1)) / Y :=
        div_le_div_of_nonneg_right hraw' hYpos.le
      _ = cells * (diameter * saving + 1 / Y) := by
        field_simp [hYpos.ne']
      _ ≤ cells * (diameter * saving + saving) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hinverse) hcells
      _ = _ := by ring
  have hgood (index : FinitePowerGoodIndex c amplitude 1) :
      (((finitePowerGoodCenters c amplitude 1 sample Y (w * W) index).filter event).card : ℝ) / Y ≤
        6 * (2 * C + 3) * saving := by
    let piece := finitePowerGoodCenters c amplitude 1 sample Y (w * W) index
    by_cases hnonempty : piece.Nonempty
    · obtain ⟨first, last, horder, hpiece, hreal⟩ :=
        finitePowerGoodCenters_interval_data c amplitude 1 sample hYpos (w * W)
          index horiginal hnonempty
      have hinterval : (first : ℝ) ≤ last := by exact_mod_cast horder
      have hsample : ∀ n ∈ piece, (n : ℝ) ∈ Icc (first : ℝ) (last : ℝ) := by
        intro n hn
        dsimp only [piece] at hn
        rw [hpiece] at hn
        have hn' := Finset.mem_Icc.mp hn
        exact ⟨by exact_mod_cast hn'.1, by exact_mod_cast hn'.2⟩
      have hfirstBox := (hreal first ⟨le_rfl, hinterval⟩).1
      have hlastBox := (hreal last ⟨hinterval, le_rfl⟩).1
      have hfirstY : Y ≤ (first : ℝ) := by
        simpa only [one_mul] using (le_div_iff₀ hYpos).mp hfirstBox.1
      have hlastY : (last : ℝ) ≤ 3 * Y := (div_le_iff₀ hYpos).mp hlastBox.2
      have hspan0 : 0 ≤ (last : ℝ) - first := sub_nonneg.mpr hinterval
      have hspan : (last : ℝ) - first ≤ 2 * Y := by linarith
      have hcount := finitePower_good_piece_near_integer_count c amplitude piece
        hYpos hWpos hwpos heta hinterval hamplitude hsample index.2 index.1 hreal
      exact (div_le_div_of_nonneg_right hcount hYpos.le).trans
        (smallAmplitude_rpow_budget hr hY htau htauUpper hC.le
          hWlower hWupper hspan0 hspan)
    · have hempty : piece = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnonempty
      change (((piece.filter event).card : ℝ) / Y) ≤ _
      rw [hempty]
      simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero, zero_div]
      positivity
  have hgoodCard : (Fintype.card (FinitePowerGoodIndex c amplitude 1) : ℝ) ≤ 2 * cells := by
    have hbound : Fintype.card (FinitePowerGoodIndex c amplitude 1) ≤
        2 * (2 * (3 * (s - 1)) + 1) := by
      simpa only [show 1 + 2 = 3 by norm_num] using finitePowerGoodIndex_card_le c amplitude 1
    dsimp only [cells]
    exact_mod_cast hbound
  have hcount := finitePower_event_count_le_bad_good c amplitude 1 sample Y
    (mul_nonneg hwpos.le hWpos.le) hbox event
  have hcountReal : ((sample.filter event).card : ℝ) ≤
      ((finitePowerBadCenters c amplitude 1 sample Y (w * W)).card : ℝ) +
        ∑ index : FinitePowerGoodIndex c amplitude 1,
          (((finitePowerGoodCenters c amplitude 1 sample Y (w * W) index).filter event).card : ℝ) := by
    exact_mod_cast hcount
  calc
    _ ≤ (((finitePowerBadCenters c amplitude 1 sample Y (w * W)).card : ℝ) +
        ∑ index : FinitePowerGoodIndex c amplitude 1,
          (((finitePowerGoodCenters c amplitude 1 sample Y (w * W) index).filter event).card : ℝ)) / Y :=
      div_le_div_of_nonneg_right hcountReal hYpos.le
    _ = ((finitePowerBadCenters c amplitude 1 sample Y (w * W)).card : ℝ) / Y +
        ∑ index : FinitePowerGoodIndex c amplitude 1,
          (((finitePowerGoodCenters c amplitude 1 sample Y (w * W) index).filter event).card : ℝ) / Y := by
      rw [add_div, Finset.sum_div]
    _ ≤ cells * (diameter + 1) * saving +
        ∑ _index : FinitePowerGoodIndex c amplitude 1, (6 * (2 * C + 3) * saving) :=
      add_le_add hbad (Finset.sum_le_sum (fun index _ => hgood index))
    _ = cells * (diameter + 1) * saving +
        (Fintype.card (FinitePowerGoodIndex c amplitude 1) : ℝ) * (6 * (2 * C + 3) * saving) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ cells * (diameter + 1) * saving + 2 * cells * (6 * (2 * C + 3) * saving) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hgoodCard (by positivity))
    _ = _ := by
      dsimp [finitePowerSmallCountConstant, cells, diameter, C, saving]
      ring

end GelfondSarnak.PowerTransfer
