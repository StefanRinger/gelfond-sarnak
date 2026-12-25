import GelfondSarnak.Power.LargeAmplitudeParameters

/-! # Uniform cancellation from actual large-amplitude derivative bounds

The threshold is chosen before the moving derivative exponent, amplitude,
phase and interval. Only verified derivative chains, signed derivative
bounds and monotonicity are hypotheses.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Filter Set

namespace GelfondSarnak.PowerTransfer

/-- Paper: b:sp-analytic. The actual rounded drawing scale makes
the highest derivative small, uniformly in the full moving amplitude band. -/
theorem eventual_largeDerivative_multiplier {r n : ℕ}
    (hn : 1 ≤ n) (hnr : n ≤ r) (high : Bool) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ alpha amplitude : ℝ,
      largeDerivativeAlphaLower high ≤ alpha →
      0 ≤ amplitude → amplitude ≤ Y ^ (4 * largeDerivativeKappa r) →
      (⌊Y ^ largeDerivativeStepExponent n high⌋₊ : ℝ) ^ n *
        (amplitude * C * Y ^ (-alpha)) ≤ 1 / 2 := by
  have hm := largeDerivative_exponent_margins hn hnr high
  have he := (largeDerivative_exponent_identities hn high).1
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Parameters.eventually_const_mul_rpow_le (2 * C)
      (by norm_num : -(1 / 10 : ℝ) < 0)] with Y hY hconstant
  intro alpha amplitude halpha hamp0 hamp
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hfloor : (⌊Y ^ largeDerivativeStepExponent n high⌋₊ : ℝ) ≤
      Y ^ largeDerivativeStepExponent n high :=
    Nat.floor_le (Real.rpow_nonneg hYpos.le _)
  have hupper : Y ^ (-alpha) ≤ Y ^ (-largeDerivativeAlphaLower high) :=
    Real.rpow_le_rpow_of_exponent_le hY (by linarith)
  have hproduct := mul_le_mul
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hfloor n)
    (mul_le_mul (mul_le_mul_of_nonneg_right hamp hC) hupper
      (Real.rpow_nonneg hYpos.le _) (by positivity))
    (by positivity : 0 ≤ amplitude * C * Y ^ (-alpha))
    (pow_nonneg (Real.rpow_nonneg hYpos.le _) n)
  have heq : (Y ^ largeDerivativeStepExponent n high) ^ n *
      (Y ^ (4 * largeDerivativeKappa r) * C *
        Y ^ (-largeDerivativeAlphaLower high)) =
      C * Y ^ (-1 / 8 + 4 * largeDerivativeKappa r) := by
    calc
      _ = C * ((Y ^ largeDerivativeStepExponent n high) ^ n *
          Y ^ (4 * largeDerivativeKappa r) *
            Y ^ (-largeDerivativeAlphaLower high)) := by ring
      _ = _ := by
        rw [Parameters.rpow_nat_power hYpos.le, ← Real.rpow_add hYpos,
          ← Real.rpow_add hYpos]
        congr 2
        linarith
  rw [heq] at hproduct
  have hsmall : C * Y ^ (-1 / 8 + 4 * largeDerivativeKappa r) ≤
      C * Y ^ (-(1 / 10 : ℝ)) :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hY (by linarith [hm.2.2.1])) hC
  rw [Real.rpow_zero] at hconstant
  nlinarith only [hproduct, hsmall, hconstant]

/-- Paper: b:sp-analytic. All three original finite errors have
the common positive saving before any amplitude or long interval is chosen. -/
theorem eventual_largeDerivative_error_with_gain {n : ℕ}
    (hn : 1 ≤ n) (high : Bool) (gain : ℝ)
    (hfirst : gain * ((2 ^ n : ℕ) : ℝ) < largeDerivativeSmallExponent n)
    (hsecond : gain * ((2 ^ n : ℕ) : ℝ) < largeDerivativeStepExponent n high)
    (hthird : gain * ((2 ^ n : ℕ) : ℝ) < 99 / 100 - largeDerivativeStepExponent n high)
    (hfourth : gain * ((2 ^ n : ℕ) : ℝ) < 99 / 100 +
      (largeDerivativeStepExponent n high - largeDerivativeSmallExponent n) * n -
      1 / 5 + (-largeDerivativeAlphaUpper high - 1 / 100)) :
    ∀ᶠ Y : ℝ in atTop, ∀ (L : ℕ) (amplitude : ℝ),
      Y ^ (99 / 100 : ℝ) ≤ L → 1 ≤ amplitude →
      (n : ℝ) * ((2 * Y ^
          (largeDerivativeStepExponent n high - largeDerivativeSmallExponent n) + 1) /
        (⌊Y ^ largeDerivativeStepExponent n high⌋₊ : ℝ)) +
        vdError n ⌊Y ^ largeDerivativeStepExponent n high⌋₊ L +
        1 / ((L : ℝ) *
          ((Y ^ (largeDerivativeStepExponent n high - largeDerivativeSmallExponent n)) ^ n *
            (amplitude * Y ^ (-largeDerivativeAlphaUpper high - 1 / 100)))) ≤
        (Y ^ (-gain)) ^ (2 ^ n) := by
  have hh := (largeDerivative_step_bounds hn high).1
  have hevent := eventual_higher_derivative_error n hh (by norm_num : (0 : ℝ) < 1)
    hfirst hsecond hthird hfourth
  filter_upwards [eventually_ge_atTop (1 : ℝ), hevent] with Y hY herror
  intro L amplitude hL hamp
  have hlow : Y ^ (-(1 / 5 : ℝ)) ≤ |amplitude| := by
    calc
      _ ≤ Y ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
      _ = 1 := Real.rpow_zero Y
      _ ≤ |amplitude| := hamp.trans (le_abs_self _)
  simpa only [abs_of_nonneg (zero_le_one.trans hamp), mul_one] using
    herror L amplitude hL hlow

/-- Paper: b:sp-analytic. All three original finite errors have
the common positive saving before any amplitude or long interval is chosen. -/
theorem eventual_largeDerivative_error {r n : ℕ}
    (hn : 1 ≤ n) (hnr : n ≤ r) (high : Bool) :
    ∀ᶠ Y : ℝ in atTop, ∀ (L : ℕ) (amplitude : ℝ),
      Y ^ (99 / 100 : ℝ) ≤ L → 1 ≤ amplitude →
      (n : ℝ) * ((2 * Y ^
          (largeDerivativeStepExponent n high - largeDerivativeSmallExponent n) + 1) /
        (⌊Y ^ largeDerivativeStepExponent n high⌋₊ : ℝ)) +
        vdError n ⌊Y ^ largeDerivativeStepExponent n high⌋₊ L +
        1 / ((L : ℝ) *
          ((Y ^ (largeDerivativeStepExponent n high - largeDerivativeSmallExponent n)) ^ n *
            (amplitude * Y ^ (-largeDerivativeAlphaUpper high - 1 / 100)))) ≤
        (Y ^ (-largeDerivativeKappa r)) ^ (2 ^ n) := by
  obtain ⟨_, _, _, hfirst, hsecond, hthird, hfourth⟩ :=
    largeDerivative_exponent_margins hn hnr high
  exact eventual_largeDerivative_error_with_gain hn high (largeDerivativeKappa r)
    hfirst hsecond hthird hfourth

/-- Paper: b:sp-analytic. Genuine derivative data imply a
uniform long-interval saving in either fixed size sector. The displayed
domain is exactly the one needed by the original differencing law. -/
theorem eventual_largeDerivative_sector_with_gain {r n : ℕ}
    (hn : 1 ≤ n) (hnr : n + 1 ≤ r) (high : Bool) (C : ℝ) (hC : 0 ≤ C)
    (gain : ℝ)
    (hfirst : gain * ((2 ^ n : ℕ) : ℝ) < largeDerivativeSmallExponent n)
    (hsecond : gain * ((2 ^ n : ℕ) : ℝ) < largeDerivativeStepExponent n high)
    (hthird : gain * ((2 ^ n : ℕ) : ℝ) < 99 / 100 - largeDerivativeStepExponent n high)
    (hfourth : gain * ((2 ^ n : ℕ) : ℝ) < 99 / 100 +
      (largeDerivativeStepExponent n high - largeDerivativeSmallExponent n) * n -
      1 / 5 + (-largeDerivativeAlphaUpper high - 1 / 100)) :
    ∀ᶠ Y : ℝ in atTop, ∀ (alpha amplitude : ℝ) (A : ℤ) (L : ℕ)
      (F : ℕ → ℝ → ℝ),
      largeDerivativeAlphaLower high ≤ alpha → alpha ≤ largeDerivativeAlphaUpper high →
      1 ≤ amplitude → amplitude ≤ Y ^ (4 * largeDerivativeKappa r) →
      Y ^ (99 / 100 : ℝ) ≤ L →
      let B := ⌊Y ^ largeDerivativeStepExponent n high⌋₊
      DerivativeChainOn F (n + 1) ((A : ℝ) - n * B) ((A : ℝ) + L + n * B) →
      SignedBoundsOn (F (n + 1))
        (Ioo ((A : ℝ) - n * B) ((A : ℝ) + L + n * B))
        (amplitude * Y ^ (-alpha - 1 / 100)) (amplitude * C * Y ^ (-alpha)) →
      (MonotoneOn (F (n + 1))
          (Ioo ((A : ℝ) - n * B) ((A : ℝ) + L + n * B)) ∨
        AntitoneOn (F (n + 1))
          (Ioo ((A : ℝ) - n * B) ((A : ℝ) + L + n * B))) →
      ‖intervalMean A L (fun y => e (F 0 (y : ℝ)))‖ ≤ Y ^ (-gain) := by
  have hnr' : n ≤ r := by omega
  have hh := (largeDerivative_step_bounds hn high).1
  filter_upwards [eventually_ge_atTop (1 : ℝ), Parameters.eventually_floor_rpow_bounds hh,
    eventual_largeDerivative_multiplier hn hnr' high C hC,
    eventual_largeDerivative_error_with_gain hn high gain hfirst hsecond hthird hfourth]
    with Y hY hB hmult herror
  intro alpha amplitude A L F halphal halphau hamp hamphigh hL
  dsimp only
  intro hF hb hm
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hamp0 : 0 < amplitude := zero_lt_one.trans_le hamp
  have hLpos : 0 < L := by
    exact_mod_cast (Real.rpow_pos_of_pos hYpos (99 / 100 : ℝ)).trans_le hL
  have hlower : amplitude * Y ^ (-largeDerivativeAlphaUpper high - 1 / 100) ≤
      amplitude * Y ^ (-alpha - 1 / 100) :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hY (by linarith)) hamp0.le
  have hb' : SignedBoundsOn (F (n + 1))
      (Ioo ((A : ℝ) - n * (⌊Y ^ largeDerivativeStepExponent n high⌋₊ : ℝ))
        ((A : ℝ) + L + n * (⌊Y ^ largeDerivativeStepExponent n high⌋₊ : ℝ)))
      (amplitude * Y ^ (-largeDerivativeAlphaUpper high - 1 / 100))
      (amplitude * C * Y ^ (-alpha)) := by
    rcases hb with hb | hb
    · left
      intro x hx
      exact ⟨hlower.trans (hb x hx).1, (hb x hx).2⟩
    · right
      intro x hx
      exact ⟨(hb x hx).1, (hb x hx).2.trans (neg_le_neg hlower)⟩
  have hfinite := interval_higher_derivative hn hB.1 hLpos F A
    (Real.rpow_pos_of_pos hYpos
      (largeDerivativeStepExponent n high - largeDerivativeSmallExponent n))
    (mul_pos hamp0 (Real.rpow_pos_of_pos hYpos _))
    (by positivity : 0 ≤ amplitude * C * Y ^ (-alpha))
    (hmult alpha amplitude halphal hamp0.le hamphigh) hF hb' hm
  have hpower := hfinite.trans (herror L amplitude hL hamp)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (Real.rpow_nonneg hYpos.le _) (by positivity)).mp hpower

/-- Paper: b:sp-analytic. Genuine derivative data imply a
uniform long-interval saving in either fixed size sector. The displayed
domain is exactly the one needed by the original differencing law. -/
theorem eventual_largeDerivative_sector {r n : ℕ}
    (hn : 1 ≤ n) (hnr : n + 1 ≤ r) (high : Bool) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ (alpha amplitude : ℝ) (A : ℤ) (L : ℕ)
      (F : ℕ → ℝ → ℝ),
      largeDerivativeAlphaLower high ≤ alpha → alpha ≤ largeDerivativeAlphaUpper high →
      1 ≤ amplitude → amplitude ≤ Y ^ (4 * largeDerivativeKappa r) →
      Y ^ (99 / 100 : ℝ) ≤ L →
      let B := ⌊Y ^ largeDerivativeStepExponent n high⌋₊
      DerivativeChainOn F (n + 1) ((A : ℝ) - n * B) ((A : ℝ) + L + n * B) →
      SignedBoundsOn (F (n + 1))
        (Ioo ((A : ℝ) - n * B) ((A : ℝ) + L + n * B))
        (amplitude * Y ^ (-alpha - 1 / 100)) (amplitude * C * Y ^ (-alpha)) →
      (MonotoneOn (F (n + 1))
          (Ioo ((A : ℝ) - n * B) ((A : ℝ) + L + n * B)) ∨
        AntitoneOn (F (n + 1))
          (Ioo ((A : ℝ) - n * B) ((A : ℝ) + L + n * B))) →
      ‖intervalMean A L (fun y => e (F 0 (y : ℝ)))‖ ≤ Y ^ (-largeDerivativeKappa r) := by
  obtain ⟨_, _, _, hfirst, hsecond, hthird, hfourth⟩ :=
    largeDerivative_exponent_margins hn (by omega : n ≤ r) high
  exact eventual_largeDerivative_sector_with_gain hn hnr high C hC
    (largeDerivativeKappa r) hfirst hsecond hthird hfourth

/-- Paper: b:sp-analytic. Genuine derivative data imply
the full ten-kappa long-interval saving in either fixed size sector. The displayed
domain is exactly the one needed by the original differencing law. -/
theorem eventual_largeDerivative_sector_tenKappa {r n : ℕ}
    (hn : 1 ≤ n) (hnr : n + 1 ≤ r) (high : Bool) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ (alpha amplitude : ℝ) (A : ℤ) (L : ℕ)
      (F : ℕ → ℝ → ℝ),
      largeDerivativeAlphaLower high ≤ alpha → alpha ≤ largeDerivativeAlphaUpper high →
      1 ≤ amplitude → amplitude ≤ Y ^ (4 * largeDerivativeKappa r) →
      Y ^ (99 / 100 : ℝ) ≤ L →
      let B := ⌊Y ^ largeDerivativeStepExponent n high⌋₊
      DerivativeChainOn F (n + 1) ((A : ℝ) - n * B) ((A : ℝ) + L + n * B) →
      SignedBoundsOn (F (n + 1))
        (Ioo ((A : ℝ) - n * B) ((A : ℝ) + L + n * B))
        (amplitude * Y ^ (-alpha - 1 / 100)) (amplitude * C * Y ^ (-alpha)) →
      (MonotoneOn (F (n + 1))
          (Ioo ((A : ℝ) - n * B) ((A : ℝ) + L + n * B)) ∨
        AntitoneOn (F (n + 1))
          (Ioo ((A : ℝ) - n * B) ((A : ℝ) + L + n * B))) →
      ‖intervalMean A L (fun y => e (F 0 (y : ℝ)))‖ ≤ Y ^ (-(10 * largeDerivativeKappa r)) := by
  obtain ⟨_, _, hfirst, hsecond, hthird, hfourth⟩ :=
    largeDerivative_tenKappa_margins hn hnr high
  exact eventual_largeDerivative_sector_with_gain hn hnr high C hC
    (10 * largeDerivativeKappa r) hfirst hsecond hthird hfourth

/-- Paper: b:sp-analytic. Both size sectors share one threshold,
chosen before the moving exponent and all genuine derivative data. -/
theorem eventual_largeDerivative_two_sectors {r n : ℕ}
    (hn : 1 ≤ n) (hnr : n + 1 ≤ r) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ (alpha amplitude : ℝ) (A : ℤ) (L : ℕ)
      (F : ℕ → ℝ → ℝ),
      1 / 4 ≤ alpha → alpha ≤ 5 / 4 →
      1 ≤ amplitude → amplitude ≤ Y ^ (4 * largeDerivativeKappa r) →
      Y ^ (99 / 100 : ℝ) ≤ L →
      let high := decide ((3 / 4 : ℝ) < alpha)
      let B := ⌊Y ^ largeDerivativeStepExponent n high⌋₊
      DerivativeChainOn F (n + 1) ((A : ℝ) - n * B) ((A : ℝ) + L + n * B) →
      SignedBoundsOn (F (n + 1))
        (Ioo ((A : ℝ) - n * B) ((A : ℝ) + L + n * B))
        (amplitude * Y ^ (-alpha - 1 / 100)) (amplitude * C * Y ^ (-alpha)) →
      (MonotoneOn (F (n + 1))
          (Ioo ((A : ℝ) - n * B) ((A : ℝ) + L + n * B)) ∨
        AntitoneOn (F (n + 1))
          (Ioo ((A : ℝ) - n * B) ((A : ℝ) + L + n * B))) →
      ‖intervalMean A L (fun y => e (F 0 (y : ℝ)))‖ ≤ Y ^ (-largeDerivativeKappa r) := by
  filter_upwards [eventual_largeDerivative_sector hn hnr false C hC,
    eventual_largeDerivative_sector hn hnr true C hC] with Y hlow hhigh
  intro alpha amplitude A L F halphal halphau hamp hamphigh hL
  by_cases hsector : (3 / 4 : ℝ) < alpha
  · simpa only [hsector, decide_true, largeDerivativeAlphaLower,
      largeDerivativeAlphaUpper, ite_true] using
      hhigh alpha amplitude A L F hsector.le halphau hamp hamphigh hL
  · have hsmall : alpha ≤ (3 / 4 : ℝ) := le_of_not_gt hsector
    simpa only [hsector, decide_false, largeDerivativeAlphaLower,
      largeDerivativeAlphaUpper, Bool.false_eq_true, ite_false] using
      hlow alpha amplitude A L F halphal hsmall hamp hamphigh hL

end GelfondSarnak.PowerTransfer
