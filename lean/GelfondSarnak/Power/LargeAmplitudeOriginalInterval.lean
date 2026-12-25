import GelfondSarnak.Power.LargeAmplitudeDerivative

/-! # Large-amplitude cancellation on the unchanged original intervals

The two finite endpoint strips are counted explicitly. Derivative hypotheses
are required only on the original interval, and short intervals are estimated
under the original ambient-scale normalization.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Filter Set

namespace GelfondSarnak.PowerTransfer

/-- Paper: b:sp-analytic. Symmetric trimming removes precisely
two original endpoint strips and retains the actual central integer interval. -/
theorem norm_intervalSum_symmetric_trim (A : ℤ) (L T : ℕ) (V : ℤ → ℂ)
    (hT : 2 * T ≤ L) (hV : ∀ y, ‖V y‖ ≤ 1) :
    ‖intervalSum A L V‖ ≤
      2 * (T : ℝ) + ‖intervalSum (A + T) (L - 2 * T) V‖ := by
  have hlength : L = (T + (L - 2 * T)) + T := by omega
  have hsplit : intervalSum A L V =
      (intervalSum A T V + intervalSum (A + T) (L - 2 * T) V) +
        intervalSum (A + (T + (L - 2 * T) : ℕ)) T V := by
    calc
      intervalSum A L V = intervalSum A ((T + (L - 2 * T)) + T) V :=
        congrArg (fun length => intervalSum A length V) hlength
      _ = _ := by rw [intervalSum_add_length, intervalSum_add_length]
  rw [hsplit]
  linarith [norm_add_le (intervalSum A T V + intervalSum (A + T) (L - 2 * T) V)
      (intervalSum (A + (T + (L - 2 * T) : ℕ)) T V),
    norm_add_le (intervalSum A T V) (intervalSum (A + T) (L - 2 * T) V),
    norm_intervalSum_le A T V hV,
    norm_intervalSum_le (A + (T + (L - 2 * T) : ℕ)) T V hV]

/-- Paper: b:sp-analytic. Both endpoint strips fit inside one
fixed small power of the ambient scale, uniformly before the phase is supplied. -/
theorem eventual_largeDerivative_trim_budget {n : ℕ}
    (hn : 1 ≤ n) (high : Bool) :
    ∀ᶠ Y : ℝ in atTop,
      2 * (n : ℝ) * (⌊Y ^ largeDerivativeStepExponent n high⌋₊ : ℝ) ≤
        Y ^ (99 / 100 : ℝ) := by
  have hh : largeDerivativeStepExponent n high < (99 / 100 : ℝ) := by
    linarith [(largeDerivative_step_bounds hn high).2.1]
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Parameters.eventually_const_mul_rpow_le (2 * (n : ℝ)) hh] with Y hY hbound
  exact (mul_le_mul_of_nonneg_left
    (Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans hY) _))
    (by positivity : 0 ≤ 2 * (n : ℝ))).trans hbound

/-- Paper: b:sp-analytic. The large-amplitude derivative bound
holds on the original interval itself. Long intervals are symmetrically
trimmed; short intervals are counted directly under the original Y scale. -/
theorem eventual_largeDerivative_original_sector_with_gain {r n : ℕ}
    (hn : 1 ≤ n) (hnr : n + 1 ≤ r) (high : Bool) (C : ℝ) (hC : 0 ≤ C)
    (gain : ℝ) (hgain : gain ≤ 1 / 100)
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
      (L : ℝ) ≤ 2 * Y →
      DerivativeChainOn F (n + 1) A ((A : ℝ) + L) →
      SignedBoundsOn (F (n + 1)) (Ioo (A : ℝ) ((A : ℝ) + L))
        (amplitude * Y ^ (-alpha - 1 / 100)) (amplitude * C * Y ^ (-alpha)) →
      (MonotoneOn (F (n + 1)) (Ioo (A : ℝ) ((A : ℝ) + L)) ∨
        AntitoneOn (F (n + 1)) (Ioo (A : ℝ) ((A : ℝ) + L))) →
      ‖intervalSum A L (fun y => e (F 0 (y : ℝ)))‖ ≤
        3 * Y ^ (1 - gain) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventual_largeDerivative_sector_with_gain hn hnr high C hC gain
      hfirst hsecond hthird hfourth,
    eventual_largeDerivative_trim_budget hn high] with Y hY hlong htrim
  intro alpha amplitude A L F halphal halphau hamp hampu hLupper hF hb hm
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hpower : Y ^ (99 / 100 : ℝ) ≤ Y ^ (1 - gain) :=
    Real.rpow_le_rpow_of_exponent_le hY (by linarith)
  have hpower0 : 0 ≤ Y ^ (1 - gain) := Real.rpow_nonneg hYpos.le _
  by_cases hLlong : 2 * Y ^ (99 / 100 : ℝ) ≤ (L : ℝ)
  · let B : ℕ := ⌊Y ^ largeDerivativeStepExponent n high⌋₊
    let T : ℕ := n * B
    have hT : 2 * (T : ℝ) ≤ Y ^ (99 / 100 : ℝ) := by
      simpa only [T, B, Nat.cast_mul, mul_assoc] using htrim
    have hTL : 2 * T ≤ L := by
      exact_mod_cast (show 2 * (T : ℝ) ≤ (L : ℝ) by
        have hpositive := Real.rpow_nonneg hYpos.le (99 / 100 : ℝ)
        linarith)
    have hrest : ((L - 2 * T : ℕ) : ℝ) = (L : ℝ) - 2 * (T : ℝ) := by
      rw [Nat.cast_sub hTL, Nat.cast_mul, Nat.cast_ofNat]
    have hrestLong : Y ^ (99 / 100 : ℝ) ≤ ((L - 2 * T : ℕ) : ℝ) := by
      rw [hrest]
      linarith
    have hleft : ((A + (T : ℤ) : ℤ) : ℝ) -
        (n : ℝ) * (⌊Y ^ largeDerivativeStepExponent n high⌋₊ : ℝ) = (A : ℝ) := by
      dsimp only [T, B]
      push_cast
      ring
    have hright : ((A + (T : ℤ) : ℤ) : ℝ) + ((L - 2 * T : ℕ) : ℝ) +
        (n : ℝ) * (⌊Y ^ largeDerivativeStepExponent n high⌋₊ : ℝ) = (A : ℝ) + L := by
      have hTcast : ((T : ℤ) : ℝ) = (n : ℝ) * (B : ℝ) := by
        dsimp only [T]
        push_cast
        ring
      rw [Int.cast_add, hTcast, hrest]
      dsimp only [T, B]
      push_cast
      ring
    have hmean := hlong alpha amplitude (A + T) (L - 2 * T) F
      halphal halphau hamp hampu hrestLong
      (by simpa only [hleft, hright] using hF)
      (by simpa only [hleft, hright] using hb)
      (by simpa only [hleft, hright] using hm)
    have hrestPos : (0 : ℝ) < (L - 2 * T : ℕ) :=
      (Real.rpow_pos_of_pos hYpos _).trans_le hrestLong
    rw [intervalMean, norm_mul, norm_inv, Complex.norm_natCast] at hmean
    have hcentral := mul_le_mul_of_nonneg_left hmean hrestPos.le
    rw [← mul_assoc, mul_inv_cancel₀ hrestPos.ne', one_mul] at hcentral
    have hrestUpper : ((L - 2 * T : ℕ) : ℝ) ≤ 2 * Y :=
      (Nat.cast_le (α := ℝ).mpr (Nat.sub_le L (2 * T))).trans hLupper
    have hcentral' : ‖intervalSum (A + T) (L - 2 * T)
        (fun y => e (F 0 (y : ℝ)))‖ ≤ 2 * Y ^ (1 - gain) := by
      calc
        _ ≤ ((L - 2 * T : ℕ) : ℝ) * Y ^ (-gain) := hcentral
        _ ≤ (2 * Y) * Y ^ (-gain) :=
          mul_le_mul_of_nonneg_right hrestUpper (Real.rpow_nonneg hYpos.le _)
        _ = 2 * Y ^ (1 - gain) := by
          rw [mul_assoc]
          congr 1
          calc
            Y * Y ^ (-gain) =
                Y ^ (1 : ℝ) * Y ^ (-gain) := by rw [Real.rpow_one]
            _ = _ := by rw [← Real.rpow_add hYpos]; congr 1
    calc
      _ ≤ 2 * (T : ℝ) + ‖intervalSum (A + T) (L - 2 * T)
          (fun y => e (F 0 (y : ℝ)))‖ :=
        norm_intervalSum_symmetric_trim A L T _ hTL (fun y => by simp)
      _ ≤ Y ^ (1 - gain) + 2 * Y ^ (1 - gain) :=
        add_le_add (hT.trans hpower) hcentral'
      _ = _ := by ring
  · have htrivial := norm_intervalSum_le A L
      (fun y => e (F 0 (y : ℝ))) (fun y => by simp)
    have hshort : (L : ℝ) < 2 * Y ^ (99 / 100 : ℝ) := lt_of_not_ge hLlong
    linarith

/-- Paper: b:sp-analytic. The large-amplitude derivative bound
holds on the original interval itself. Long intervals are symmetrically
trimmed; short intervals are counted directly under the original Y scale. -/
theorem eventual_largeDerivative_original_sector {r n : ℕ}
    (hn : 1 ≤ n) (hnr : n + 1 ≤ r) (high : Bool) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ (alpha amplitude : ℝ) (A : ℤ) (L : ℕ)
      (F : ℕ → ℝ → ℝ),
      largeDerivativeAlphaLower high ≤ alpha → alpha ≤ largeDerivativeAlphaUpper high →
      1 ≤ amplitude → amplitude ≤ Y ^ (4 * largeDerivativeKappa r) →
      (L : ℝ) ≤ 2 * Y →
      DerivativeChainOn F (n + 1) A ((A : ℝ) + L) →
      SignedBoundsOn (F (n + 1)) (Ioo (A : ℝ) ((A : ℝ) + L))
        (amplitude * Y ^ (-alpha - 1 / 100)) (amplitude * C * Y ^ (-alpha)) →
      (MonotoneOn (F (n + 1)) (Ioo (A : ℝ) ((A : ℝ) + L)) ∨
        AntitoneOn (F (n + 1)) (Ioo (A : ℝ) ((A : ℝ) + L))) →
      ‖intervalSum A L (fun y => e (F 0 (y : ℝ)))‖ ≤
        3 * Y ^ (1 - largeDerivativeKappa r) := by
  obtain ⟨_, _, hk, hfirst, hsecond, hthird, hfourth⟩ :=
    largeDerivative_exponent_margins hn (by omega : n ≤ r) high
  exact eventual_largeDerivative_original_sector_with_gain hn hnr high C hC
    (largeDerivativeKappa r) (by linarith) hfirst hsecond hthird hfourth

/-- Paper: b:sp-analytic. The large-amplitude derivative bound
holds on the original interval itself. Long intervals are symmetrically
trimmed; short intervals are counted directly under the original Y scale. -/
theorem eventual_largeDerivative_original_sector_tenKappa {r n : ℕ}
    (hn : 1 ≤ n) (hnr : n + 1 ≤ r) (high : Bool) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ (alpha amplitude : ℝ) (A : ℤ) (L : ℕ)
      (F : ℕ → ℝ → ℝ),
      largeDerivativeAlphaLower high ≤ alpha → alpha ≤ largeDerivativeAlphaUpper high →
      1 ≤ amplitude → amplitude ≤ Y ^ (4 * largeDerivativeKappa r) →
      (L : ℝ) ≤ 2 * Y →
      DerivativeChainOn F (n + 1) A ((A : ℝ) + L) →
      SignedBoundsOn (F (n + 1)) (Ioo (A : ℝ) ((A : ℝ) + L))
        (amplitude * Y ^ (-alpha - 1 / 100)) (amplitude * C * Y ^ (-alpha)) →
      (MonotoneOn (F (n + 1)) (Ioo (A : ℝ) ((A : ℝ) + L)) ∨
        AntitoneOn (F (n + 1)) (Ioo (A : ℝ) ((A : ℝ) + L))) →
      ‖intervalSum A L (fun y => e (F 0 (y : ℝ)))‖ ≤
        3 * Y ^ (1 - 10 * largeDerivativeKappa r) := by
  obtain ⟨_, hgain, hfirst, hsecond, hthird, hfourth⟩ :=
    largeDerivative_tenKappa_margins hn hnr high
  exact eventual_largeDerivative_original_sector_with_gain hn hnr high C hC
    (10 * largeDerivativeKappa r) hgain hfirst hsecond hthird hfourth

/-- Paper: b:sp-analytic. The whole large-amplitude exponent
range has one threshold and an actual original-interval power saving. -/
theorem eventual_largeDerivative_original_interval {r n : ℕ}
    (hn : 1 ≤ n) (hnr : n + 1 ≤ r) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ (alpha amplitude : ℝ) (A : ℤ) (L : ℕ)
      (F : ℕ → ℝ → ℝ),
      1 / 4 ≤ alpha → alpha ≤ 5 / 4 →
      1 ≤ amplitude → amplitude ≤ Y ^ (4 * largeDerivativeKappa r) →
      (L : ℝ) ≤ 2 * Y →
      DerivativeChainOn F (n + 1) A ((A : ℝ) + L) →
      SignedBoundsOn (F (n + 1)) (Ioo (A : ℝ) ((A : ℝ) + L))
        (amplitude * Y ^ (-alpha - 1 / 100)) (amplitude * C * Y ^ (-alpha)) →
      (MonotoneOn (F (n + 1)) (Ioo (A : ℝ) ((A : ℝ) + L)) ∨
        AntitoneOn (F (n + 1)) (Ioo (A : ℝ) ((A : ℝ) + L))) →
      ‖intervalSum A L (fun y => e (F 0 (y : ℝ)))‖ ≤
        3 * Y ^ (1 - largeDerivativeKappa r) := by
  filter_upwards [eventual_largeDerivative_original_sector hn hnr false C hC,
    eventual_largeDerivative_original_sector hn hnr true C hC] with Y hlow hhigh
  intro alpha amplitude A L F halphal halphau hamp hampu hL hF hb hm
  by_cases hsector : (3 / 4 : ℝ) < alpha
  · exact hhigh alpha amplitude A L F hsector.le halphau hamp hampu hL hF hb hm
  · exact hlow alpha amplitude A L F halphal (le_of_not_gt hsector) hamp hampu hL hF hb hm

/-- Paper: b:sp-analytic. The whole large-amplitude exponent
range has one threshold and an actual original-interval power saving. -/
theorem eventual_largeDerivative_original_interval_tenKappa {r n : ℕ}
    (hn : 1 ≤ n) (hnr : n + 1 ≤ r) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ (alpha amplitude : ℝ) (A : ℤ) (L : ℕ)
      (F : ℕ → ℝ → ℝ),
      1 / 4 ≤ alpha → alpha ≤ 5 / 4 →
      1 ≤ amplitude → amplitude ≤ Y ^ (4 * largeDerivativeKappa r) →
      (L : ℝ) ≤ 2 * Y →
      DerivativeChainOn F (n + 1) A ((A : ℝ) + L) →
      SignedBoundsOn (F (n + 1)) (Ioo (A : ℝ) ((A : ℝ) + L))
        (amplitude * Y ^ (-alpha - 1 / 100)) (amplitude * C * Y ^ (-alpha)) →
      (MonotoneOn (F (n + 1)) (Ioo (A : ℝ) ((A : ℝ) + L)) ∨
        AntitoneOn (F (n + 1)) (Ioo (A : ℝ) ((A : ℝ) + L))) →
      ‖intervalSum A L (fun y => e (F 0 (y : ℝ)))‖ ≤
        3 * Y ^ (1 - 10 * largeDerivativeKappa r) := by
  filter_upwards [eventual_largeDerivative_original_sector_tenKappa hn hnr false C hC,
    eventual_largeDerivative_original_sector_tenKappa hn hnr true C hC] with Y hlow hhigh
  intro alpha amplitude A L F halphal halphau hamp hampu hL hF hb hm
  by_cases hsector : (3 / 4 : ℝ) < alpha
  · exact hhigh alpha amplitude A L F hsector.le halphau hamp hampu hL hF hb hm
  · exact hlow alpha amplitude A L F halphal (le_of_not_gt hsector) hamp hampu hL hF hb hm

/-- Paper: b:sp-analytic. A single threshold precedes every
actual derivative order up to the fixed maximum, as well as all moving
amplitudes, derivative exponents, phases and original intervals. -/
theorem eventual_largeDerivative_all_orders (r : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ (n : ℕ), 1 ≤ n → n + 1 ≤ r →
      ∀ (alpha amplitude : ℝ) (A : ℤ) (L : ℕ) (F : ℕ → ℝ → ℝ),
      1 / 4 ≤ alpha → alpha ≤ 5 / 4 →
      1 ≤ amplitude → amplitude ≤ Y ^ (4 * largeDerivativeKappa r) →
      (L : ℝ) ≤ 2 * Y →
      DerivativeChainOn F (n + 1) A ((A : ℝ) + L) →
      SignedBoundsOn (F (n + 1)) (Ioo (A : ℝ) ((A : ℝ) + L))
        (amplitude * Y ^ (-alpha - 1 / 100)) (amplitude * C * Y ^ (-alpha)) →
      (MonotoneOn (F (n + 1)) (Ioo (A : ℝ) ((A : ℝ) + L)) ∨
        AntitoneOn (F (n + 1)) (Ioo (A : ℝ) ((A : ℝ) + L))) →
      ‖intervalSum A L (fun y => e (F 0 (y : ℝ)))‖ ≤
        3 * Y ^ (1 - largeDerivativeKappa r) := by
  have heach : ∀ n ∈ Finset.Icc 1 (r - 1),
      ∀ᶠ Y : ℝ in atTop, ∀ (alpha amplitude : ℝ) (A : ℤ) (L : ℕ)
        (F : ℕ → ℝ → ℝ),
        1 / 4 ≤ alpha → alpha ≤ 5 / 4 →
        1 ≤ amplitude → amplitude ≤ Y ^ (4 * largeDerivativeKappa r) →
        (L : ℝ) ≤ 2 * Y →
        DerivativeChainOn F (n + 1) A ((A : ℝ) + L) →
        SignedBoundsOn (F (n + 1)) (Ioo (A : ℝ) ((A : ℝ) + L))
          (amplitude * Y ^ (-alpha - 1 / 100)) (amplitude * C * Y ^ (-alpha)) →
        (MonotoneOn (F (n + 1)) (Ioo (A : ℝ) ((A : ℝ) + L)) ∨
          AntitoneOn (F (n + 1)) (Ioo (A : ℝ) ((A : ℝ) + L))) →
        ‖intervalSum A L (fun y => e (F 0 (y : ℝ)))‖ ≤
          3 * Y ^ (1 - largeDerivativeKappa r) := by
    intro n hn
    have hmem := Finset.mem_Icc.mp hn
    exact eventual_largeDerivative_original_interval hmem.1 (by omega) C hC
  filter_upwards [(eventually_all_finset (Finset.Icc 1 (r - 1))).mpr heach] with Y hY
  intro n hn hnr
  exact hY n (Finset.mem_Icc.mpr ⟨hn, by omega⟩)

/-- Paper: b:sp-analytic. A single threshold precedes every
actual derivative order up to the fixed maximum, as well as all moving
amplitudes, derivative exponents, phases and original intervals. -/
theorem eventual_largeDerivative_all_orders_tenKappa (r : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ (n : ℕ), 1 ≤ n → n + 1 ≤ r →
      ∀ (alpha amplitude : ℝ) (A : ℤ) (L : ℕ) (F : ℕ → ℝ → ℝ),
      1 / 4 ≤ alpha → alpha ≤ 5 / 4 →
      1 ≤ amplitude → amplitude ≤ Y ^ (4 * largeDerivativeKappa r) →
      (L : ℝ) ≤ 2 * Y →
      DerivativeChainOn F (n + 1) A ((A : ℝ) + L) →
      SignedBoundsOn (F (n + 1)) (Ioo (A : ℝ) ((A : ℝ) + L))
        (amplitude * Y ^ (-alpha - 1 / 100)) (amplitude * C * Y ^ (-alpha)) →
      (MonotoneOn (F (n + 1)) (Ioo (A : ℝ) ((A : ℝ) + L)) ∨
        AntitoneOn (F (n + 1)) (Ioo (A : ℝ) ((A : ℝ) + L))) →
      ‖intervalSum A L (fun y => e (F 0 (y : ℝ)))‖ ≤
        3 * Y ^ (1 - 10 * largeDerivativeKappa r) := by
  have heach : ∀ n ∈ Finset.Icc 1 (r - 1),
      ∀ᶠ Y : ℝ in atTop, ∀ (alpha amplitude : ℝ) (A : ℤ) (L : ℕ)
        (F : ℕ → ℝ → ℝ),
        1 / 4 ≤ alpha → alpha ≤ 5 / 4 →
        1 ≤ amplitude → amplitude ≤ Y ^ (4 * largeDerivativeKappa r) →
        (L : ℝ) ≤ 2 * Y →
        DerivativeChainOn F (n + 1) A ((A : ℝ) + L) →
        SignedBoundsOn (F (n + 1)) (Ioo (A : ℝ) ((A : ℝ) + L))
          (amplitude * Y ^ (-alpha - 1 / 100)) (amplitude * C * Y ^ (-alpha)) →
        (MonotoneOn (F (n + 1)) (Ioo (A : ℝ) ((A : ℝ) + L)) ∨
          AntitoneOn (F (n + 1)) (Ioo (A : ℝ) ((A : ℝ) + L))) →
        ‖intervalSum A L (fun y => e (F 0 (y : ℝ)))‖ ≤
          3 * Y ^ (1 - 10 * largeDerivativeKappa r) := by
    intro n hn
    have hmem := Finset.mem_Icc.mp hn
    exact eventual_largeDerivative_original_interval_tenKappa hmem.1 (by omega) C hC
  filter_upwards [(eventually_all_finset (Finset.Icc 1 (r - 1))).mpr heach] with Y hY
  intro n hn hnr
  exact hY n (Finset.mem_Icc.mpr ⟨hn, by omega⟩)

end GelfondSarnak.PowerTransfer
