import GelfondSarnak.Power.OriginalRetainedPowerAmplitudeBand
import GelfondSarnak.Power.OriginalRetainedPowerApproximation
import GelfondSarnak.Power.FinitePowerCounting
import GelfondSarnak.Inverse.Counting

/-! # Analytic arc-counting bounds for retained power offsets

This module supplies both amplitude regimes for the one-sided `CircleArc`
upper bound on the actual retained power difference phase:
- for large amplitudes, shifting by the arc center reduces `CircleArc.contains`
  to `circleNorm` around the center, and `original_interval_small_circle_count`
  plus `eventually_finitePower_large_integer_fourier` remain invariant under
  constant phase shifts;
- for small amplitudes, the exact first derivative of the unapproximated
  retained phase has single sign, bounded ratio, and monotone orientation across
  the full dyadic box via the mean value theorem, feeding Kusmin--Landau
  (`first_derivative_intervalSum`) and `original_interval_small_circle_count`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical Filter Set
open scoped BigOperators

namespace GelfondSarnak.PowerTransfer

/-- Paper: b:sp-analytic, b:sp-base. Membership in any half-open circle arc
implies a centered `circleNorm` bound of half the arc length. -/
theorem circleArc_contains_implies_circleNorm_sub (I : CircleArc) (x : ℝ)
    (hx : I.contains x) :
    circleNorm (x - (I.start + I.length / 2)) ≤ I.length / 2 := by
  have hnonneg : 0 ≤ Int.fract (x - I.start) := Int.fract_nonneg _
  have hlt : Int.fract (x - I.start) < I.length := hx
  have habs : |Int.fract (x - I.start) - I.length / 2| ≤ I.length / 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hid : x - (I.start + I.length / 2) =
      (Int.fract (x - I.start) - I.length / 2) + (⌊x - I.start⌋ : ℤ) := by
    rw [Int.fract]
    ring
  rw [hid, circleNorm_add_int]
  exact (circleNorm_le_abs _).trans habs

/-- Paper: b:sp-analytic, b:sp-base. Pointwise phase approximation transports
half-open arc membership to a centered `circleNorm` inclusion with radius
`I.length / 2 + error`. -/
theorem circleArc_approx_implies_circleNorm_sub (I : CircleArc)
    {actual approx error : ℝ} (herror : |actual - approx| ≤ error)
    (hx : I.contains actual) :
    circleNorm (approx - (I.start + I.length / 2)) ≤ I.length / 2 + error := by
  have hmain := circleArc_contains_implies_circleNorm_sub I actual hx
  have hdiff : circleNorm (approx - actual) ≤ error :=
    (circleNorm_le_abs _).trans (by simpa only [abs_sub_comm] using herror)
  calc
    circleNorm (approx - (I.start + I.length / 2))
        = circleNorm ((actual - (I.start + I.length / 2)) + (approx - actual)) := by
      congr 1
      ring
    _ ≤ circleNorm (actual - (I.start + I.length / 2)) + circleNorm (approx - actual) :=
      circleNorm_add_le _ _
    _ ≤ I.length / 2 + error := add_le_add hmain hdiff

private theorem norm_intervalSum_sub_shift (A : ℤ) (L : ℕ) (f : ℤ → ℝ) (shift : ℝ) :
    ‖intervalSum A L (fun y => e (f y - shift))‖ =
      ‖intervalSum A L (fun y => e (f y))‖ := by
  have heq : intervalSum A L (fun y => e (f y - shift)) =
      e (-shift) * intervalSum A L (fun y => e (f y)) := by
    unfold intervalSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    dsimp only
    rw [sub_eq_add_neg, e_add, mul_comm]
  rw [heq, norm_mul, norm_e, one_mul]

private theorem norm_intervalSum_neg_phase (A : ℤ) (L : ℕ) (f : ℤ → ℝ) :
    ‖intervalSum A L (fun y => e (-f y))‖ =
      ‖intervalSum A L (fun y => e (f y))‖ := by
  have heq : intervalSum A L (fun y => e (-f y)) =
      star (intervalSum A L (fun y => e (f y))) := by
    unfold intervalSum
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro p _
    exact e_neg (f _)
  rw [heq, norm_star]

/-- Paper: b:sp-analytic. In the large-amplitude regime, any constant shift
of the finite power combination enjoys the full Erdős--Turán shifted-circle
upper bound with factor `2 * radius` and polynomial saving. -/
theorem eventually_finitePower_large_shifted_radius_count {c : ℝ}
    (hc : c ∉ Set.range (Int.cast : ℤ → ℝ)) (s r : ℕ)
    (hs : 1 ≤ s) (hsr : s ≤ r) (hr : 2 ≤ r) :
    ∀ᶠ Y : ℝ in atTop, ∀ (amplitude : Fin s → ℝ) (W shift radius : ℝ)
      (A : ℤ) (L : ℕ),
      Y ^ (1 / 2 : ℝ) < W → W ≤ Y ^ (r - 1) →
      (∀ index, |amplitude index| ≤ W) → (∃ index, |amplitude index| = W) →
      0 ≤ radius →
      Y ≤ (A : ℝ) → (A : ℝ) + L ≤ 3 * Y →
      ((Finset.univ.filter (fun p : Fin L =>
        circleNorm (scaledFinitePowerJet c amplitude Y 0 ((A + (p.val : ℤ) : ℤ) : ℝ) - shift) ≤
          radius)).card : ℝ) / Y ≤
        ((L : ℝ) / Y) * (2 * radius) + 2 * Y ^ (-largeDerivativeKappa r) := by
  let kappa := largeDerivativeKappa r
  let C := finitePowerLargeAmplitudeConstant c s r
  have hkappaPos : 0 < kappa := by
    dsimp only [kappa]
    unfold largeDerivativeKappa
    positivity
  have hCnonneg : 0 ≤ C := (finitePowerLargeAmplitudeConstant_pos c s r).le
  have h4kappa : 0 < 4 * kappa := by linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Parameters.eventually_floor_rpow_bounds h4kappa,
    eventually_finitePower_large_integer_fourier hc s r hs hsr hr,
    Parameters.eventually_const_mul_rpow_le (8 : ℝ) (show -2 * kappa < -kappa by linarith),
    Parameters.eventually_const_mul_rpow_le C (show -6 * kappa < -kappa by linarith)]
    with Y hY hHbounds hfourier hsqrtAbsorb hmodeAbsorb
  intro amplitude W shift radius A L hWlower hWupper hamplitude hmaximum hradius hAlow hAhigh
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  let H : ℕ := ⌊Y ^ (4 * kappa)⌋₊
  have hHpos : 0 < H := hHbounds.1
  have hHlow : Y ^ (4 * kappa) / 2 ≤ (H : ℝ) := hHbounds.2.1
  have hHhigh : (H : ℝ) ≤ Y ^ (4 * kappa) := hHbounds.2.2
  let E : ℝ := C * Y ^ (-10 * kappa)
  have hEnonneg : 0 ≤ E := mul_nonneg hCnonneg (Real.rpow_nonneg hYpos.le _)
  have hYE : Y * E = C * Y ^ (1 - 10 * kappa) := by
    dsimp only [E]
    calc
      Y * (C * Y ^ (-10 * kappa)) = C * (Y ^ (1 : ℝ) * Y ^ (-10 * kappa)) := by
        rw [Real.rpow_one]
        ring
      _ = C * Y ^ (1 - 10 * kappa) := by
        rw [← Real.rpow_add hYpos]
        congr 2
        ring
  have hmode : ∀ k : ℤ, k ≠ 0 → |k| < (H : ℤ) →
      ‖intervalSum A L (fun y =>
        e ((k : ℝ) * (scaledFinitePowerJet c amplitude Y 0 (y : ℝ) - shift)))‖ ≤ Y * E := by
    intro k hk hkbd
    have hshift :
        ‖intervalSum A L (fun y =>
          e ((k : ℝ) * (scaledFinitePowerJet c amplitude Y 0 (y : ℝ) - shift)))‖ =
        ‖intervalSum A L (fun y =>
          e ((k : ℝ) * scaledFinitePowerJet c amplitude Y 0 (y : ℝ)))‖ := by
      have heq : (fun y : ℤ =>
          e ((k : ℝ) * (scaledFinitePowerJet c amplitude Y 0 (y : ℝ) - shift))) =
          (fun y : ℤ =>
            e ((k : ℝ) * scaledFinitePowerJet c amplitude Y 0 (y : ℝ) - (k : ℝ) * shift)) := by
        funext y
        congr 1
        ring
      rw [heq]
      exact norm_intervalSum_sub_shift A L
        (fun y => (k : ℝ) * scaledFinitePowerJet c amplitude Y 0 (y : ℝ)) ((k : ℝ) * shift)
    rw [hshift, hYE]
    rcases lt_or_gt_of_ne hk with hkneg | hkpos
    · let m : ℤ := -k
      have hmpos : 1 ≤ m := by omega
      have hmk : (m : ℝ) ≤ (H : ℝ) := by
        have hmInt : m < (H : ℤ) := by
          have : |k| = -k := abs_of_neg hkneg
          omega
        exact_mod_cast hmInt.le
      have hmupper : (m : ℝ) ≤ Y ^ (4 * kappa) := hmk.trans hHhigh
      have hmneg : (fun y : ℤ =>
          e ((k : ℝ) * scaledFinitePowerJet c amplitude Y 0 (y : ℝ))) =
          (fun y : ℤ => e (-((m : ℝ) * scaledFinitePowerJet c amplitude Y 0 (y : ℝ)))) := by
        funext y
        congr 1
        have hcast : (m : ℝ) = -(k : ℝ) := by dsimp only [m]; push_cast; ring
        rw [hcast]
        ring
      rw [hmneg, norm_intervalSum_neg_phase A L
        (fun y => (m : ℝ) * scaledFinitePowerJet c amplitude Y 0 (y : ℝ))]
      exact hfourier amplitude W m A L hWlower hWupper hamplitude hmaximum
        hmpos hmupper hAlow hAhigh
    · have hk1 : 1 ≤ k := by omega
      have hkH : (k : ℝ) ≤ (H : ℝ) := by
        have hkInt : k < (H : ℤ) := by
          have : |k| = k := abs_of_pos hkpos
          omega
        exact_mod_cast hkInt.le
      have hkupper : (k : ℝ) ≤ Y ^ (4 * kappa) := hkH.trans hHhigh
      exact hfourier amplitude W k A L hWlower hWupper hamplitude hmaximum
        hk1 hkupper hAlow hAhigh
  have hcount := original_interval_small_circle_count A
    (fun x => scaledFinitePowerJet c amplitude Y 0 x - shift) hYpos hHpos hEnonneg hradius hmode
  have hLbound : (L : ℝ) ≤ 2 * Y := by linarith
  have hLratio : (L : ℝ) / Y ≤ 2 := (div_le_iff₀ hYpos).mpr hLbound
  have hLnonneg : 0 ≤ (L : ℝ) / Y := div_nonneg (Nat.cast_nonneg L) hYpos.le
  have hsq : (Y ^ (2 * kappa) / 2) ^ 2 ≤ (H : ℝ) := by
    have hpow : (Y ^ (2 * kappa)) ^ 2 = Y ^ (4 * kappa) := by
      rw [← Real.rpow_natCast (Y ^ (2 * kappa)) 2, ← Real.rpow_mul hYpos.le]
      congr 1
      ring
    calc
      (Y ^ (2 * kappa) / 2) ^ 2 = (Y ^ (2 * kappa)) ^ 2 / 4 := by ring
      _ = Y ^ (4 * kappa) / 4 := by rw [hpow]
      _ ≤ Y ^ (4 * kappa) / 2 := by linarith [Real.rpow_nonneg hYpos.le (4 * kappa)]
      _ ≤ (H : ℝ) := hHlow
  have hsqrtLow : Y ^ (2 * kappa) / 2 ≤ Real.sqrt (H : ℝ) := Real.le_sqrt_of_sq_le hsq
  have hsqrtPos : 0 < Y ^ (2 * kappa) / 2 := by positivity
  have htwoSqrt : 2 / Real.sqrt (H : ℝ) ≤ 4 * Y ^ (-2 * kappa) := by
    calc
      2 / Real.sqrt (H : ℝ) ≤ 2 / (Y ^ (2 * kappa) / 2) :=
        div_le_div_of_nonneg_left (by norm_num) hsqrtPos hsqrtLow
      _ = 4 * (Y ^ (2 * kappa))⁻¹ := by ring
      _ = 4 * Y ^ (-2 * kappa) := by rw [← Real.rpow_neg hYpos.le]; congr 2; ring
  have hterm1 : ((L : ℝ) / Y) * (2 / Real.sqrt (H : ℝ)) ≤ Y ^ (-kappa) := by
    calc
      ((L : ℝ) / Y) * (2 / Real.sqrt (H : ℝ)) ≤ 2 * (4 * Y ^ (-2 * kappa)) :=
        mul_le_mul hLratio htwoSqrt (by positivity) (by norm_num)
      _ = 8 * Y ^ (-2 * kappa) := by ring
      _ ≤ Y ^ (-kappa) := hsqrtAbsorb
  have hterm2 : (H : ℝ) * E ≤ Y ^ (-kappa) := by
    calc
      (H : ℝ) * E ≤ Y ^ (4 * kappa) * (C * Y ^ (-10 * kappa)) :=
        mul_le_mul_of_nonneg_right hHhigh hEnonneg
      _ = C * (Y ^ (4 * kappa) * Y ^ (-10 * kappa)) := by ring
      _ = C * Y ^ (-6 * kappa) := by
        rw [← Real.rpow_add hYpos]
        congr 2
        ring
      _ ≤ Y ^ (-kappa) := hmodeAbsorb
  calc
    ((Finset.univ.filter (fun p : Fin L =>
      circleNorm (scaledFinitePowerJet c amplitude Y 0 ((A + (p.val : ℤ) : ℤ) : ℝ) - shift) ≤
        radius)).card : ℝ) / Y
        ≤ ((L : ℝ) / Y) * (2 * radius + 2 / Real.sqrt (H : ℝ)) + (H : ℝ) * E := hcount
    _ = ((L : ℝ) / Y) * (2 * radius) +
        (((L : ℝ) / Y) * (2 / Real.sqrt (H : ℝ)) + (H : ℝ) * E) := by ring
    _ ≤ ((L : ℝ) / Y) * (2 * radius) + (Y ^ (-kappa) + Y ^ (-kappa)) :=
      add_le_add le_rfl (add_le_add hterm1 hterm2)
    _ = ((L : ℝ) / Y) * (2 * radius) + 2 * Y ^ (-kappa) := by ring

/-- Exact derivative jet (up to order 2) of the unapproximated retained
power difference phase. -/
def retainedPowerPhaseJet (c scale multiplier target : ℝ)
    (position reference : ℕ) : ℕ → ℝ → ℝ
  | 0, x =>
      (scale / target) *
        ((multiplier * x + (position : ℝ)) ^ c - (multiplier * x + (reference : ℝ)) ^ c)
  | 1, x =>
      (scale / target) * c * multiplier *
        ((multiplier * x + (position : ℝ)) ^ (c - 1) -
          (multiplier * x + (reference : ℝ)) ^ (c - 1))
  | _ + 2, x =>
      (scale / target) * c * (c - 1) * multiplier ^ 2 *
        ((multiplier * x + (position : ℝ)) ^ (c - 2) -
          (multiplier * x + (reference : ℝ)) ^ (c - 2))

theorem retainedPowerPhaseJet_zero (c scale multiplier target : ℝ)
    (position reference : ℕ) (x : ℝ) :
    retainedPowerPhaseJet c scale multiplier target position reference 0 x =
      originalRetainedPowerPhase c scale multiplier target position reference x := by
  unfold retainedPowerPhaseJet originalRetainedPowerPhase
  ring

private theorem retainedPowerPhaseJet_one_val (c scale multiplier target : ℝ)
    (position reference : ℕ) (x : ℝ) :
    retainedPowerPhaseJet c scale multiplier target position reference 1 x =
      (scale / target) * c * multiplier *
        ((multiplier * x + (position : ℝ)) ^ (c - 1) -
          (multiplier * x + (reference : ℝ)) ^ (c - 1)) := rfl

private theorem retainedPowerPhaseJet_two_val (c scale multiplier target : ℝ)
    (position reference : ℕ) (x : ℝ) :
    retainedPowerPhaseJet c scale multiplier target position reference 2 x =
      (scale / target) * c * (c - 1) * multiplier ^ 2 *
        ((multiplier * x + (position : ℝ)) ^ (c - 2) -
          (multiplier * x + (reference : ℝ)) ^ (c - 2)) := rfl

private theorem linear_rpow_hasDerivAt {m p alpha x : ℝ} (hpos : 0 < m * x + p) :
    HasDerivAt (fun y : ℝ => (m * y + p) ^ alpha)
      (alpha * (m * x + p) ^ (alpha - 1) * m) x := by
  have hlin : HasDerivAt (fun y : ℝ => m * y + p) m x := by
    have h1 : HasDerivAt (fun y : ℝ => m * y) (0 * x + m * 1) x :=
      (hasDerivAt_const x m).mul (hasDerivAt_id' x)
    have h2 : HasDerivAt (fun y : ℝ => m * y + p) (0 * x + m * 1 + 0) x :=
      h1.add (hasDerivAt_const x p)
    simpa only [zero_mul, zero_add, mul_one, add_zero] using h2
  exact (Real.hasDerivAt_rpow_const (p := alpha) (Or.inl hpos.ne')).comp x hlin

theorem retainedPowerPhaseJet_chain (c scale multiplier target : ℝ)
    (position reference : ℕ) {a b : ℝ} (hm : 0 < multiplier) (ha : 0 < a) :
    DerivativeChainOn (retainedPowerPhaseJet c scale multiplier target position reference) 2 a b := by
  have hderiv (k : ℕ) (hk : k < 2) (x : ℝ) (hx : 0 < x) :
      HasDerivAt (retainedPowerPhaseJet c scale multiplier target position reference k)
        (retainedPowerPhaseJet c scale multiplier target position reference (k + 1) x) x := by
    have hposP : 0 < multiplier * x + (position : ℝ) :=
      by linarith [mul_pos hm hx, (Nat.cast_nonneg position : (0 : ℝ) ≤ position)]
    have hposR : 0 < multiplier * x + (reference : ℝ) :=
      by linarith [mul_pos hm hx, (Nat.cast_nonneg reference : (0 : ℝ) ≤ reference)]
    match k with
    | 0 =>
        have hsub := (linear_rpow_hasDerivAt (alpha := c) hposP).sub
          (linear_rpow_hasDerivAt (alpha := c) hposR)
        have hd := (hasDerivAt_const x (scale / target)).mul hsub
        change HasDerivAt (fun y => (scale / target) *
            ((multiplier * y + (position : ℝ)) ^ c - (multiplier * y + (reference : ℝ)) ^ c))
          ((scale / target) * c * multiplier *
            ((multiplier * x + (position : ℝ)) ^ (c - 1) -
              (multiplier * x + (reference : ℝ)) ^ (c - 1))) x
        convert hd using 1
        ring
    | 1 =>
        have hsub := (linear_rpow_hasDerivAt (alpha := c - 1) hposP).sub
          (linear_rpow_hasDerivAt (alpha := c - 1) hposR)
        have hd := (hasDerivAt_const x ((scale / target) * c * multiplier)).mul hsub
        have hexp : c - 1 - 1 = c - 2 := by ring
        rw [hexp] at hd
        change HasDerivAt (fun y => (scale / target) * c * multiplier *
            ((multiplier * y + (position : ℝ)) ^ (c - 1) -
              (multiplier * y + (reference : ℝ)) ^ (c - 1)))
          ((scale / target) * c * (c - 1) * multiplier ^ 2 *
            ((multiplier * x + (position : ℝ)) ^ (c - 2) -
              (multiplier * x + (reference : ℝ)) ^ (c - 2))) x
        convert hd using 1
        ring
    | n + 2 => exact False.elim (by omega)
  constructor
  · intro k hk
    have hk2 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk2 with rfl | rfl | rfl
    · intro x hx; exact (hderiv 0 (by omega) x (ha.trans_le hx.1)).continuousAt.continuousWithinAt
    · intro x hx; exact (hderiv 1 (by omega) x (ha.trans_le hx.1)).continuousAt.continuousWithinAt
    · intro x hx
      have hposP : 0 < multiplier * x + (position : ℝ) :=
        by linarith [mul_pos hm (ha.trans_le hx.1), (Nat.cast_nonneg position : (0 : ℝ) ≤ position)]
      have hposR : 0 < multiplier * x + (reference : ℝ) :=
        by linarith [mul_pos hm (ha.trans_le hx.1), (Nat.cast_nonneg reference : (0 : ℝ) ≤ reference)]
      have hsub := (linear_rpow_hasDerivAt (alpha := c - 2) hposP).sub
        (linear_rpow_hasDerivAt (alpha := c - 2) hposR)
      have hd := (hasDerivAt_const x ((scale / target) * c * (c - 1) * multiplier ^ 2)).mul hsub
      change ContinuousWithinAt (fun y => (scale / target) * c * (c - 1) * multiplier ^ 2 *
          ((multiplier * y + (position : ℝ)) ^ (c - 2) -
            (multiplier * y + (reference : ℝ)) ^ (c - 2))) (Icc a b) x
      exact hd.continuousAt.continuousWithinAt
  · intro k hk x hx
    exact hderiv k hk x (ha.trans hx.1)

theorem retainedPowerPhaseJet_deriv1_mono_or_anti {c scale multiplier target : ℝ}
    (hc : 1 < c) (hscale : 0 < scale) (htarget : 0 < target) (hm : 0 < multiplier)
    (position reference : ℕ) {a b : ℝ} (ha : 0 < a) :
    MonotoneOn (retainedPowerPhaseJet c scale multiplier target position reference 1) (Ioo a b) ∨
      AntitoneOn (retainedPowerPhaseJet c scale multiplier target position reference 1) (Ioo a b) := by
  have hchain := retainedPowerPhaseJet_chain c scale multiplier target position reference (b := b) hm ha
  have hd : ∀ x ∈ Ioo a b,
      deriv (retainedPowerPhaseJet c scale multiplier target position reference 1) x =
        retainedPowerPhaseJet c scale multiplier target position reference 2 x :=
    fun x hx => (hchain.derivative 1 (by omega) x hx).deriv
  have hdiff : DifferentiableOn ℝ
      (retainedPowerPhaseJet c scale multiplier target position reference 1) (Ioo a b) :=
    fun x hx => (hchain.derivative 1 (by omega) x hx).differentiableAt.differentiableWithinAt
  have hcont : ContinuousOn
      (retainedPowerPhaseJet c scale multiplier target position reference 1) (Ioo a b) :=
    (hchain.continuous 1 (by omega)).mono Ioo_subset_Icc_self
  have hcoeff : 0 ≤ (scale / target) * c * (c - 1) * multiplier ^ 2 := by
    have hc0 : 0 < c := by linarith
    have hc1 : 0 < c - 1 := by linarith
    positivity
  have hmono_of_nonneg (hnonneg : ∀ x ∈ Ioo a b,
      0 ≤ retainedPowerPhaseJet c scale multiplier target position reference 2 x) :
      MonotoneOn (retainedPowerPhaseJet c scale multiplier target position reference 1) (Ioo a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo a b) hcont
    · rw [interior_Ioo]; exact hdiff
    · intro x hx
      rw [interior_Ioo] at hx
      rw [hd x hx]
      exact hnonneg x hx
  have hanti_of_nonpos (hnonpos : ∀ x ∈ Ioo a b,
      retainedPowerPhaseJet c scale multiplier target position reference 2 x ≤ 0) :
      AntitoneOn (retainedPowerPhaseJet c scale multiplier target position reference 1) (Ioo a b) := by
    have hnegMono : MonotoneOn
        (-retainedPowerPhaseJet c scale multiplier target position reference 1)
        (Ioo a b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ioo a b) hcont.neg
      · rw [interior_Ioo]; exact hdiff.neg
      · intro x hx
        rw [interior_Ioo] at hx
        have hdx := (hchain.derivative 1 (by omega) x hx).neg
        rw [hdx.deriv]
        linarith [hnonpos x hx]
    intro x hx y hy hxy
    have hxy' : -retainedPowerPhaseJet c scale multiplier target position reference 1 x ≤
        -retainedPowerPhaseJet c scale multiplier target position reference 1 y :=
      hnegMono hx hy hxy
    linarith
  rcases le_total reference position with hpr | hrp
  · rcases le_or_gt (2 : ℝ) c with hc2 | hc2
    · left
      apply hmono_of_nonneg
      intro x hx
      have hxpos : 0 < x := ha.trans hx.1
      have hposR : 0 < multiplier * x + (reference : ℝ) :=
        by linarith [mul_pos hm hxpos, (Nat.cast_nonneg reference : (0 : ℝ) ≤ reference)]
      have hpr' : multiplier * x + (reference : ℝ) ≤ multiplier * x + (position : ℝ) := by
        gcongr
      rw [retainedPowerPhaseJet_two_val]
      exact mul_nonneg hcoeff (sub_nonneg.mpr (Real.rpow_le_rpow hposR.le hpr' (by linarith)))
    · right
      apply hanti_of_nonpos
      intro x hx
      have hxpos : 0 < x := ha.trans hx.1
      have hposR : 0 < multiplier * x + (reference : ℝ) :=
        by linarith [mul_pos hm hxpos, (Nat.cast_nonneg reference : (0 : ℝ) ≤ reference)]
      have hpr' : multiplier * x + (reference : ℝ) ≤ multiplier * x + (position : ℝ) := by
        gcongr
      rw [retainedPowerPhaseJet_two_val]
      exact mul_nonpos_of_nonneg_of_nonpos hcoeff
        (sub_nonpos.mpr (Real.rpow_le_rpow_of_nonpos hposR hpr' (by linarith)))
  · rcases le_or_gt (2 : ℝ) c with hc2 | hc2
    · right
      apply hanti_of_nonpos
      intro x hx
      have hxpos : 0 < x := ha.trans hx.1
      have hposP : 0 < multiplier * x + (position : ℝ) :=
        by linarith [mul_pos hm hxpos, (Nat.cast_nonneg position : (0 : ℝ) ≤ position)]
      have hrp' : multiplier * x + (position : ℝ) ≤ multiplier * x + (reference : ℝ) := by
        gcongr
      rw [retainedPowerPhaseJet_two_val]
      exact mul_nonpos_of_nonneg_of_nonpos hcoeff
        (sub_nonpos.mpr (Real.rpow_le_rpow hposP.le hrp' (by linarith)))
    · left
      apply hmono_of_nonneg
      intro x hx
      have hxpos : 0 < x := ha.trans hx.1
      have hposP : 0 < multiplier * x + (position : ℝ) :=
        by linarith [mul_pos hm hxpos, (Nat.cast_nonneg position : (0 : ℝ) ≤ position)]
      have hrp' : multiplier * x + (position : ℝ) ≤ multiplier * x + (reference : ℝ) := by
        gcongr
      rw [retainedPowerPhaseJet_two_val]
      exact mul_nonneg hcoeff
        (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hposP hrp' (by linarith)))

def retainedDerivLowerConstant (c scale : ℝ) : ℝ :=
  scale * c * (c - 1) * (1 / 4 : ℝ) * min ((1 / 4 : ℝ) ^ (c - 2)) ((13 : ℝ) ^ (c - 2))

def retainedDerivUpperConstant (c scale : ℝ) : ℝ :=
  scale * c * (c - 1) * 4 * max ((1 / 4 : ℝ) ^ (c - 2)) ((13 : ℝ) ^ (c - 2))

theorem retainedDerivLowerConstant_pos {c scale : ℝ} (hc : 1 < c) (hscale : 0 < scale) :
    0 < retainedDerivLowerConstant c scale := by
  unfold retainedDerivLowerConstant
  have hc0 : 0 < c := by linarith
  have hc1 : 0 < c - 1 := by linarith
  have hmin : 0 < min ((1 / 4 : ℝ) ^ (c - 2)) ((13 : ℝ) ^ (c - 2)) :=
    lt_min (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _)
  positivity

theorem retainedDerivUpperConstant_pos {c scale : ℝ} (hc : 1 < c) (hscale : 0 < scale) :
    0 < retainedDerivUpperConstant c scale := by
  unfold retainedDerivUpperConstant
  have hc0 : 0 < c := by linarith
  have hc1 : 0 < c - 1 := by linarith
  have hmax : 0 < max ((1 / 4 : ℝ) ^ (c - 2)) ((13 : ℝ) ^ (c - 2)) :=
    (Real.rpow_pos_of_pos (by norm_num) _).trans_le (le_max_left _ _)
  positivity

private theorem rpow_box_factors {c X u : ℝ} (hX : 0 < X)
    (hlo : X / 4 ≤ u) (hhi : u ≤ 13 * X) :
    min ((1 / 4 : ℝ) ^ (c - 2)) ((13 : ℝ) ^ (c - 2)) * X ^ (c - 2) ≤ u ^ (c - 2) ∧
      u ^ (c - 2) ≤ max ((1 / 4 : ℝ) ^ (c - 2)) ((13 : ℝ) ^ (c - 2)) * X ^ (c - 2) := by
  let t := u / X
  have htlo : (1 / 4 : ℝ) ≤ t := (le_div_iff₀ hX).mpr (by linarith)
  have hthi : t ≤ 13 := (div_le_iff₀ hX).mpr hhi
  have htpos : 0 < t := (by norm_num : (0 : ℝ) < 1 / 4).trans_le htlo
  have hu : u = t * X := by
    dsimp only [t]
    field_simp [hX.ne']
  have hpow : u ^ (c - 2) = t ^ (c - 2) * X ^ (c - 2) := by
    rw [hu, Real.mul_rpow htpos.le hX.le]
  have hXnonneg : 0 ≤ X ^ (c - 2) := Real.rpow_nonneg hX.le _
  have htbounds :
      min ((1 / 4 : ℝ) ^ (c - 2)) ((13 : ℝ) ^ (c - 2)) ≤ t ^ (c - 2) ∧
        t ^ (c - 2) ≤ max ((1 / 4 : ℝ) ^ (c - 2)) ((13 : ℝ) ^ (c - 2)) := by
    rcases le_or_gt 0 (c - 2) with hz | hz
    · have h1 := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1 / 4) htlo hz
      have h2 := Real.rpow_le_rpow htpos.le hthi hz
      exact ⟨(min_le_left _ _).trans h1, h2.trans (le_max_right _ _)⟩
    · have h1 : t ^ (c - 2) ≤ (1 / 4 : ℝ) ^ (c - 2) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) htlo hz.le
      have h2 : (13 : ℝ) ^ (c - 2) ≤ t ^ (c - 2) :=
        Real.rpow_le_rpow_of_nonpos htpos hthi hz.le
      exact ⟨(min_le_right _ _).trans h2, h1.trans (le_max_left _ _)⟩
  rw [hpow]
  exact ⟨mul_le_mul_of_nonneg_right htbounds.1 hXnonneg,
    mul_le_mul_of_nonneg_right htbounds.2 hXnonneg⟩

/-- Paper: b:sp-analytic, b:sp-base. By the mean value theorem in the position
variable, the exact first derivative of the unapproximated retained phase has
fixed sign and sharp upper and lower bounds throughout `[Y, 3Y]`. -/
theorem originalRetainedPowerPhase_deriv_bounds
    {c scale multiplier target X Y : ℝ} {position reference : ℕ} {a b : ℝ}
    (hc : 1 < c) (hscale : 0 < scale) (htarget : 0 < target)
    (hX : 0 < X) (hY : 0 < Y) (hm : 0 < multiplier)
    (hellLow : (1 / 4 : ℝ) ≤ normalizedPowerMultiplier X Y multiplier)
    (hellHigh : normalizedPowerMultiplier X Y multiplier ≤ 4)
    (hposBound : (position : ℝ) ≤ X) (hrefBound : (reference : ℝ) ≤ X)
    (hne : position ≠ reference) (ha : Y ≤ a) (hb : b ≤ 3 * Y) :
    SignedBoundsOn (retainedPowerPhaseJet c scale multiplier target position reference 1) (Ioo a b)
      (retainedDerivLowerConstant c scale * |(position : ℝ) - reference| * X ^ (c - 1) /
        (target * Y))
      (retainedDerivUpperConstant c scale * |(position : ℝ) - reference| * X ^ (c - 1) /
        (target * Y)) := by
  have hmYlow : X / 4 ≤ multiplier * Y := by
    have h := mul_le_mul_of_nonneg_right hellLow hX.le
    rw [normalizedPowerMultiplier_mul_scale hX.ne'] at h
    linarith
  have hmYhigh : multiplier * Y ≤ 4 * X := by
    have h := mul_le_mul_of_nonneg_right hellHigh hX.le
    rw [normalizedPowerMultiplier_mul_scale hX.ne'] at h
    linarith
  have hmlow : X / (4 * Y) ≤ multiplier := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * Y)).mpr
    linarith
  have hmhigh : multiplier ≤ 4 * X / Y := (le_div_iff₀ hY).mpr hmYhigh
  have hXexp : X ^ (c - 2) * X = X ^ (c - 1) := by
    calc
      X ^ (c - 2) * X = X ^ (c - 2) * X ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = X ^ ((c - 2) + 1) := by rw [Real.rpow_add hX]
      _ = X ^ (c - 1) := by congr 1; ring
  have hmvt : ∀ x ∈ Ioo a b, ∃ xi ∈ Ioo (min (position : ℝ) reference) (max (position : ℝ) reference),
      (multiplier * x + (position : ℝ)) ^ (c - 1) -
          (multiplier * x + (reference : ℝ)) ^ (c - 1) =
        ((position : ℝ) - reference) * (c - 1) * (multiplier * x + xi) ^ (c - 2) := by
    intro x hx
    have hxlow : Y ≤ x := ha.trans hx.1.le
    have hmx : 0 < multiplier * x := mul_pos hm (hY.trans_le hxlow)
    let p0 := min (position : ℝ) reference
    let q0 := max (position : ℝ) reference
    have hpq : p0 < q0 := by
      dsimp only [p0, q0]
      rcases lt_or_gt_of_ne (show (position : ℝ) ≠ reference from by exact_mod_cast hne)
        with h | h
      · rw [min_eq_left h.le, max_eq_right h.le]; exact h
      · rw [min_eq_right h.le, max_eq_left h.le]; exact h
    have hp0nonneg : 0 ≤ p0 := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    let g : ℝ → ℝ := fun t => (multiplier * x + t) ^ (c - 1)
    have hderivAll : ∀ t ∈ Icc p0 q0,
        HasDerivAt g ((c - 1) * (multiplier * x + t) ^ (c - 2)) t := by
      intro t ht
      have ht0 : 0 ≤ t := hp0nonneg.trans ht.1
      have hpos : 0 < multiplier * x + t := by linarith
      have hlin : HasDerivAt (fun y : ℝ => multiplier * x + y) 1 t := by
        have h1 : HasDerivAt (fun y : ℝ => multiplier * x + y) (0 + 1) t :=
          (hasDerivAt_const t (multiplier * x)).add (hasDerivAt_id' t)
        simpa only [zero_add] using h1
      have hval : (c - 1) * (multiplier * x + t) ^ (c - 2) =
          (c - 1) * (multiplier * x + t) ^ (c - 1 - 1) * 1 := by
        rw [show c - 1 - 1 = c - 2 by ring]
        ring
      rw [hval]
      exact (Real.hasDerivAt_rpow_const (p := c - 1) (Or.inl hpos.ne')).comp t hlin
    have hcont : ContinuousOn g (Icc p0 q0) :=
      fun t ht => (hderivAll t ht).continuousAt.continuousWithinAt
    have hderiv : ∀ t ∈ Ioo p0 q0,
        HasDerivAt g ((c - 1) * (multiplier * x + t) ^ (c - 2)) t :=
      fun t ht => hderivAll t ⟨ht.1.le, ht.2.le⟩
    have hdiff : DifferentiableOn ℝ g (Ioo p0 q0) :=
      fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt
    obtain ⟨xi, hxi, hslope⟩ := exists_deriv_eq_slope g hpq hcont hdiff
    rw [(hderiv xi hxi).deriv] at hslope
    have hnePQ : q0 - p0 ≠ 0 := sub_ne_zero.mpr hpq.ne.symm
    have hdiffSlope : g q0 - g p0 =
        (q0 - p0) * ((c - 1) * (multiplier * x + xi) ^ (c - 2)) := by
      have := (eq_div_iff hnePQ).mp hslope
      linarith
    refine ⟨xi, hxi, ?_⟩
    rcases lt_or_gt_of_ne (show (position : ℝ) ≠ reference from by exact_mod_cast hne)
      with hpr | hrp
    · have hp0 : p0 = position := min_eq_left hpr.le
      have hq0 : q0 = reference := max_eq_right hpr.le
      rw [hp0, hq0] at hdiffSlope
      calc
        (multiplier * x + (position : ℝ)) ^ (c - 1) -
            (multiplier * x + (reference : ℝ)) ^ (c - 1)
            = -(g reference - g position) := by dsimp only [g]; ring
        _ = -(((reference : ℝ) - position) * ((c - 1) * (multiplier * x + xi) ^ (c - 2))) := by
            rw [hdiffSlope]
        _ = ((position : ℝ) - reference) * (c - 1) * (multiplier * x + xi) ^ (c - 2) := by ring
    · have hp0 : p0 = reference := min_eq_right hrp.le
      have hq0 : q0 = position := max_eq_left hrp.le
      rw [hp0, hq0] at hdiffSlope
      calc
        (multiplier * x + (position : ℝ)) ^ (c - 1) -
            (multiplier * x + (reference : ℝ)) ^ (c - 1)
            = g position - g reference := rfl
        _ = ((position : ℝ) - reference) * ((c - 1) * (multiplier * x + xi) ^ (c - 2)) :=
            hdiffSlope
        _ = ((position : ℝ) - reference) * (c - 1) * (multiplier * x + xi) ^ (c - 2) := by ring
  have hpointAbs : ∀ x ∈ Ioo a b,
      retainedDerivLowerConstant c scale * |(position : ℝ) - reference| * X ^ (c - 1) /
          (target * Y) ≤
        |retainedPowerPhaseJet c scale multiplier target position reference 1 x| ∧
      |retainedPowerPhaseJet c scale multiplier target position reference 1 x| ≤
        retainedDerivUpperConstant c scale * |(position : ℝ) - reference| * X ^ (c - 1) /
          (target * Y) := by
    intro x hx
    obtain ⟨xi, hxi, hid⟩ := hmvt x hx
    have hxlow : Y ≤ x := ha.trans hx.1.le
    have hxhigh : x ≤ 3 * Y := hx.2.le.trans hb
    have hxiNonneg : 0 ≤ xi :=
      (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans hxi.1.le
    have hxiUpper : xi ≤ X :=
      hxi.2.le.trans (max_le hposBound hrefBound)
    have hboxLo : X / 4 ≤ multiplier * x + xi := by
      have hmx : multiplier * Y ≤ multiplier * x := mul_le_mul_of_nonneg_left hxlow hm.le
      linarith
    have hboxHi : multiplier * x + xi ≤ 13 * X := by
      have hmx : multiplier * x ≤ 3 * (multiplier * Y) := by
        simpa only [show multiplier * (3 * Y) = 3 * (multiplier * Y) by ring] using
          mul_le_mul_of_nonneg_left hxhigh hm.le
      linarith
    have hmxp : 0 ≤ multiplier * x + xi := by linarith [hX, hboxLo]
    have hbox := rpow_box_factors (c := c) hX hboxLo hboxHi
    have hc0 : 0 ≤ c := by linarith
    have hc1 : 0 ≤ c - 1 := by linarith
    have hval :
        |retainedPowerPhaseJet c scale multiplier target position reference 1 x| =
          (scale / target) * c * multiplier * |(position : ℝ) - reference| * (c - 1) *
            (multiplier * x + xi) ^ (c - 2) := by
      rw [retainedPowerPhaseJet_one_val, hid, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (div_nonneg hscale.le htarget.le), abs_of_nonneg hc0, abs_of_nonneg hm.le,
        abs_of_nonneg hc1, abs_of_nonneg (Real.rpow_nonneg hmxp _)]
      ring
    rw [hval]
    have hXnonneg : 0 ≤ X ^ (c - 1) := Real.rpow_nonneg hX.le _
    have hpabs : 0 ≤ |(position : ℝ) - reference| := abs_nonneg _
    have hlower :
        retainedDerivLowerConstant c scale * |(position : ℝ) - reference| * X ^ (c - 1) /
            (target * Y) ≤
          (scale / target) * c * multiplier * |(position : ℝ) - reference| * (c - 1) *
            (multiplier * x + xi) ^ (c - 2) := by
      calc
        retainedDerivLowerConstant c scale * |(position : ℝ) - reference| * X ^ (c - 1) /
            (target * Y)
            = (scale / target) * c * (X / (4 * Y)) * |(position : ℝ) - reference| * (c - 1) *
                (min ((1 / 4 : ℝ) ^ (c - 2)) ((13 : ℝ) ^ (c - 2)) * X ^ (c - 2)) := by
              unfold retainedDerivLowerConstant
              rw [← hXexp]
              field_simp [htarget.ne', hY.ne']
        _ ≤ (scale / target) * c * multiplier * |(position : ℝ) - reference| * (c - 1) *
              (multiplier * x + xi) ^ (c - 2) := by
            have hleft :
                (scale / target) * c * (X / (4 * Y)) * |(position : ℝ) - reference| * (c - 1) ≤
                  (scale / target) * c * multiplier * |(position : ℝ) - reference| * (c - 1) := by
              gcongr
            exact mul_le_mul hleft hbox.1 (by positivity) (by positivity)
    have hupper :
        (scale / target) * c * multiplier * |(position : ℝ) - reference| * (c - 1) *
            (multiplier * x + xi) ^ (c - 2) ≤
          retainedDerivUpperConstant c scale * |(position : ℝ) - reference| * X ^ (c - 1) /
            (target * Y) := by
      calc
        (scale / target) * c * multiplier * |(position : ℝ) - reference| * (c - 1) *
            (multiplier * x + xi) ^ (c - 2)
            ≤ (scale / target) * c * (4 * X / Y) * |(position : ℝ) - reference| * (c - 1) *
                (max ((1 / 4 : ℝ) ^ (c - 2)) ((13 : ℝ) ^ (c - 2)) * X ^ (c - 2)) := by
              have hleft :
                  (scale / target) * c * multiplier * |(position : ℝ) - reference| * (c - 1) ≤
                    (scale / target) * c * (4 * X / Y) * |(position : ℝ) - reference| * (c - 1) := by
                gcongr
              exact mul_le_mul hleft hbox.2 (Real.rpow_nonneg hmxp _) (by positivity)
        _ = retainedDerivUpperConstant c scale * |(position : ℝ) - reference| * X ^ (c - 1) /
              (target * Y) := by
            unfold retainedDerivUpperConstant
            rw [← hXexp]
            field_simp [htarget.ne', hY.ne']
    exact ⟨hlower, hupper⟩
  rcases lt_or_gt_of_ne hne with hpr | hrp
  · right
    intro x hx
    have hpa := hpointAbs x hx
    have hneg : retainedPowerPhaseJet c scale multiplier target position reference 1 x ≤ 0 := by
      rw [retainedPowerPhaseJet_one_val]
      have hposBase : 0 ≤ multiplier * x + (position : ℝ) := by
        linarith [mul_pos hm (hY.trans_le (ha.trans hx.1.le)),
          (Nat.cast_nonneg position : (0 : ℝ) ≤ position)]
      have harg : (multiplier * x + (position : ℝ)) ^ (c - 1) ≤
          (multiplier * x + (reference : ℝ)) ^ (c - 1) := by
        apply Real.rpow_le_rpow hposBase _ (by linarith)
        have : (position : ℝ) ≤ reference := by exact_mod_cast hpr.le
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr harg)
    have habs : |retainedPowerPhaseJet c scale multiplier target position reference 1 x| =
        -retainedPowerPhaseJet c scale multiplier target position reference 1 x :=
      abs_of_nonpos hneg
    rw [habs] at hpa
    exact ⟨by linarith [hpa.2], by linarith [hpa.1]⟩
  · left
    intro x hx
    have hpa := hpointAbs x hx
    have hpos : 0 ≤ retainedPowerPhaseJet c scale multiplier target position reference 1 x := by
      rw [retainedPowerPhaseJet_one_val]
      have hposBase : 0 ≤ multiplier * x + (reference : ℝ) := by
        linarith [mul_pos hm (hY.trans_le (ha.trans hx.1.le)),
          (Nat.cast_nonneg reference : (0 : ℝ) ≤ reference)]
      have harg : (multiplier * x + (reference : ℝ)) ^ (c - 1) ≤
          (multiplier * x + (position : ℝ)) ^ (c - 1) := by
        apply Real.rpow_le_rpow hposBase _ (by linarith)
        have : (reference : ℝ) ≤ position := by exact_mod_cast hrp.le
        linarith
      exact mul_nonneg (by positivity) (sub_nonneg.mpr harg)
    have habs : |retainedPowerPhaseJet c scale multiplier target position reference 1 x| =
        retainedPowerPhaseJet c scale multiplier target position reference 1 x :=
      abs_of_nonneg hpos
    rw [habs] at hpa
    exact hpa

private theorem retainedDerivLower_small_amplitude_coeff_bound
    {c scale multiplier target X Y W : ℝ} {position reference : ℕ}
    (hc : 1 < c) (hscale : 0 < scale) (htarget : 0 < target)
    (hX : 0 < X) (hY : 0 < Y) (hm : 0 < multiplier)
    (hellLow : (1 / 4 : ℝ) ≤ normalizedPowerMultiplier X Y multiplier)
    (hcutoff : 0 < ⌊c⌋₊)
    (hW : |originalRetainedPowerAmplitude c scale ⌊c⌋₊ Y multiplier target
      position reference ⟨0, hcutoff⟩| ≤ W) :
    retainedDerivUpperConstant c scale * |(position : ℝ) - reference| * X ^ (c - 1) /
        (target * Y) ≤
      (retainedDerivUpperConstant c scale /
        (scale * c * (1 / 4 : ℝ) ^ (c - 1))) * (W / Y) := by
  have hc0 : 0 < c := by linarith
  have hc1 : 0 ≤ c - 1 := by linarith
  have hnorm : originalRetainedPowerAmplitude c scale ⌊c⌋₊ Y multiplier target
      position reference ⟨0, hcutoff⟩ =
      ((position : ℝ) - reference) * scale * c *
        (normalizedPowerMultiplier X Y multiplier ^ (c - 1) * X ^ (c - 1)) / target := by
    have h0 := originalRetainedPowerAmplitude_normalized c scale ⌊c⌋₊ position reference
      (target := target) hX hY hm ⟨0, hcutoff⟩
    have hpb : powerBinomial c (0 + 1) = c := by
      unfold powerBinomial
      rw [fallingCoefficient_succ]
      simp [fallingCoefficient]
    simp only [Fin.val_zero, zero_add, Nat.cast_one, pow_one] at h0
    rw [hpb] at h0
    rw [h0]
    ring
  have hpow : (1 / 4 : ℝ) ^ (c - 1) ≤ normalizedPowerMultiplier X Y multiplier ^ (c - 1) :=
    Real.rpow_le_rpow (by norm_num) hellLow hc1
  have hcoeffPos : 0 < scale * c * (1 / 4 : ℝ) ^ (c - 1) := by
    have hp : 0 < (1 / 4 : ℝ) ^ (c - 1) := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  have hampLower :
      scale * c * (1 / 4 : ℝ) ^ (c - 1) * |(position : ℝ) - reference| * X ^ (c - 1) / target ≤ W := by
    calc
      scale * c * (1 / 4 : ℝ) ^ (c - 1) * |(position : ℝ) - reference| * X ^ (c - 1) / target
          ≤ scale * c * (normalizedPowerMultiplier X Y multiplier ^ (c - 1) * X ^ (c - 1)) *
              |(position : ℝ) - reference| / target := by
            have h1 : (1 / 4 : ℝ) ^ (c - 1) * X ^ (c - 1) ≤
                normalizedPowerMultiplier X Y multiplier ^ (c - 1) * X ^ (c - 1) :=
              mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hX.le _)
            have h2 : scale * c * ((1 / 4 : ℝ) ^ (c - 1) * X ^ (c - 1)) *
                |(position : ℝ) - reference| ≤
                scale * c * (normalizedPowerMultiplier X Y multiplier ^ (c - 1) * X ^ (c - 1)) *
                  |(position : ℝ) - reference| := by
              have hsc : 0 ≤ scale * c := mul_nonneg hscale.le hc0.le
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hsc) (abs_nonneg _)
            have hdiv2 := div_le_div_of_nonneg_right h2 htarget.le
            calc
              scale * c * (1 / 4 : ℝ) ^ (c - 1) * |(position : ℝ) - reference| * X ^ (c - 1) / target
                  = scale * c * ((1 / 4 : ℝ) ^ (c - 1) * X ^ (c - 1)) *
                      |(position : ℝ) - reference| / target := by ring
              _ ≤ scale * c * (normalizedPowerMultiplier X Y multiplier ^ (c - 1) * X ^ (c - 1)) *
                    |(position : ℝ) - reference| / target := hdiv2
      _ = |originalRetainedPowerAmplitude c scale ⌊c⌋₊ Y multiplier target
            position reference ⟨0, hcutoff⟩| := by
          rw [hnorm, abs_div, abs_mul, abs_mul, abs_mul, abs_mul,
            abs_of_pos htarget, abs_of_pos hscale, abs_of_pos hc0,
            abs_of_nonneg (Real.rpow_nonneg (normalizedPowerMultiplier_pos hX hY hm).le _),
            abs_of_nonneg (Real.rpow_nonneg hX.le _)]
          ring
      _ ≤ W := hW
  have hdiv := div_le_div_of_nonneg_right
    ((le_div_iff₀ hcoeffPos).mpr (by
      calc
        |(position : ℝ) - reference| * X ^ (c - 1) / target *
            (scale * c * (1 / 4 : ℝ) ^ (c - 1))
            = scale * c * (1 / 4 : ℝ) ^ (c - 1) * |(position : ℝ) - reference| *
                X ^ (c - 1) / target := by ring
        _ ≤ W := hampLower)) hY.le
  calc
    retainedDerivUpperConstant c scale * |(position : ℝ) - reference| * X ^ (c - 1) /
        (target * Y)
        = retainedDerivUpperConstant c scale *
            ((|(position : ℝ) - reference| * X ^ (c - 1) / target) / Y) := by
          ring
    _ ≤ retainedDerivUpperConstant c scale *
          ((W / (scale * c * (1 / 4 : ℝ) ^ (c - 1))) / Y) :=
        mul_le_mul_of_nonneg_left hdiv (retainedDerivUpperConstant_pos hc hscale).le
    _ = _ := by ring

def powerRetainedArcConstant (c scale : ℝ) (r : ℕ) : ℝ :=
  finitePowerLargeCountConstant c ⌊c⌋₊ r + 14 + (retainedDerivLowerConstant c scale)⁻¹

theorem powerRetainedArcConstant_pos {c scale : ℝ} (hc : 1 < c) (hscale : 0 < scale) (r : ℕ) :
    0 < powerRetainedArcConstant c scale r := by
  unfold powerRetainedArcConstant
  have h1 := finitePowerLargeCountConstant_pos c ⌊c⌋₊ r
  have h2 := retainedDerivLowerConstant_pos hc hscale
  positivity

/-- Paper: b:sp-analytic, b:sp-base. Actual retained power phase arc-counting
bound across both amplitude regimes on any original integer interval inside `[Y, 3Y]`. -/
theorem eventually_originalRetainedPower_arc_count
    {c scale epsilon eta rhoUpper gain tau : ℝ}
    (hc : 1 < c) (hnonintegral : c ∉ Set.range (Int.cast : ℤ → ℝ))
    (hscale : 0 < scale) (hepsilon : 0 ≤ epsilon) (hepsilonOne : epsilon < 1)
    (heta : eta < c - 1) (hgain : 0 < gain)
    (r : ℕ) (hr : 2 ≤ r) (horders : ⌊c⌋₊ ≤ r)
    (hdegree : (c - 1 + epsilon) * rhoUpper < (r : ℝ) - 1)
    (herrorBudget : c - (⌊c⌋₊ + 1 : ℕ) + epsilon * ((⌊c⌋₊ + 1 : ℕ) : ℝ) + gain < 0)
    (htau : 0 < tau)
    (htauUpper : tau ≤ min gain (min (largeDerivativeKappa r)
      (min (1 / 16 : ℝ) ((c - 1 - eta) / 16)))) :
    ∀ᶠ Y : ℝ in atTop, ∀ (X rho multiplier : ℝ) (position reference Q D : ℕ)
      (A : ℤ) (L : ℕ) (I : CircleArc),
      X = Y ^ rho → 1 ≤ rho → rho ≤ rhoUpper → 0 < multiplier →
      (1 / 4 : ℝ) ≤ normalizedPowerMultiplier X Y multiplier →
      normalizedPowerMultiplier X Y multiplier ≤ 4 →
      (position : ℝ) ≤ X ^ epsilon → (reference : ℝ) ≤ X ^ epsilon →
      position ≠ reference → 1 ≤ Q → (Q : ℝ) ^ D ≤ X ^ eta →
      Y ≤ (A : ℝ) → (A : ℝ) + L ≤ 3 * Y →
      ((Finset.univ.filter (fun p : Fin L =>
        I.contains (originalRetainedPowerPhase c scale multiplier ((Q : ℝ) ^ D)
          position reference ((A + (p.val : ℤ) : ℤ) : ℝ)))).card : ℝ) / Y ≤
        ((L : ℝ) / Y) * I.length + powerRetainedArcConstant c scale r * Y ^ (-tau) := by
  have hc0 : 0 < c := by linarith
  have hcPos : 1 ≤ c := hc.le
  have hcutoff : 0 < ⌊c⌋₊ := Nat.floor_pos.mpr hcPos
  let smallKappa := min (1 / 4 : ℝ) ((c - 1 - eta) / 4)
  have hgap : 0 < c - 1 - eta := by linarith
  have hsmallKappaPos : 0 < smallKappa := lt_min (by norm_num) (by linarith)
  have hsmallKappaLe14 : smallKappa ≤ 1 / 4 := min_le_left _ _
  let upperCoeff := retainedDerivUpperConstant c scale / (scale * c * (1 / 4 : ℝ) ^ (c - 1))
  have hupperCoeff : 0 ≤ upperCoeff := by
    have h1 := (retainedDerivUpperConstant_pos hc hscale).le
    have h2 : 0 < scale * c * (1 / 4 : ℝ) ^ (c - 1) := by
      have hp : 0 < (1 / 4 : ℝ) ^ (c - 1) := Real.rpow_pos_of_pos (by norm_num) _
      positivity
    exact div_nonneg h1 h2.le
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_originalRetainedPowerAmplitude_band hc hscale hepsilon hepsilonOne.le heta
      ⌊c⌋₊ r hcutoff hr hdegree,
    eventually_original_retained_power_approximation c scale ⌊c⌋₊ hepsilonOne hgain herrorBudget,
    eventually_finitePower_large_shifted_radius_count hnonintegral ⌊c⌋₊ r hcutoff horders hr,
    Parameters.eventually_floor_rpow_bounds hsmallKappaPos,
    Parameters.eventually_const_mul_rpow_le (2 * upperCoeff) (by norm_num : -(1 / 4 : ℝ) < 0),
    Parameters.eventually_const_mul_rpow_le (8 : ℝ)
      (show -(smallKappa / 2) < -(smallKappa / 4) by linarith)]
    with Y hY hampBand happrox hlargeShift hHsmall hderivCap hsqrtSmall
  intro X rho multiplier position reference Q D A L I
    hscaleEq hrho hrhoUpper hm hmultLow hmultHigh hposX hrefX hne hQ hQD hAlow hAhigh
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hYleX : Y ≤ X := by
    rw [hscaleEq]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hY hrho
  have hXone : 1 ≤ X := hY.trans hYleX
  have hXpos : 0 < X := zero_lt_one.trans_le hXone
  have hQDpos : 0 < (Q : ℝ) ^ D := pow_pos (by exact_mod_cast hQ) D
  have hQDone : (1 : ℝ) ≤ (Q : ℝ) ^ D := one_le_pow₀ (by exact_mod_cast hQ)
  have hLbound : (L : ℝ) ≤ 2 * Y := by linarith
  have hLratio : (L : ℝ) / Y ≤ 2 := (div_le_iff₀ hYpos).mpr hLbound
  let amp := originalRetainedPowerAmplitude c scale ⌊c⌋₊ Y multiplier ((Q : ℝ) ^ D)
    position reference
  let W := finitePowerAmplitude hcutoff amp
  have hband := hampBand X rho multiplier position reference Q D
    hscaleEq hrho hrhoUpper hm hmultLow hmultHigh hposX hrefX hne hQ hQD
  by_cases hlarge : Y ^ (1 / 2 : ℝ) < W
  · let shift : ℝ := I.start + I.length / 2
    let radius : ℝ := I.length / 2 + 2 * Y ^ (-gain)
    have hradius : 0 ≤ radius := by
      have : 0 ≤ I.length := I.length_nonneg
      have : 0 ≤ Y ^ (-gain) := Real.rpow_nonneg hYpos.le _
      dsimp only [radius]; positivity
    have hsub :
        Finset.univ.filter (fun p : Fin L =>
          I.contains (originalRetainedPowerPhase c scale multiplier ((Q : ℝ) ^ D)
            position reference ((A + (p.val : ℤ) : ℤ) : ℝ))) ⊆
        Finset.univ.filter (fun p : Fin L =>
          circleNorm (scaledFinitePowerJet c amp Y 0 ((A + (p.val : ℤ) : ℤ) : ℝ) - shift) ≤
            radius) := by
      intro p hp
      obtain ⟨_, hmem⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hxlow : Y ≤ ((A + (p.val : ℤ) : ℤ) : ℝ) := by
        have hp0 : (0 : ℝ) ≤ p.val := Nat.cast_nonneg p.val
        push_cast; linarith
      have hxhigh : ((A + (p.val : ℤ) : ℤ) : ℝ) ≤ 3 * Y := by
        have hpL : (p.val : ℝ) ≤ L := by exact_mod_cast p.isLt.le
        push_cast; linarith
      have herrRaw := happrox X rho multiplier position reference Q D
        ((A + (p.val : ℤ) : ℤ) : ℝ) hscaleEq hrho hm hmultLow hmultHigh
        hposX hrefX hQ hxlow hxhigh
      have herr :
          |originalRetainedPowerPhase c scale multiplier ((Q : ℝ) ^ D) position reference
              ((A + (p.val : ℤ) : ℤ) : ℝ) -
            scaledFinitePowerJet c amp Y 0 ((A + (p.val : ℤ) : ℤ) : ℝ)| ≤ 2 * Y ^ (-gain) :=
        herrRaw.trans (div_le_self (by positivity) hQDone)
      exact circleArc_approx_implies_circleNorm_sub I herr hmem
    have hcard :
        ((Finset.univ.filter (fun p : Fin L =>
          I.contains (originalRetainedPowerPhase c scale multiplier ((Q : ℝ) ^ D)
            position reference ((A + (p.val : ℤ) : ℤ) : ℝ)))).card : ℝ) / Y ≤
        ((Finset.univ.filter (fun p : Fin L =>
          circleNorm (scaledFinitePowerJet c amp Y 0 ((A + (p.val : ℤ) : ℤ) : ℝ) - shift) ≤
            radius)).card : ℝ) / Y :=
      div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hYpos.le
    have hcount := hlargeShift amp W shift radius A L hlarge hband.2
      (abs_le_finitePowerAmplitude hcutoff amp) (finitePowerAmplitude_attained hcutoff amp)
      hradius hAlow hAhigh
    have htauGain : tau ≤ gain := htauUpper.trans (min_le_left _ _)
    have htauKappa : tau ≤ largeDerivativeKappa r :=
      (htauUpper.trans (min_le_right _ _)).trans (min_le_left _ _)
    have hgainTau : Y ^ (-gain) ≤ Y ^ (-tau) :=
      Real.rpow_le_rpow_of_exponent_le hY (by linarith)
    have hkappaTau : Y ^ (-largeDerivativeKappa r) ≤ Y ^ (-tau) :=
      Real.rpow_le_rpow_of_exponent_le hY (by linarith)
    calc
      ((Finset.univ.filter (fun p : Fin L =>
        I.contains (originalRetainedPowerPhase c scale multiplier ((Q : ℝ) ^ D)
          position reference ((A + (p.val : ℤ) : ℤ) : ℝ)))).card : ℝ) / Y
          ≤ ((L : ℝ) / Y) * (2 * radius) + 2 * Y ^ (-largeDerivativeKappa r) := hcard.trans hcount
      _ = ((L : ℝ) / Y) * I.length +
          (((L : ℝ) / Y) * (4 * Y ^ (-gain)) + 2 * Y ^ (-largeDerivativeKappa r)) := by
          dsimp only [radius]; ring
      _ ≤ ((L : ℝ) / Y) * I.length +
          (2 * (4 * Y ^ (-gain)) + 2 * Y ^ (-largeDerivativeKappa r)) := by
          refine add_le_add le_rfl (add_le_add ?_ le_rfl)
          exact mul_le_mul_of_nonneg_right hLratio (by positivity)
      _ ≤ ((L : ℝ) / Y) * I.length + (8 * Y ^ (-tau) + 2 * Y ^ (-tau)) := by
          linarith [hgainTau, hkappaTau]
      _ = ((L : ℝ) / Y) * I.length + 10 * Y ^ (-tau) := by ring
      _ ≤ ((L : ℝ) / Y) * I.length + powerRetainedArcConstant c scale r * Y ^ (-tau) := by
          have hconst : (10 : ℝ) ≤ powerRetainedArcConstant c scale r := by
            unfold powerRetainedArcConstant
            have h1 := finitePowerLargeCountConstant_pos c ⌊c⌋₊ r
            have h2 := retainedDerivLowerConstant_pos hc hscale
            linarith [inv_pos.mpr h2]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg hYpos.le _))
  · have hWsmall : W ≤ Y ^ (1 / 2 : ℝ) := le_of_not_gt hlarge
    let H : ℕ := ⌊Y ^ smallKappa⌋₊
    have hHpos : 0 < H := hHsmall.1
    have hHlow : Y ^ smallKappa / 2 ≤ (H : ℝ) := hHsmall.2.1
    have hHhigh : (H : ℝ) ≤ Y ^ smallKappa := hHsmall.2.2
    let loC := retainedDerivLowerConstant c scale
    have hloC : 0 < loC := retainedDerivLowerConstant_pos hc hscale
    let F := retainedPowerPhaseJet c scale multiplier ((Q : ℝ) ^ D) position reference
    have hchain := retainedPowerPhaseJet_chain c scale multiplier ((Q : ℝ) ^ D)
      position reference (a := (A : ℝ)) (b := (A : ℝ) + L) hm (hYpos.trans_le hAlow)
    have hposX1 : (position : ℝ) ≤ X := hposX.trans (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hXone hepsilonOne.le)
    have hrefX1 : (reference : ℝ) ≤ X := hrefX.trans (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hXone hepsilonOne.le)
    have hsigned := originalRetainedPowerPhase_deriv_bounds (c := c) (scale := scale)
      (multiplier := multiplier) (target := (Q : ℝ) ^ D) (X := X) (Y := Y)
      (position := position) (reference := reference) (a := (A : ℝ)) (b := (A : ℝ) + L)
      hc hscale hQDpos hXpos hYpos hm hmultLow hmultHigh hposX1 hrefX1 hne hAlow hAhigh
    have hmono := retainedPowerPhaseJet_deriv1_mono_or_anti hc hscale hQDpos hm
      position reference (a := (A : ℝ)) (b := (A : ℝ) + L) (hYpos.trans_le hAlow)
    have hloBound : loC * Y ^ (c - 1 - eta - 1) ≤
        loC * |(position : ℝ) - reference| * X ^ (c - 1) / ((Q : ℝ) ^ D * Y) := by
      have hpdiff : (1 : ℝ) ≤ |(position : ℝ) - reference| := by
        have hsub : (position : ℤ) - (reference : ℤ) ≠ 0 := by omega
        have hIntR : (1 : ℝ) ≤ ((|(position : ℤ) - (reference : ℤ)| : ℤ) : ℝ) := by
          exact_mod_cast Int.one_le_abs hsub
        simpa only [Int.cast_abs, Int.cast_sub, Int.cast_natCast] using hIntR
      have hXgap : X ^ (c - 1) / (Q : ℝ) ^ D ≥ Y ^ (c - 1 - eta) := by
        calc
          Y ^ (c - 1 - eta) ≤ X ^ (c - 1 - eta) :=
            Real.rpow_le_rpow hYpos.le hYleX hgap.le
          _ = X ^ (c - 1) / X ^ eta := Real.rpow_sub hXpos _ _
          _ ≤ X ^ (c - 1) / (Q : ℝ) ^ D :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hXpos.le _) hQDpos hQD
      calc
        loC * Y ^ (c - 1 - eta - 1) = loC * (Y ^ (c - 1 - eta) / Y) := by
          rw [Real.rpow_sub hYpos, Real.rpow_one]
        _ ≤ loC * ((|(position : ℝ) - reference| * X ^ (c - 1) / (Q : ℝ) ^ D) / Y) := by
          apply mul_le_mul_of_nonneg_left _ hloC.le
          apply div_le_div_of_nonneg_right _ hYpos.le
          rw [mul_div_assoc]
          simpa only [one_mul] using
            mul_le_mul hpdiff hXgap (Real.rpow_nonneg hYpos.le _) (by positivity)
        _ = _ := by ring
    have hupBound :
        retainedDerivUpperConstant c scale * |(position : ℝ) - reference| * X ^ (c - 1) /
            ((Q : ℝ) ^ D * Y) ≤
          upperCoeff * (Y ^ (1 / 2 : ℝ) / Y) := by
      have hcoeff := retainedDerivLower_small_amplitude_coeff_bound (c := c) (scale := scale)
        (multiplier := multiplier) (target := (Q : ℝ) ^ D) (X := X) (Y := Y) (W := W)
        (position := position) (reference := reference) hc hscale hQDpos hXpos hYpos hm
        hmultLow hcutoff (abs_le_finitePowerAmplitude hcutoff amp ⟨0, hcutoff⟩)
      exact hcoeff.trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hWsmall hYpos.le) hupperCoeff)
    have hupRatio : Y ^ (1 / 2 : ℝ) / Y = Y ^ (-(1 / 2 : ℝ)) := by
      calc
        Y ^ (1 / 2 : ℝ) / Y = Y ^ (1 / 2 : ℝ) / Y ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = Y ^ ((1 / 2 : ℝ) - 1) := by rw [Real.rpow_sub hYpos]
        _ = Y ^ (-(1 / 2 : ℝ)) := by congr 1; norm_num
    let E : ℝ := loC⁻¹ * Y ^ (-(c - 1 - eta))
    have hEnonneg : 0 ≤ E := mul_nonneg (inv_nonneg.mpr hloC.le) (Real.rpow_nonneg hYpos.le _)
    have hYE : Y * E = (loC * Y ^ (c - 1 - eta - 1))⁻¹ := by
      dsimp only [E]
      rw [Real.rpow_sub hYpos, Real.rpow_one, Real.rpow_neg hYpos.le]
      field_simp [hloC.ne', hYpos.ne', (Real.rpow_pos_of_pos hYpos (c - 1 - eta)).ne']
    let shift : ℝ := I.start + I.length / 2
    have hmode : ∀ k : ℤ, k ≠ 0 → |k| < (H : ℤ) →
        ‖intervalSum A L (fun y => e ((k : ℝ) * (F 0 (y : ℝ) - shift)))‖ ≤ Y * E := by
      intro k hk hkbd
      have hshift :
          ‖intervalSum A L (fun y => e ((k : ℝ) * (F 0 (y : ℝ) - shift)))‖ =
          ‖intervalSum A L (fun y => e ((k : ℝ) * F 0 (y : ℝ)))‖ := by
        have heq : (fun y : ℤ => e ((k : ℝ) * (F 0 (y : ℝ) - shift))) =
            (fun y : ℤ => e ((k : ℝ) * F 0 (y : ℝ) - (k : ℝ) * shift)) := by
          funext y; congr 1; ring
        rw [heq]
        exact norm_intervalSum_sub_shift A L (fun y => (k : ℝ) * F 0 (y : ℝ)) ((k : ℝ) * shift)
      rw [hshift]
      have hkAbs : (1 : ℝ) ≤ |(k : ℝ)| := by
        simpa only [Int.cast_abs] using (show (1 : ℝ) ≤ ((|k| : ℤ) : ℝ) by exact_mod_cast Int.one_le_abs hk)
      have hkUpper : |(k : ℝ)| ≤ Y ^ (1 / 4 : ℝ) := by
        have hkH : |(k : ℝ)| ≤ (H : ℝ) := by
          simpa only [Int.cast_abs] using (show ((|k| : ℤ) : ℝ) ≤ (H : ℝ) by exact_mod_cast hkbd.le)
        exact hkH.trans (hHhigh.trans (Real.rpow_le_rpow_of_exponent_le hY hsmallKappaLe14))
      have hgapk : 0 < loC * Y ^ (c - 1 - eta - 1) :=
        mul_pos hloC (Real.rpow_pos_of_pos hYpos _)
      have hhalfk : |(k : ℝ)| * (upperCoeff * Y ^ (-(1 / 2 : ℝ))) ≤ 1 / 2 := by
        calc
          |(k : ℝ)| * (upperCoeff * Y ^ (-(1 / 2 : ℝ)))
              ≤ Y ^ (1 / 4 : ℝ) * (upperCoeff * Y ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_right hkUpper (by positivity)
          _ = upperCoeff * (Y ^ (1 / 4 : ℝ) * Y ^ (-(1 / 2 : ℝ))) := by ring
          _ = upperCoeff * Y ^ (-(1 / 4 : ℝ)) := by
            rw [← Real.rpow_add hYpos]; congr 2; norm_num
          _ ≤ 1 / 2 := by
            rw [Real.rpow_zero] at hderivCap
            linarith
      let Gk : ℕ → ℝ → ℝ := fun j x => |(k : ℝ)| * F j x
      have hGkChain : DerivativeChainOn Gk 1 (A : ℝ) ((A : ℝ) + L) := by
        have hch1 := hchain.mono_order (by omega : 1 ≤ 2)
        constructor
        · intro j hj; exact continuousOn_const.mul (hch1.continuous j hj)
        · intro j hj x hx
          exact (hch1.derivative j hj x hx).const_mul |(k : ℝ)|
      have hGkSigned : SignedBoundsOn (Gk 1) (Ioo (A : ℝ) ((A : ℝ) + L))
          (loC * Y ^ (c - 1 - eta - 1)) (1 / 2) := by
        have h1 : loC * Y ^ (c - 1 - eta - 1) ≤
            |(k : ℝ)| * (loC * |(position : ℝ) - reference| * X ^ (c - 1) / ((Q : ℝ) ^ D * Y)) := by
          calc
            loC * Y ^ (c - 1 - eta - 1) = 1 * (loC * Y ^ (c - 1 - eta - 1)) := (one_mul _).symm
            _ ≤ |(k : ℝ)| * (loC * |(position : ℝ) - reference| * X ^ (c - 1) / ((Q : ℝ) ^ D * Y)) :=
              mul_le_mul hkAbs hloBound (by positivity) (by positivity)
        have h2 : |(k : ℝ)| * (retainedDerivUpperConstant c scale *
              |(position : ℝ) - reference| * X ^ (c - 1) / ((Q : ℝ) ^ D * Y)) ≤ 1 / 2 := by
          rw [hupRatio] at hupBound
          exact (mul_le_mul_of_nonneg_left hupBound (abs_nonneg _)).trans hhalfk
        rcases hsigned with hs | hs
        · left
          intro x hx
          have hx' := hs x hx
          dsimp only [Gk]
          constructor
          · exact h1.trans (mul_le_mul_of_nonneg_left hx'.1 (abs_nonneg _))
          · exact (mul_le_mul_of_nonneg_left hx'.2 (abs_nonneg _)).trans h2
        · right
          intro x hx
          have hx' := hs x hx
          dsimp only [Gk]
          constructor
          · calc
              -(1 / 2 : ℝ) ≤ -(|(k : ℝ)| * (retainedDerivUpperConstant c scale *
                  |(position : ℝ) - reference| * X ^ (c - 1) / ((Q : ℝ) ^ D * Y))) := by
                linarith [h2]
              _ = |(k : ℝ)| * -(retainedDerivUpperConstant c scale *
                  |(position : ℝ) - reference| * X ^ (c - 1) / ((Q : ℝ) ^ D * Y)) := by ring
              _ ≤ |(k : ℝ)| * F 1 x := mul_le_mul_of_nonneg_left hx'.1 (abs_nonneg _)
          · calc
              |(k : ℝ)| * F 1 x ≤ |(k : ℝ)| * -(loC * |(position : ℝ) - reference| * X ^ (c - 1) /
                  ((Q : ℝ) ^ D * Y)) := mul_le_mul_of_nonneg_left hx'.2 (abs_nonneg _)
              _ = -(|(k : ℝ)| * (loC * |(position : ℝ) - reference| * X ^ (c - 1) /
                  ((Q : ℝ) ^ D * Y))) := by ring
              _ ≤ -(loC * Y ^ (c - 1 - eta - 1)) := by linarith [h1]
      have hGkMono : MonotoneOn (Gk 1) (Ioo (A : ℝ) ((A : ℝ) + L)) ∨
          AntitoneOn (Gk 1) (Ioo (A : ℝ) ((A : ℝ) + L)) := by
        rcases hmono with hm1 | ha1
        · left; intro x hx y hy hxy
          exact mul_le_mul_of_nonneg_left (hm1 hx hy hxy) (abs_nonneg _)
        · right; intro x hx y hy hxy
          exact mul_le_mul_of_nonneg_left (ha1 hx hy hxy) (abs_nonneg _)
      have hfd := first_derivative_intervalSum A L hgapk hGkChain hGkSigned hGkMono
      rw [hYE]
      have hidAbs :
          ‖intervalSum A L (fun y => e ((k : ℝ) * F 0 (y : ℝ)))‖ =
            ‖intervalSum A L (fun y => e (Gk 0 (y : ℝ)))‖ := by
        rcases le_or_gt 0 (k : ℝ) with hkn | hkn
        · simp only [Gk, abs_of_nonneg hkn]
        · have heq : (fun y : ℤ => e ((k : ℝ) * F 0 (y : ℝ))) =
              (fun y : ℤ => e (-(Gk 0 (y : ℝ)))) := by
            funext y
            dsimp only [Gk]
            rw [abs_of_neg hkn]
            congr 1; ring
          rw [heq]
          exact norm_intervalSum_neg_phase A L (fun y => Gk 0 (y : ℝ))
      rw [hidAbs]
      simpa only [one_div] using hfd
    have hcount := original_interval_small_circle_count A (fun x => F 0 x - shift)
      (radius := I.length / 2) hYpos hHpos hEnonneg
      (div_nonneg I.length_nonneg (by norm_num)) hmode
    have hsub :
        Finset.univ.filter (fun p : Fin L =>
          I.contains (originalRetainedPowerPhase c scale multiplier ((Q : ℝ) ^ D)
            position reference ((A + (p.val : ℤ) : ℤ) : ℝ))) ⊆
        Finset.univ.filter (fun p : Fin L =>
          circleNorm (F 0 ((A + (p.val : ℤ) : ℤ) : ℝ) - shift) ≤ I.length / 2) := by
      intro p hp
      obtain ⟨_, hmem⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [F]
      rw [retainedPowerPhaseJet_zero]
      exact circleArc_contains_implies_circleNorm_sub I _ hmem
    have hcard :
        ((Finset.univ.filter (fun p : Fin L =>
          I.contains (originalRetainedPowerPhase c scale multiplier ((Q : ℝ) ^ D)
            position reference ((A + (p.val : ℤ) : ℤ) : ℝ)))).card : ℝ) / Y ≤
        ((Finset.univ.filter (fun p : Fin L =>
          circleNorm (F 0 ((A + (p.val : ℤ) : ℤ) : ℝ) - shift) ≤ I.length / 2)).card : ℝ) / Y :=
      div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hYpos.le
    have hsq : (Y ^ (smallKappa / 2) / 2) ^ 2 ≤ (H : ℝ) := by
      have hpow : (Y ^ (smallKappa / 2)) ^ 2 = Y ^ smallKappa := by
        rw [← Real.rpow_natCast (Y ^ (smallKappa / 2)) 2, ← Real.rpow_mul hYpos.le]
        congr 1; ring
      calc
        (Y ^ (smallKappa / 2) / 2) ^ 2 = (Y ^ (smallKappa / 2)) ^ 2 / 4 := by ring
        _ = Y ^ smallKappa / 4 := by rw [hpow]
        _ ≤ Y ^ smallKappa / 2 := by linarith [Real.rpow_nonneg hYpos.le smallKappa]
        _ ≤ (H : ℝ) := hHlow
    have hsqrtLow : Y ^ (smallKappa / 2) / 2 ≤ Real.sqrt (H : ℝ) := Real.le_sqrt_of_sq_le hsq
    have htwoSqrt : 2 / Real.sqrt (H : ℝ) ≤ 4 * Y ^ (-(smallKappa / 2)) := by
      calc
        2 / Real.sqrt (H : ℝ) ≤ 2 / (Y ^ (smallKappa / 2) / 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrtLow
        _ = 4 * (Y ^ (smallKappa / 2))⁻¹ := by ring
        _ = 4 * Y ^ (-(smallKappa / 2)) := by rw [Real.rpow_neg hYpos.le]
    have hterm1 : ((L : ℝ) / Y) * (2 / Real.sqrt (H : ℝ)) ≤ Y ^ (-tau) := by
      have htau1 : -(smallKappa / 4) ≤ -tau := by
        have : tau ≤ smallKappa / 4 := by
          have := htauUpper.trans (min_le_right _ _)
          have := this.trans (min_le_right _ _)
          dsimp only [smallKappa]
          rcases le_total (1 / 4 : ℝ) ((c - 1 - eta) / 4) with hmin | hmin
          · rw [min_eq_left hmin]; linarith [min_le_left (1 / 16 : ℝ) ((c - 1 - eta) / 16)]
          · rw [min_eq_right hmin]; linarith [min_le_right (1 / 16 : ℝ) ((c - 1 - eta) / 16)]
        linarith
      calc
        ((L : ℝ) / Y) * (2 / Real.sqrt (H : ℝ)) ≤ 2 * (4 * Y ^ (-(smallKappa / 2))) :=
          mul_le_mul hLratio htwoSqrt (by positivity) (by norm_num)
        _ = 8 * Y ^ (-(smallKappa / 2)) := by ring
        _ ≤ Y ^ (-(smallKappa / 4)) := hsqrtSmall
        _ ≤ Y ^ (-tau) := Real.rpow_le_rpow_of_exponent_le hY htau1
    have hterm2 : (H : ℝ) * E ≤ loC⁻¹ * Y ^ (-tau) := by
      have hexp : smallKappa - (c - 1 - eta) ≤ -tau := by
        have h1 : smallKappa ≤ (c - 1 - eta) / 4 := min_le_right _ _
        have h2 : tau ≤ (c - 1 - eta) / 16 :=
          ((htauUpper.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
        linarith
      calc
        (H : ℝ) * E ≤ Y ^ smallKappa * (loC⁻¹ * Y ^ (-(c - 1 - eta))) :=
          mul_le_mul_of_nonneg_right hHhigh hEnonneg
        _ = loC⁻¹ * (Y ^ smallKappa * Y ^ (-(c - 1 - eta))) := by ring
        _ = loC⁻¹ * Y ^ (smallKappa - (c - 1 - eta)) := by
          rw [← Real.rpow_add hYpos]; congr 2
        _ ≤ loC⁻¹ * Y ^ (-tau) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY hexp) (inv_nonneg.mpr hloC.le)
    calc
      ((Finset.univ.filter (fun p : Fin L =>
        I.contains (originalRetainedPowerPhase c scale multiplier ((Q : ℝ) ^ D)
          position reference ((A + (p.val : ℤ) : ℤ) : ℝ)))).card : ℝ) / Y
          ≤ ((L : ℝ) / Y) * (2 * (I.length / 2) + 2 / Real.sqrt (H : ℝ)) + (H : ℝ) * E :=
            hcard.trans hcount
      _ = ((L : ℝ) / Y) * I.length +
          (((L : ℝ) / Y) * (2 / Real.sqrt (H : ℝ)) + (H : ℝ) * E) := by ring
      _ ≤ ((L : ℝ) / Y) * I.length + (Y ^ (-tau) + loC⁻¹ * Y ^ (-tau)) :=
        add_le_add le_rfl (add_le_add hterm1 hterm2)
      _ ≤ ((L : ℝ) / Y) * I.length + powerRetainedArcConstant c scale r * Y ^ (-tau) := by
        have hconst : 1 + loC⁻¹ ≤ powerRetainedArcConstant c scale r := by
          unfold powerRetainedArcConstant
          have h1 := finitePowerLargeCountConstant_pos c ⌊c⌋₊ r
          dsimp only [loC]; linarith
        calc
          ((L : ℝ) / Y) * I.length + (Y ^ (-tau) + loC⁻¹ * Y ^ (-tau))
              = ((L : ℝ) / Y) * I.length + (1 + loC⁻¹) * Y ^ (-tau) := by ring
          _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg hYpos.le _))

end GelfondSarnak.PowerTransfer
