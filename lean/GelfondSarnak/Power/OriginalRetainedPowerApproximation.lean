import GelfondSarnak.Power.OriginalRetainedPowerCoefficients
import GelfondSarnak.Power.OriginalShiftedPowerApproximation

/-! # The actual retained difference at growing original positions

Both true position Taylor errors are paid under the original Q^D
denominator, uniformly before the original positions and multiplier.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Filter

namespace GelfondSarnak.PowerTransfer

/-- Paper: b:sp-base. The literal retained original offset phase. -/
def originalRetainedPowerPhase (c scale multiplier target : ℝ)
    (position reference : ℕ) (x : ℝ) : ℝ :=
  scale * ((multiplier * x + (position : ℝ)) ^ c -
    (multiplier * x + (reference : ℝ)) ^ c) / target

/-- Paper: b:sp-pbox, b:sp-base. The two actual shifted-power
remainders give the genuine retained approximation. The original target
Q^D remains visible in the exact error, rather than being dropped or
replaced by an assumed amplitude band. -/
theorem eventually_original_retained_power_approximation
    (c scale : ℝ) (cutoff : ℕ) {epsilon gain : ℝ}
    (hepsilon : epsilon < 1) (hgain : 0 < gain)
    (herrorBudget : c - (cutoff + 1 : ℕ) + epsilon * ((cutoff + 1 : ℕ) : ℝ) + gain < 0) :
    ∀ᶠ Y : ℝ in atTop, ∀ (X rho multiplier : ℝ) (position reference Q D : ℕ) (x : ℝ),
      X = Y ^ rho → 1 ≤ rho → 0 < multiplier →
      (1 / 4 : ℝ) ≤ normalizedPowerMultiplier X Y multiplier →
      normalizedPowerMultiplier X Y multiplier ≤ 4 →
      (position : ℝ) ≤ X ^ epsilon → (reference : ℝ) ≤ X ^ epsilon → 1 ≤ Q →
      Y ≤ x → x ≤ 3 * Y →
      |originalRetainedPowerPhase c scale multiplier ((Q : ℝ) ^ D) position reference x -
        scaledFinitePowerJet c
          (originalRetainedPowerAmplitude c scale cutoff Y multiplier ((Q : ℝ) ^ D) position reference)
          Y 0 x| ≤ 2 * Y ^ (-gain) / (Q : ℝ) ^ D := by
  filter_upwards [eventually_original_shifted_power_approximation c scale cutoff
    hepsilon hgain herrorBudget] with Y herror
  intro X rho multiplier position reference Q D x hscale hrho hmultiplier hellLow hellHigh
    hposition hreference hQ hxlow hxhigh
  have hp := herror X rho multiplier position x hscale hrho hmultiplier hellLow hellHigh
    (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hposition) hxlow hxhigh
  have hr := herror X rho multiplier reference x hscale hrho hmultiplier hellLow hellHigh
    (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hreference) hxlow hxhigh
  have htargetPos : (0 : ℝ) < (Q : ℝ) ^ D :=
    pow_pos (by exact_mod_cast (show 0 < Q by omega)) _
  rw [originalRetainedPowerAmplitude_phase]
  let fp := scale * (multiplier * x + (position : ℝ)) ^ c
  let fr := scale * (multiplier * x + (reference : ℝ)) ^ c
  let ap := scaledFinitePowerJet (c + 1)
    (originalShiftedPowerAmplitude c scale cutoff Y multiplier position) Y 0 x
  let ar := scaledFinitePowerJet (c + 1)
    (originalShiftedPowerAmplitude c scale cutoff Y multiplier reference) Y 0 x
  have hidentity : originalRetainedPowerPhase c scale multiplier ((Q : ℝ) ^ D) position reference x -
      (ap - ar) / (Q : ℝ) ^ D = ((fp - ap) - (fr - ar)) / (Q : ℝ) ^ D := by
    dsimp only [originalRetainedPowerPhase, fp, fr]
    ring
  rw [hidentity, abs_div, abs_of_pos htargetPos]
  apply div_le_div_of_nonneg_right _ htargetPos.le
  have htriangle : |(fp - ap) - (fr - ar)| ≤ |fp - ap| + |fr - ar| := by
    simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (fp - ap) 0 (fr - ar)
  exact htriangle.trans (by change |fp - ap| + |fr - ar| ≤ _; linarith)

/-- Paper: b:sp-base. The actual two-sided closed offset events are
transported on the same original population with the full target-scaled
Taylor error. Both moving positions remain after the common threshold. -/
theorem eventually_original_retained_closed_circle_inclusions
    (c scale : ℝ) (cutoff : ℕ) {epsilon gain : ℝ}
    (hepsilon : epsilon < 1) (hgain : 0 < gain)
    (herrorBudget : c - (cutoff + 1 : ℕ) + epsilon * ((cutoff + 1 : ℕ) : ℝ) + gain < 0) :
    ∀ᶠ Y : ℝ in atTop, ∀ (X rho multiplier : ℝ) (position reference Q D : ℕ)
      (sample : Finset ℤ) (radius : ℝ),
      X = Y ^ rho → 1 ≤ rho → 0 < multiplier →
      (1 / 4 : ℝ) ≤ normalizedPowerMultiplier X Y multiplier →
      normalizedPowerMultiplier X Y multiplier ≤ 4 →
      (position : ℝ) ≤ X ^ epsilon → (reference : ℝ) ≤ X ^ epsilon → 1 ≤ Q →
      (∀ n ∈ sample, Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 3 * Y) →
      let actual := fun n : ℤ => originalRetainedPowerPhase c scale multiplier ((Q : ℝ) ^ D) position reference n
      let approximate := fun n : ℤ => scaledFinitePowerJet c
        (originalRetainedPowerAmplitude c scale cutoff Y multiplier ((Q : ℝ) ^ D) position reference) Y 0 n
      let error := 2 * Y ^ (-gain) / (Q : ℝ) ^ D
      sample.filter (fun n => circleNorm (actual n) ≤ radius) ⊆
        sample.filter (fun n => circleNorm (approximate n) ≤ radius + error) ∧
      sample.filter (fun n => circleNorm (approximate n) ≤ radius) ⊆
        sample.filter (fun n => circleNorm (actual n) ≤ radius + error) := by
  filter_upwards [eventually_original_retained_power_approximation c scale cutoff
    hepsilon hgain herrorBudget] with Y herror
  intro X rho multiplier position reference Q D sample radius hscale hrho hmultiplier
    hellLow hellHigh hposition hreference hQ hsample
  apply original_error_closed_circle_inclusions
  intro n hn
  exact herror X rho multiplier position reference Q D n hscale hrho hmultiplier
    hellLow hellHigh hposition hreference hQ (hsample n hn).1 (hsample n hn).2

end GelfondSarnak.PowerTransfer
