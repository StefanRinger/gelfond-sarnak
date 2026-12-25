import GelfondSarnak.Power.LevelCounting
import GelfondSarnak.Power.SignedDifferences

/-! # Original integer-level counting for both actual derivative signs -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Set

namespace GelfondSarnak.PowerTransfer

/-- Paper: b:sp-analytic. The original elementary level count
applies to either actual derivative sign on the unchanged real interval.
Negation preserves the original circle event exactly. -/
theorem card_near_integer_of_signed_deriv_bounds (sample : Finset ℤ)
    (F : ℕ → ℝ → ℝ) {first last lower upper radius : ℝ}
    (hinterval : first ≤ last) (hlower : 0 < lower) (hradius : 0 ≤ radius)
    (hsample : ∀ n ∈ sample, (n : ℝ) ∈ Icc first last)
    (hchain : DerivativeChainOn F 1 first last)
    (hbounds : SignedBoundsOn (F 1) (Ioo first last) lower upper) :
    ((sample.filter (fun n : ℤ => circleNorm (F 0 n) ≤ radius)).card : ℝ) ≤
      (upper * (last - first) + 2 * radius + 1) * (2 * radius / lower + 1) := by
  have hcontinuous := hchain.continuous 0 (by omega)
  have hdifferentiable : DifferentiableOn ℝ (F 0) (Ioo first last) := by
    intro x hx
    exact (hchain.derivative 0 (by omega) x hx).differentiableAt.differentiableWithinAt
  rcases hbounds with hbounds | hbounds
  · apply card_near_integer_of_deriv_bounds sample hinterval hlower hradius
      hsample hcontinuous hdifferentiable
    intro x hx
    rw [(hchain.derivative 0 (by omega) x hx).deriv]
    exact hbounds x hx
  · have hnegative := card_near_integer_of_deriv_bounds sample
      (f := fun x => -F 0 x) hinterval hlower hradius hsample
      hcontinuous.neg hdifferentiable.neg (by
        intro x hx
        rw [deriv.fun_neg, (hchain.derivative 0 (by omega) x hx).deriv]
        have h := hbounds x hx
        exact ⟨by linarith [h.2], by linarith [h.1]⟩)
    simpa only [circleNorm_neg] using hnegative

end GelfondSarnak.PowerTransfer
