module

public import GelfondSarnak.Differencing.Weyl

@[expose] public section

/-! # Explicit inverse consequences of the interval Weyl bound -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak

open Polynomial
open scoped BigOperators

/-- Paper: a:weyl, a:weyl-inverse. A large mean forces a near-integral factorial product when all
three explicit errors are smaller. -/
theorem interval_weyl_inverse {k B L : ℕ} (hk : 2 ≤ k) (hB : 0 < B) (hL : 0 < L)
    (P : ℝ[X]) (hP : P.natDegree ≤ k) (A : ℤ) (eta gap : ℝ)
    (heta : 0 ≤ eta) (hgap : 0 < gap)
    (hlarge : eta ≤ ‖intervalMean A L (fun y => e (P.eval (y : ℝ)))‖)
    (herror : (k - 1 : ℕ) / (B : ℝ) + vdError (k - 1) B L + 1 / (2 * L * gap) <
      eta ^ (2 ^ (k - 1))) :
    ∃ h : Fin (k - 1) → ℕ, (∀ i, 1 ≤ h i ∧ h i ≤ B) ∧
      circleNorm ((k.factorial : ℝ) * P.coeff k * ∏ i, (h i : ℝ)) < gap := by
  by_contra hn
  have hsep : ∀ h : Fin (k - 1) → ℕ, (∀ i, 1 ≤ h i ∧ h i ≤ B) →
      gap ≤ circleNorm ((k.factorial : ℝ) * P.coeff k * ∏ i, (h i : ℝ)) := by
    intro h hh
    exact le_of_not_gt (fun hc => hn ⟨h, hh, hc⟩)
  have hb := interval_weyl hk hB hL P hP A gap hgap hsep
  have hp := pow_le_pow_left₀ heta hlarge (2 ^ (k - 1))
  exact (not_lt_of_ge (hp.trans hb)) herror

/-- Paper: a:weyl-inverse. The inverse Weyl witness is a positive common multiplier of explicit
polynomial size. -/
theorem interval_weyl_inverse_multiplier {k B L : ℕ} (hk : 2 ≤ k) (hB : 0 < B) (hL : 0 < L)
    (P : ℝ[X]) (hP : P.natDegree ≤ k) (A : ℤ) (eta gap : ℝ)
    (heta : 0 ≤ eta) (hgap : 0 < gap)
    (hlarge : eta ≤ ‖intervalMean A L (fun y => e (P.eval (y : ℝ)))‖)
    (herror : (k - 1 : ℕ) / (B : ℝ) + vdError (k - 1) B L + 1 / (2 * L * gap) <
      eta ^ (2 ^ (k - 1))) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ k.factorial * B ^ (k - 1) ∧ k.factorial ∣ q ∧
      circleNorm ((q : ℝ) * P.coeff k) < gap := by
  obtain ⟨h, hh, hc⟩ := interval_weyl_inverse hk hB hL P hP A eta gap heta hgap hlarge herror
  refine ⟨k.factorial * ∏ i, h i, ?_, ?_, dvd_mul_right _ _, ?_⟩
  · apply Nat.succ_le_of_lt
    exact Nat.mul_pos (Nat.factorial_pos _) (Finset.prod_pos (fun i hi => (hh i).1))
  · apply Nat.mul_le_mul_left
    calc
      (∏ i : Fin (k - 1), h i) ≤ ∏ _i : Fin (k - 1), B :=
        Finset.prod_le_prod (fun i hi => (hh i).2)
      _ = B ^ (k - 1) := by simp
  · convert hc using 1
    push_cast
    ring

end GelfondSarnak
