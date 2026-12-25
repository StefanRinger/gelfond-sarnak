module

public import GelfondSarnak.Local.WindowCounts
public import GelfondSarnak.Local.UpperIteration
public import GelfondSarnak.Differencing.Iteration

@[expose] public section

/-! # Fixed upper-stage copy and direction budgets -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local

/-- A fixed copy cap after each stage. The extra direction allows neutral padding and guarantees
twist removal. -/
def upperStageCopyCap (windows twist : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => upperStageCopyCap windows twist e *
      2 ^ (windows * upperStageCopyCap windows twist e + twist + 1)

/-- A fixed direction cap, chosen from original window counts before all data and frequencies. -/
def upperStageDirectionCap (windows twist e : ℕ) : ℕ :=
  windows * upperStageCopyCap windows twist e + twist + 1

/-- Paper: `b:sp-iteration`, every fixed direction allocation is nonempty and exceeds the twist
degree. -/
theorem upperStageDirectionCap_gt_twist (windows twist e : ℕ) :
    twist < upperStageDirectionCap windows twist e := by
  unfold upperStageDirectionCap
  omega

/-- Paper: `b:sp-iteration`, the copy count is exactly the product of all previous cube sizes. -/
theorem upperStageCopyCap_eq_twoPow (windows twist e : ℕ) :
    upperStageCopyCap windows twist e =
      2 ^ upperDirectionTotal (upperStageDirectionCap windows twist) e := by
  induction e with
  | zero => simp [upperStageCopyCap, upperDirectionTotal]
  | succ e ih =>
    change upperStageCopyCap windows twist e * 2 ^ upperStageDirectionCap windows twist e = _
    rw [show upperDirectionTotal (upperStageDirectionCap windows twist) (e + 1) =
      upperDirectionTotal (upperStageDirectionCap windows twist) e + upperStageDirectionCap windows twist e by
        simp [upperDirectionTotal, Finset.sum_range_succ], pow_add, ih]

/-- Paper: `b:sp-iteration`, one independent direction per current assigned window fits the fixed
cap. -/
theorem upperStageDirectionCap_covers {windows actual copies twist e : ℕ}
    (hactual : actual ≤ windows) (hcopies : copies ≤ upperStageCopyCap windows twist e) :
    actual * copies + twist < upperStageDirectionCap windows twist e := by
  have hh := Nat.mul_le_mul hactual hcopies
  unfold upperStageDirectionCap
  omega

/-- Paper: `b:sp-iteration`, the exact original powers have enough room for every bounded cube face.
-/
theorem upper_leaf_margin {Q F a : ℕ} (hF : 1 ≤ F) (hQ : 1 ≤ Q) (ha : a + 1 ≤ Q) :
    (a + 1) * Q ^ (2 * F) ≤ Q ^ (10 * F) := by
  calc
    _ ≤ Q * Q ^ (2 * F) := Nat.mul_le_mul_right _ ha
    _ = Q ^ (2 * F + 1) := by rw [pow_succ, Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by omega : 0 < Q) (by omega)

/-- Paper: `b:sp-iteration`, the original interval error is `O(1/Q)` with its explicit finite cube
constant. -/
theorem vdError_le_inverse_radix {Q B L a : ℕ} (hQ : 0 < Q) (hL : 0 < L)
    (hratio : B * Q ≤ L) :
    vdError a B L ≤ 6 * ((2 : ℝ) ^ a - 1) / Q := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hf : 0 ≤ 6 * ((2 : ℝ) ^ a - 1) := by
    have hh : (1 : ℝ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
    positivity
  have hr : (B : ℝ) / L ≤ 1 / Q := by
    apply (div_le_div_iff₀ hLr hQr).2
    simpa only [one_mul] using (show (B : ℝ) * Q ≤ L by exact_mod_cast hratio)
  calc
    vdError a B L = 6 * ((2 : ℝ) ^ a - 1) * ((B : ℝ) / L) := by unfold vdError; ring
    _ ≤ 6 * ((2 : ℝ) ^ a - 1) * (1 / Q) := mul_le_mul_of_nonneg_left hr hf
    _ = _ := by ring

/-- Paper: `b:sp-iteration`, the full accumulated error remains one fixed constant divided by the
common radix. -/
theorem upperIterationError_div (directions : ℕ → ℕ) (constant : ℕ → ℝ) (Q : ℝ) (n : ℕ) :
    upperIterationError directions (fun j => constant j / Q) n =
      upperIterationError directions constant n / Q := by
  induction n with
  | zero => simp [upperIterationError]
  | succ n ih => simp only [upperIterationError, ih, mul_div_assoc, add_div]

end GelfondSarnak.Local
