module

public import GelfondSarnak.Foundation.CharactersCore
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-! # Exact rounding geometry of the selected target modulus -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.TestGeometry

/-- Paper: b:mb-targetrange. A height rounded upwards on a logarithmic grid. -/
def ceilingHeight (Q : ℕ) (N a : ℝ) : ℕ := ⌈a * Real.logb (Q : ℝ) N⌉₊

/-- Paper: b:mb-targetrange. The selected height subtracts the rounded defect band. -/
def selectedHeight (Q : ℕ) (N alpha beta : ℝ) : ℕ :=
  ceilingHeight Q N (beta + alpha) - ceilingHeight Q N alpha

/-- Paper: b:mb-targetrange. The natural ceiling introduces less than one height unit. -/
theorem ceilingHeight_bounds {Q : ℕ} (hQ : 2 ≤ Q) {N a : ℝ}
    (hN : 1 ≤ N) (ha : 0 ≤ a) :
    a * Real.logb (Q : ℝ) N ≤ (ceilingHeight Q N a : ℝ) ∧
      (ceilingHeight Q N a : ℝ) < a * Real.logb (Q : ℝ) N + 1 := by
  have hQreal : 1 < (Q : ℝ) := by exact_mod_cast hQ
  exact ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (mul_nonneg ha (Real.logb_nonneg hQreal hN))⟩

/-- Paper: b:mb-targetrange. -/
theorem ceilingHeight_mono {Q : ℕ} (hQ : 2 ≤ Q) {N a b : ℝ}
    (hN : 1 ≤ N) (hab : a ≤ b) : ceilingHeight Q N a ≤ ceilingHeight Q N b := by
  apply Nat.ceil_mono
  exact mul_le_mul_of_nonneg_right hab (Real.logb_nonneg (by exact_mod_cast hQ) hN)

/-- Paper: b:mb-targetrange. Logarithmic powers are exact before rounding. -/
theorem rpow_logarithmic_scale {Q : ℕ} (hQ : 2 ≤ Q) {N : ℝ}
    (hN : 0 < N) (a : ℝ) :
    (Q : ℝ) ^ (a * Real.logb (Q : ℝ) N) = N ^ a := by
  have hQreal : 1 < (Q : ℝ) := by exact_mod_cast hQ
  rw [mul_comm a, Real.rpow_mul (by positivity),
    Real.rpow_logb (by positivity) (ne_of_gt hQreal) hN]

/-- Paper: b:mb-targetrange. Every rounded grid modulus lies between the intended power and one grid
factor above it. -/
theorem ceiling_modulus_bounds {Q : ℕ} (hQ : 2 ≤ Q) {N a : ℝ}
    (hN : 1 ≤ N) (ha : 0 ≤ a) :
    N ^ a ≤ ((Q ^ ceilingHeight Q N a : ℕ) : ℝ) ∧
      ((Q ^ ceilingHeight Q N a : ℕ) : ℝ) ≤ (Q : ℝ) * N ^ a := by
  have hQreal : 1 < (Q : ℝ) := by exact_mod_cast hQ
  have hb := ceilingHeight_bounds hQ hN ha
  rw [Nat.cast_pow, ← Real.rpow_natCast]
  constructor
  · rw [← rpow_logarithmic_scale hQ (by linarith) a]
    exact Real.rpow_le_rpow_of_exponent_le hQreal.le hb.1
  · calc
      (Q : ℝ) ^ (ceilingHeight Q N a : ℝ) ≤
          (Q : ℝ) ^ (a * Real.logb (Q : ℝ) N + 1) :=
        Real.rpow_le_rpow_of_exponent_le hQreal.le hb.2.le
      _ = (Q : ℝ) * N ^ a := by
        rw [Real.rpow_add_one (by positivity), rpow_logarithmic_scale hQ (by linarith)]
        ring

/-- Paper: b:mb-targetrange. The two roundings leave an error of at most one in the selected height.
-/
theorem selectedHeight_bounds {Q : ℕ} (hQ : 2 ≤ Q) {N alpha beta : ℝ}
    (hN : 1 ≤ N) (ha : 0 ≤ alpha) (hb : 0 ≤ beta) :
    beta * Real.logb (Q : ℝ) N - 1 ≤ (selectedHeight Q N alpha beta : ℝ) ∧
      (selectedHeight Q N alpha beta : ℝ) ≤ beta * Real.logb (Q : ℝ) N + 1 := by
  have hle : ceilingHeight Q N alpha ≤ ceilingHeight Q N (beta + alpha) :=
    ceilingHeight_mono hQ hN (by linarith)
  have hlow := ceilingHeight_bounds hQ hN ha
  have hhigh := ceilingHeight_bounds hQ hN (add_nonneg hb ha)
  unfold selectedHeight
  rw [Nat.cast_sub hle]
  constructor <;> nlinarith

/-- Paper: b:mb-targetrange. The selected height is positive once the logarithmic scale is at least
two. -/
theorem selectedHeight_pos {Q : ℕ} (hQ : 2 ≤ Q) {N alpha beta : ℝ}
    (hN : 1 ≤ N) (ha : 0 ≤ alpha) (hb : 0 ≤ beta)
    (hscale : 2 ≤ beta * Real.logb (Q : ℝ) N) : 1 ≤ selectedHeight Q N alpha beta := by
  have h := (selectedHeight_bounds hQ hN ha hb).1
  have hreal : (1 : ℝ) ≤ selectedHeight Q N alpha beta := by linarith
  exact_mod_cast hreal

/-- Paper: b:mb-targetrange. The selected modulus has the exact prescribed interval, including both
rounding factors. -/
theorem selected_modulus_bounds {Q : ℕ} (hQ : 2 ≤ Q) {N alpha beta : ℝ}
    (hN : 1 ≤ N) (ha : 0 ≤ alpha) (hb : 0 ≤ beta) :
    N ^ beta / Q ≤ ((Q ^ selectedHeight Q N alpha beta : ℕ) : ℝ) ∧
      ((Q ^ selectedHeight Q N alpha beta : ℕ) : ℝ) ≤ (Q : ℝ) * N ^ beta := by
  have hQreal : 1 < (Q : ℝ) := by exact_mod_cast hQ
  have hbounds := selectedHeight_bounds hQ hN ha hb
  rw [Nat.cast_pow, ← Real.rpow_natCast]
  constructor
  · calc
      N ^ beta / Q = (Q : ℝ) ^ (beta * Real.logb (Q : ℝ) N - 1) := by
        rw [Real.rpow_sub_one (by positivity), rpow_logarithmic_scale hQ (by linarith)]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hQreal.le hbounds.1
  · calc
      (Q : ℝ) ^ (selectedHeight Q N alpha beta : ℝ) ≤
          (Q : ℝ) ^ (beta * Real.logb (Q : ℝ) N + 1) :=
        Real.rpow_le_rpow_of_exponent_le hQreal.le hbounds.2
      _ = _ := by
        rw [Real.rpow_add_one (by positivity), rpow_logarithmic_scale hQ (by linarith)]
        ring

/-- Paper: b:mb-targetrange. The ratio of lower and selected moduli is exactly the rounded defect
band. -/
theorem selected_modulus_ratio {Q : ℕ} (hQ : 2 ≤ Q) {N alpha beta : ℝ}
    (hN : 1 ≤ N) (hb : 0 ≤ beta) :
    Q ^ ceilingHeight Q N (beta + alpha) / Q ^ selectedHeight Q N alpha beta =
      Q ^ ceilingHeight Q N alpha := by
  have hle : ceilingHeight Q N alpha ≤ ceilingHeight Q N (beta + alpha) :=
    ceilingHeight_mono hQ hN (by linarith)
  have he : ceilingHeight Q N (beta + alpha) =
      selectedHeight Q N alpha beta + ceilingHeight Q N alpha := by
    unfold selectedHeight
    omega
  conv_lhs => rw [he, pow_add]
  exact Nat.mul_div_right _ (pow_pos (by omega) _)

/-- Paper: b:mb-targetrange. The defect-band ratio has the exact claimed size. -/
theorem selected_modulus_ratio_bounds {Q : ℕ} (hQ : 2 ≤ Q) {N alpha beta : ℝ}
    (hN : 1 ≤ N) (ha : 0 ≤ alpha) (hb : 0 ≤ beta) :
    N ^ alpha ≤ ((Q ^ ceilingHeight Q N (beta + alpha) /
      Q ^ selectedHeight Q N alpha beta : ℕ) : ℝ) ∧
    ((Q ^ ceilingHeight Q N (beta + alpha) /
      Q ^ selectedHeight Q N alpha beta : ℕ) : ℝ) ≤ (Q : ℝ) * N ^ alpha := by
  rw [selected_modulus_ratio hQ hN hb]
  exact ceiling_modulus_bounds hQ hN ha

end GelfondSarnak.TestGeometry
