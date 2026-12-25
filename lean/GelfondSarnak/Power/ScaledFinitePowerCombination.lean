import GelfondSarnak.Power.FinitePowerCombination

/-! # Actual derivatives of the normalized finite power combination

The normalized variable is exactly `x / Y`. Differentiation is performed in
the original variable `x`, so the kth jet carries precisely the factor
`Y ^ (-k)`. The polynomialization and upper derivative bound retain the
original amplitudes and are uniform in the positive scale.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical Set
open scoped BigOperators

namespace GelfondSarnak.PowerTransfer

/-- Paper: b:sp-analytic. The actual kth derivative profile of the
finite combination in the normalized variable `x / Y`. -/
def scaledFinitePowerJet {s : ℕ} (c : ℝ) (amplitude : Fin s → ℝ)
    (Y : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  finitePowerJet c amplitude 0 k (x / Y) / Y ^ k

/-- Paper: b:sp-analytic. The zeroth scaled jet is the literal
normalized finite combination from the paper. -/
theorem scaledFinitePowerJet_zero {s : ℕ} (c : ℝ)
    (amplitude : Fin s → ℝ) (Y x : ℝ) :
    scaledFinitePowerJet c amplitude Y 0 x =
      ∑ index : Fin s, amplitude index *
        (x / Y) ^ (c - (index.val + 1 : ℕ)) := by
  simp only [scaledFinitePowerJet, pow_zero, div_one, finitePowerJet_zero, add_zero]

/-- Paper: b:sp-analytic. The scaled profiles form a genuine
derivative chain on the unchanged positive original interval. -/
theorem scaledFinitePowerJet_chain {s : ℕ} (c : ℝ)
    (amplitude : Fin s → ℝ) {Y : ℝ} (hY : 0 < Y)
    (order : ℕ) {a b : ℝ} (ha : 0 < a) :
    DerivativeChainOn (scaledFinitePowerJet c amplitude Y) order a b := by
  have hchain := finitePowerJet_chain c amplitude 0 order
    (a := a / Y) (b := b / Y) (by simpa only [add_zero] using div_pos ha hY)
  constructor
  · intro k hk
    exact ((hchain.continuous k hk).comp
      (continuous_id.div_const Y).continuousOn (by
        intro x hx
        exact ⟨div_le_div_of_nonneg_right hx.1 hY.le,
          div_le_div_of_nonneg_right hx.2 hY.le⟩)).div_const (Y ^ k)
  · intro k hk x hx
    have hxscaled : x / Y ∈ Ioo (a / Y) (b / Y) :=
      ⟨(div_lt_div_iff_of_pos_right hY).mpr hx.1,
        (div_lt_div_iff_of_pos_right hY).mpr hx.2⟩
    have hd := ((hchain.derivative k hk (x / Y) hxscaled).comp x
      ((hasDerivAt_id x).div_const Y)).div_const (Y ^ k)
    convert hd using 1
    · ext z
      rfl
    · simp only [scaledFinitePowerJet, pow_succ]
      field_simp [hY.ne']

/-- Paper: b:sp-analytic. The paper's scale and positive-power
normalization produce exactly the coefficient polynomial, without a remainder. -/
theorem scaledFinitePowerJet_polynomialization {s : ℕ} (c : ℝ)
    (amplitude : Fin s → ℝ) {Y : ℝ} (hY : 0 < Y) (k : ℕ)
    {x : ℝ} (hx : 0 < x) :
    Y ^ k * (x / Y) ^ ((k : ℝ) + s - c) *
        scaledFinitePowerJet c amplitude Y k x =
      (finitePowerPolynomial c amplitude k).eval (x / Y) := by
  have hpositive : 0 < x / Y := div_pos hx hY
  calc
    Y ^ k * (x / Y) ^ ((k : ℝ) + s - c) *
        scaledFinitePowerJet c amplitude Y k x =
        (x / Y) ^ ((k : ℝ) + s - c) *
          finitePowerJet c amplitude 0 k (x / Y) := by
      unfold scaledFinitePowerJet
      field_simp [hY.ne']
    _ = (finitePowerPolynomial c amplitude k).eval (x / Y) := by
      simpa only [add_zero] using
        finitePowerJet_polynomialization c amplitude 0 k (x := x / Y)
          (by simpa only [add_zero] using hpositive)

/-- Paper: b:sp-analytic. A fixed positive upper derivative
constant, chosen before every amplitude and every growing scale. -/
def finitePowerDerivativeUpperConstant (c : ℝ) (s k : ℕ) : ℝ :=
  1 + ∑ index : Fin s, powerDerivativeUpper (c - (index.val + 1 : ℕ)) k

/-- Paper: b:sp-analytic. The fixed derivative constant is
positive, also for the empty coefficient family. -/
theorem finitePowerDerivativeUpperConstant_pos (c : ℝ) (s k : ℕ) :
    0 < finitePowerDerivativeUpperConstant c s k := by
  have hsum : 0 ≤ ∑ index : Fin s,
      powerDerivativeUpper (c - (index.val + 1 : ℕ)) k :=
    Finset.sum_nonneg (fun index _ => powerDerivativeUpper_nonneg _ _)
  unfold finitePowerDerivativeUpperConstant
  linarith

/-- Paper: b:sp-analytic. On the original multiplicative box
`Y ≤ x ≤ 3Y`, the actual kth derivative is bounded by a fixed constant
times the true amplitude cap divided by `Y^k`. -/
theorem scaledFinitePowerJet_abs_bound (c : ℝ) (s k : ℕ)
    (amplitude : Fin s → ℝ) {Y W x : ℝ} (hY : 0 < Y) (hW : 0 ≤ W)
    (hamplitude : ∀ index, |amplitude index| ≤ W)
    (hxlow : Y ≤ x) (hxhigh : x ≤ 3 * Y) :
    |scaledFinitePowerJet c amplitude Y k x| ≤
      finitePowerDerivativeUpperConstant c s k * W / Y ^ k := by
  have hlow : (1 : ℝ) ≤ x / Y :=
    (le_div_iff₀ hY).mpr (by simpa only [one_mul] using hxlow)
  have hhigh : x / Y ≤ 3 := (div_le_iff₀ hY).mpr hxhigh
  have hpoint (index : Fin s) :
      |powerJet (c - (index.val + 1 : ℕ)) (amplitude index) 0 k (x / Y)| ≤
        W * powerDerivativeUpper (c - (index.val + 1 : ℕ)) k := by
    have h := (powerJet_abs_bounds
      (c := c - (index.val + 1 : ℕ)) (amplitude := amplitude index)
      (shift := 0) (Y := 1) (x := x / Y) k (by norm_num)
      (by simpa only [add_zero] using (show (1 : ℝ) / 2 ≤ x / Y by linarith))
      (by simpa only [add_zero, mul_one] using
        (show x / Y ≤ (4 : ℝ) by linarith))).2
    simp only [Real.one_rpow, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hamplitude index)
      (powerDerivativeUpper_nonneg _ _))
  have hsum : |finitePowerJet c amplitude 0 k (x / Y)| ≤
      finitePowerDerivativeUpperConstant c s k * W := by
    calc
      |finitePowerJet c amplitude 0 k (x / Y)| ≤
          ∑ index : Fin s,
            |powerJet (c - (index.val + 1 : ℕ)) (amplitude index) 0 k (x / Y)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ index : Fin s,
          W * powerDerivativeUpper (c - (index.val + 1 : ℕ)) k :=
        Finset.sum_le_sum (fun index _ => hpoint index)
      _ = W * ∑ index : Fin s,
          powerDerivativeUpper (c - (index.val + 1 : ℕ)) k :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ finitePowerDerivativeUpperConstant c s k * W := by
        unfold finitePowerDerivativeUpperConstant
        nlinarith
  unfold scaledFinitePowerJet
  rw [abs_div, abs_of_pos (pow_pos hY k)]
  exact div_le_div_of_nonneg_right hsum (pow_nonneg hY.le k)

end GelfondSarnak.PowerTransfer
