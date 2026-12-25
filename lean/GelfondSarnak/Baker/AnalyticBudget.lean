import GelfondSarnak.Baker.AnalyticBounds
import GelfondSarnak.Baker.ArithHouse

/-!
# Parameter budgets for the three-logarithm analytic step

Paper: `cllt:sparse` (Baker core). CW 1977, §4, parameters (p. 184) for `n = 3`.

Every raw factor of `AnalyticBounds.lean` is absorbed into `exp(C·X)` with the scale
`X = ν⁹ H ℓ W` (`tripleScale ν 9 H ℓ W`); the constants depend only on `d`, `log u`, `log v`
and `a_c`. Replaces the `B`-specific budgets of `ExtrapolationBudget.lean` of `LambertDigits`.

The bound `|log w| ≤ logHeight₁ w` uses `norm_embedding_le_mulHeight₁`
(`ArithHouse.lean`) for `w` and `w⁻¹`.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace GelfondSarnak.Baker

open LambertDigits.Transcendence.LinearForms
open Height

/-! ## The logarithm of the third number -/

theorem abs_coe_le_mulHeight₁ (K : Subfield ℝ) [NumberField K] (x : K) :
    |(x : ℝ)| ≤ mulHeight₁ x := by
  have h := norm_embedding_le_mulHeight₁ x (Complex.ofRealHom.comp K.subtype)
  simpa only [RingHom.coe_comp, Function.comp_apply, Subfield.subtype_apply,
    Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs] using h

/-- `|log x| ≤ h(x)` for a positive element of a real number field. -/
theorem abs_log_le_logHeight₁ (K : Subfield ℝ) [NumberField K] (x : K) (hx : 0 < (x : ℝ)) :
    |Real.log (x : ℝ)| ≤ logHeight₁ x := by
  have h1 := abs_coe_le_mulHeight₁ K x
  have h2 := abs_coe_le_mulHeight₁ K x⁻¹
  rw [mulHeight₁_inv] at h2
  rw [abs_of_pos hx] at h1
  have hinv : ((x⁻¹ : K) : ℝ) = (x : ℝ)⁻¹ := by
    change K.subtype x⁻¹ = (K.subtype x)⁻¹
    exact map_inv₀ K.subtype x
  rw [hinv, abs_of_pos (inv_pos.mpr hx)] at h2
  rw [logHeight₁_eq_log_mulHeight₁]
  apply abs_le.mpr
  constructor
  · have hl := Real.log_le_log (inv_pos.mpr hx) h2
    rw [Real.log_inv] at hl
    linarith
  · exact Real.log_le_log hx h1

/-! ## Scale hypotheses -/

/-- Real form of the range hypotheses used by the budgets. -/
structure TripleScaleHyp (ν H ℓ W : ℕ) (B : ℝ) : Prop where
  nu_two : (2 : ℝ) ≤ ν
  H_two : (2 : ℝ) ≤ H
  ell_one : (1 : ℝ) ≤ ℓ
  ell_le_H : (ℓ : ℝ) ≤ H
  B_one : (1 : ℝ) ≤ B
  W_ge : (ν : ℝ) + Real.log B + Real.log H ≤ W

theorem TripleScaleHyp.of_range (b : BakerPair) (ν : ℕ) (w : b.K) (B H ℓ W : ℕ)
    (hν : 2 ≤ ν) (h : TripleRange b ν w B H ℓ W) : TripleScaleHyp ν H ℓ W (B : ℝ) where
  nu_two := by exact_mod_cast hν
  H_two := by exact_mod_cast h.H_two
  ell_one := by exact_mod_cast h.ell_one
  ell_le_H := by exact_mod_cast h.ell_le
  B_one := by have := h.B_two; exact_mod_cast (show 1 ≤ B by omega)
  W_ge := h.W_ge

/-- `X = ν · T · W` with `T = ν⁸ H ℓ`. -/
theorem tripleScale_nine_eq (ν H ℓ W : ℕ) :
    tripleScale ν 9 H ℓ W = (ν : ℝ) * ((ν : ℝ) ^ 8 * H * ℓ) * W := by
  unfold tripleScale; ring

namespace TripleScaleHyp

variable {ν H ℓ W : ℕ} {B : ℝ} (h : TripleScaleHyp ν H ℓ W B)
include h

theorem log_B_nonneg : 0 ≤ Real.log B := Real.log_nonneg h.B_one

theorem log_H_nonneg : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg (by linarith [h.H_two])

theorem nu_le_W : (ν : ℝ) ≤ W := by linarith [h.W_ge, h.log_B_nonneg, h.log_H_nonneg]

theorem log_H_le_W : Real.log (H : ℝ) ≤ W := by
  linarith [h.W_ge, h.log_B_nonneg, h.nu_two]

theorem log_B_le_W : Real.log B ≤ W := by
  linarith [h.W_ge, h.log_H_nonneg, h.nu_two]

theorem W_one : (1 : ℝ) ≤ W := by linarith [h.nu_le_W, h.nu_two]

theorem nu_pos : (0 : ℝ) < ν := by linarith [h.nu_two]

theorem nu_one : (1 : ℝ) ≤ ν := by linarith [h.nu_two]

theorem H_one : (1 : ℝ) ≤ H := by linarith [h.H_two]

theorem pow_one_le (k : ℕ) : (1 : ℝ) ≤ (ν : ℝ) ^ k := one_le_pow₀ h.nu_one

/-- `1 ≤ X`. -/
theorem one_le_scale : (1 : ℝ) ≤ tripleScale ν 9 H ℓ W := by
  unfold tripleScale
  have h1 := h.pow_one_le 9
  have h2 := h.H_one
  have h3 := h.ell_one
  have h4 := h.W_one
  have h12 : (1 : ℝ) ≤ (ν : ℝ) ^ 9 * H := one_le_mul_of_one_le_of_one_le h1 h2
  have h123 : (1 : ℝ) ≤ (ν : ℝ) ^ 9 * H * ℓ := one_le_mul_of_one_le_of_one_le h12 h3
  exact one_le_mul_of_one_le_of_one_le h123 h4

theorem scale_pos : (0 : ℝ) < tripleScale ν 9 H ℓ W := by linarith [h.one_le_scale]

/-- Any monomial `ν^a H^e₁ ℓ^e₂ W^e₃` with `a ≤ 9`, `e_i ≤ 1` is at most `X`. -/
theorem monomial_le (a : ℕ) (ha : a ≤ 9) (x y z : ℝ) (hx : 1 ≤ x ∧ x ≤ H ∨ x = 1)
    (hy : 1 ≤ y ∧ y ≤ ℓ ∨ y = 1) (hz : 1 ≤ z ∧ z ≤ W ∨ z = 1) :
    (ν : ℝ) ^ a * x * y * z ≤ tripleScale ν 9 H ℓ W := by
  unfold tripleScale
  have hpa : (ν : ℝ) ^ a ≤ (ν : ℝ) ^ 9 := pow_le_pow_right₀ h.nu_one ha
  have hx' : x ≤ H := by rcases hx with hx | hx; exact hx.2; rw [hx]; exact h.H_one
  have hy' : y ≤ ℓ := by rcases hy with hy | hy; exact hy.2; rw [hy]; exact h.ell_one
  have hz' : z ≤ W := by rcases hz with hz | hz; exact hz.2; rw [hz]; exact h.W_one
  have hx0 : 0 ≤ x := by rcases hx with hx | hx; linarith [hx.1]; rw [hx]; norm_num
  have hy0 : 0 ≤ y := by rcases hy with hy | hy; linarith [hy.1]; rw [hy]; norm_num
  have hz0 : 0 ≤ z := by rcases hz with hz | hz; linarith [hz.1]; rw [hz]; norm_num
  have hν0 : (0 : ℝ) ≤ (ν : ℝ) ^ a := by positivity
  have hH0 : (0 : ℝ) ≤ H := by linarith [h.H_one]
  have hℓ0 : (0 : ℝ) ≤ ℓ := by linarith [h.ell_one]
  gcongr

/-- `ν · T ≤ X`. -/
theorem nu_mul_T_le : (ν : ℝ) * ((ν : ℝ) ^ 8 * H * ℓ) ≤ tripleScale ν 9 H ℓ W := by
  have := h.monomial_le 9 le_rfl H ℓ 1 (Or.inl ⟨h.H_one, le_rfl⟩) (Or.inl ⟨h.ell_one, le_rfl⟩)
    (Or.inr rfl)
  calc
    _ = (ν : ℝ) ^ 9 * H * ℓ * 1 := by ring
    _ ≤ _ := this

theorem T_le_scale : (ν : ℝ) ^ 8 * H * ℓ ≤ tripleScale ν 9 H ℓ W := by
  have h1 := h.nu_mul_T_le
  have hT : (0 : ℝ) ≤ (ν : ℝ) ^ 8 * H * ℓ := by
    have := h.H_one; have := h.ell_one; positivity
  nlinarith [h.nu_one]

/-- `log T ≤ 10 W`. -/
theorem log_T_le : Real.log ((ν : ℝ) ^ 8 * H * ℓ) ≤ 10 * (W : ℝ) := by
  have hν := h.nu_pos
  have hH : (0 : ℝ) < H := by linarith [h.H_one]
  have hℓ : (0 : ℝ) < ℓ := by linarith [h.ell_one]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow]
  have h1 := Real.log_le_sub_one_of_pos hν
  have h2 : Real.log (ℓ : ℝ) ≤ Real.log (H : ℝ) := Real.log_le_log hℓ h.ell_le_H
  have h3 := h.nu_le_W
  have h4 := h.log_H_le_W
  push_cast
  linarith

/-- `T! ≤ exp(5X)`. -/
theorem factorial_T_le (T : ℕ) (hT : (T : ℝ) = (ν : ℝ) ^ 8 * H * ℓ) :
    (T.factorial : ℝ) ≤ Real.exp (5 * tripleScale ν 9 H ℓ W) := by
  have hpos : (0 : ℝ) < T := by
    rw [hT]; have := h.H_one; have := h.ell_one; have := h.nu_pos; positivity
  have hfac : (T.factorial : ℝ) ≤ (T : ℝ) ^ T := by exact_mod_cast Nat.factorial_le_pow T
  have hpow : (T : ℝ) ^ T = Real.exp ((T : ℝ) * Real.log T) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hpos, mul_comm]
  have hlog := h.log_T_le
  rw [← hT] at hlog
  have hX := tripleScale_nine_eq ν H ℓ W
  rw [← hT] at hX
  have hW := h.W_one
  calc
    _ ≤ Real.exp ((T : ℝ) * Real.log T) := hfac.trans_eq hpow
    _ ≤ Real.exp (5 * tripleScale ν 9 H ℓ W) := by
      apply Real.exp_le_exp.mpr
      have hTl := mul_le_mul_of_nonneg_left hlog hpos.le
      have hν2 := h.nu_two
      have hTW : 0 ≤ (T : ℝ) * W := by positivity
      rw [hX]
      nlinarith

/-- Feldman exponent `M(6S + 2R + 1) ≤ 108 d X`. -/
theorem feldman_exponent_le (d : ℕ) :
    ((12 * d * ν ^ 7 * H : ℕ) : ℝ) * (6 * ((ν ^ 2 * W : ℕ) : ℝ) + 2 * ((ν * W : ℕ) : ℝ) + 1) ≤
      108 * (d : ℝ) * tripleScale ν 9 H ℓ W := by
  push_cast
  have hν := h.nu_one
  have hW := h.W_one
  have hH := h.H_one
  have h1 : 2 * ((ν : ℝ) * W) ≤ 2 * ((ν : ℝ) ^ 2 * W) := by
    have : (ν : ℝ) ≤ (ν : ℝ) ^ 2 := by nlinarith
    gcongr
  have h2 : (1 : ℝ) ≤ (ν : ℝ) ^ 2 * W := one_le_mul_of_one_le_of_one_le (h.pow_one_le 2) hW
  have hm := h.monomial_le 9 le_rfl H 1 W (Or.inl ⟨hH, le_rfl⟩) (Or.inr rfl)
    (Or.inl ⟨hW, le_rfl⟩)
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  calc
    _ ≤ 12 * (d : ℝ) * (ν : ℝ) ^ 7 * H * (9 * ((ν : ℝ) ^ 2 * W)) := by
      gcongr; linarith
    _ = 108 * (d : ℝ) * ((ν : ℝ) ^ 9 * H * 1 * W) := by ring
    _ ≤ _ := by gcongr

/-- Directional factors: `((L₁ + L₂ + L₃) B)^T ≤ exp(3X)`. -/
theorem direction_pow_le :
    ((((ν ^ 6 * H * ℓ : ℕ) : ℝ) + ((ν ^ 6 * H * ℓ : ℕ) : ℝ) + ((ν ^ 6 * ℓ : ℕ) : ℝ)) * B) ^
        (ν ^ 8 * H * ℓ) ≤ Real.exp (3 * tripleScale ν 9 H ℓ W) := by
  push_cast
  have hν := h.nu_pos
  have hH : (0 : ℝ) < H := by linarith [h.H_one]
  have hℓ : (0 : ℝ) < ℓ := by linarith [h.ell_one]
  have hB : (0 : ℝ) < B := by linarith [h.B_one]
  set Q := ((ν : ℝ) ^ 6 * H * ℓ + (ν : ℝ) ^ 6 * H * ℓ + (ν : ℝ) ^ 6 * ℓ) * B with hQ
  have hQle : Q ≤ 3 * (ν : ℝ) ^ 6 * H * ℓ * B := by
    rw [hQ]
    have : (ν : ℝ) ^ 6 * ℓ ≤ (ν : ℝ) ^ 6 * H * ℓ := by
      have := h.H_one
      have h6 : (0 : ℝ) ≤ (ν : ℝ) ^ 6 * ℓ := by positivity
      nlinarith
    nlinarith
  have hQpos : 0 < Q := by rw [hQ]; positivity
  have hlog3 : Real.log 3 ≤ 2 := by
    have := Real.add_one_le_exp (2 : ℝ)
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith
  have hlogQ : Real.log Q ≤ 6 * (W : ℝ) := by
    apply (Real.log_le_log hQpos hQle).trans
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    have h1 := Real.log_le_sub_one_of_pos hν
    have h2 : Real.log (ℓ : ℝ) ≤ Real.log (H : ℝ) := Real.log_le_log hℓ h.ell_le_H
    have h3 := h.W_ge
    have h4 := h.log_H_nonneg
    have h5 := h.log_B_nonneg
    push_cast
    linarith
  have hpow : Q ^ (ν ^ 8 * H * ℓ) = Real.exp (((ν ^ 8 * H * ℓ : ℕ) : ℝ) * Real.log Q) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hQpos, mul_comm]
  rw [hpow]
  apply Real.exp_le_exp.mpr
  push_cast
  have hT0 : (0 : ℝ) ≤ (ν : ℝ) ^ 8 * H * ℓ := by positivity
  have hX := tripleScale_nine_eq ν H ℓ W
  have hν2 := h.nu_two
  have hW := h.W_one
  calc
    _ ≤ (ν : ℝ) ^ 8 * H * ℓ * (6 * W) := mul_le_mul_of_nonneg_left hlogQ hT0
    _ ≤ _ := by
      rw [hX]
      have : 0 ≤ (ν : ℝ) ^ 8 * H * ℓ * W := by positivity
      nlinarith

/-- Phase: `6S(L₁ log u + L₂ log v + L₃(H + 1)) ≤ 3(log u + log v + 2) X`. -/
theorem phase_le (lu lv : ℝ) (hlu : 0 ≤ lu) (hlv : 0 ≤ lv) :
    6 * ((ν ^ 2 * W : ℕ) : ℝ) * (((ν ^ 6 * H * ℓ : ℕ) : ℝ) * lu +
      ((ν ^ 6 * H * ℓ : ℕ) : ℝ) * lv + ((ν ^ 6 * ℓ : ℕ) : ℝ) * ((H : ℝ) + 1)) ≤
      3 * (lu + lv + 2) * tripleScale ν 9 H ℓ W := by
  push_cast
  have hν := h.nu_pos
  have hH := h.H_one
  have hℓ := h.ell_one
  have hW := h.W_one
  have hb : ((ν : ℝ) ^ 6 * ℓ) * ((H : ℝ) + 1) ≤ ((ν : ℝ) ^ 6 * H * ℓ) * 2 := by
    have : (0 : ℝ) ≤ (ν : ℝ) ^ 6 * ℓ := by positivity
    nlinarith
  have hY : (0 : ℝ) ≤ (ν : ℝ) ^ 8 * H * ℓ * W := by positivity
  have hX : tripleScale ν 9 H ℓ W = (ν : ℝ) * ((ν : ℝ) ^ 8 * H * ℓ * W) := by
    unfold tripleScale; ring
  have hc : (0 : ℝ) ≤ lu + lv + 2 := by linarith
  calc
    _ ≤ 6 * ((ν : ℝ) ^ 2 * W) * ((ν : ℝ) ^ 6 * H * ℓ * lu + (ν : ℝ) ^ 6 * H * ℓ * lv +
        (ν : ℝ) ^ 6 * H * ℓ * 2) := by
      have : (0 : ℝ) ≤ 6 * ((ν : ℝ) ^ 2 * W) := by positivity
      nlinarith
    _ = 6 * (lu + lv + 2) * ((ν : ℝ) ^ 8 * H * ℓ * W) := by ring
    _ ≤ 3 * (lu + lv + 2) * ((ν : ℝ) * ((ν : ℝ) ^ 8 * H * ℓ * W)) := by
      have := h.nu_two
      have h0 : 0 ≤ (lu + lv + 2) * ((ν : ℝ) ^ 8 * H * ℓ * W) := by positivity
      nlinarith
    _ = _ := by rw [hX]

/-- Perturbation radius: `6 L₃ S ≤ 2X`. -/
theorem L3S_le : 6 * ((ν ^ 6 * ℓ : ℕ) : ℝ) * ((ν ^ 2 * W : ℕ) : ℝ) ≤
    2 * tripleScale ν 9 H ℓ W := by
  push_cast
  have hν := h.nu_two
  have hH := h.H_two
  have hY : (0 : ℝ) ≤ (ν : ℝ) ^ 8 * ℓ * W := by
    have := h.ell_one; have := h.W_one; positivity
  have hX : tripleScale ν 9 H ℓ W = ((ν : ℝ) * H) * ((ν : ℝ) ^ 8 * ℓ * W) := by
    unfold tripleScale; ring
  rw [hX]
  have h4 : (4 : ℝ) ≤ (ν : ℝ) * H := by nlinarith
  nlinarith

/-- Number of summands: `card ≤ exp((96 d + 5) X)`. -/
theorem card_le (d : ℕ) :
    (((ν * W) * (12 * d * ν ^ 7 * H) * (ν ^ 6 * H * ℓ + 1) * (ν ^ 6 * H * ℓ + 1) *
        (ν ^ 6 * ℓ + 1) : ℕ) : ℝ) ≤ Real.exp ((96 * (d : ℝ) + 5) * tripleScale ν 9 H ℓ W) := by
  push_cast
  set X := tripleScale ν 9 H ℓ W
  have hX1 := h.one_le_scale
  have hH := h.H_one
  have hℓ := h.ell_one
  have hW := h.W_one
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have m1 : (ν : ℝ) * W ≤ X := by
    have := h.monomial_le 1 (by norm_num) 1 1 W (Or.inr rfl) (Or.inr rfl) (Or.inl ⟨hW, le_rfl⟩)
    simpa using this
  have m2 : (ν : ℝ) ^ 7 * H ≤ X := by
    have := h.monomial_le 7 (by norm_num) H 1 1 (Or.inl ⟨hH, le_rfl⟩) (Or.inr rfl) (Or.inr rfl)
    simpa using this
  have m3 : (ν : ℝ) ^ 6 * H * ℓ + 1 ≤ 2 * X := by
    have := h.monomial_le 6 (by norm_num) H ℓ 1 (Or.inl ⟨hH, le_rfl⟩) (Or.inl ⟨hℓ, le_rfl⟩)
      (Or.inr rfl)
    simp only [mul_one] at this
    linarith
  have m4 : (ν : ℝ) ^ 6 * ℓ + 1 ≤ 2 * X := by
    have := h.monomial_le 6 (by norm_num) 1 ℓ 1 (Or.inr rfl) (Or.inl ⟨hℓ, le_rfl⟩) (Or.inr rfl)
    simp only [mul_one] at this
    linarith
  have hXe : X ≤ Real.exp X := by linarith [Real.add_one_le_exp X]
  have hde : 96 * (d : ℝ) ≤ Real.exp (96 * (d : ℝ)) := by linarith [Real.add_one_le_exp (96 * (d : ℝ))]
  have hν0 : (0 : ℝ) ≤ ν := Nat.cast_nonneg ν
  have hp1 : (0 : ℝ) ≤ (ν : ℝ) * W := by positivity
  have hp2 : (0 : ℝ) ≤ 12 * (d : ℝ) * (ν : ℝ) ^ 7 * H := by positivity
  have hp3 : (0 : ℝ) ≤ (ν : ℝ) ^ 6 * H * ℓ + 1 := by positivity
  have hp4 : (0 : ℝ) ≤ (ν : ℝ) ^ 6 * ℓ + 1 := by positivity
  calc
    _ ≤ X * (12 * (d : ℝ) * X) * (2 * X) * (2 * X) * (2 * X) := by
      have e2 : 12 * (d : ℝ) * (ν : ℝ) ^ 7 * H ≤ 12 * (d : ℝ) * X := by
        rw [mul_assoc (12 * (d : ℝ))]; gcongr
      gcongr
    _ = (96 * (d : ℝ)) * X ^ 5 := by ring
    _ ≤ Real.exp (96 * (d : ℝ)) * Real.exp X ^ 5 := by
      gcongr
    _ = Real.exp (96 * (d : ℝ) + 5 * X) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      nlinarith

end TripleScaleHyp

/-! ## The closed outer constant -/

/-- Outer growth constant: `C₀ = a_c + 204 d + 3(log u + log v) + 20`. -/
def tripleOuterConstant (b : BakerPair) (a_c : ℝ) : ℝ :=
  a_c + 204 * (b.degree : ℝ) + 3 * (Real.log (b.u : ℝ) + Real.log (b.v : ℝ)) + 20

theorem tripleParameters_card (d ν H ℓ W : ℕ) :
    tripleCard (tripleParameters d ν H ℓ W) =
      (ν * W) * (12 * d * ν ^ 7 * H) * (ν ^ 6 * H * ℓ + 1) * (ν ^ 6 * H * ℓ + 1) *
        (ν ^ 6 * ℓ + 1) := rfl

/-- `card · U ≤ exp(C₀ X)` for the coefficient bound `exp(a_c X)` and `H_w = H`. -/
theorem triple_outer_raw_le_exp (b : BakerPair) (ν H ℓ W : ℕ) (B a_c : ℝ)
    (h : TripleScaleHyp ν H ℓ W B) :
    (tripleCard (tripleParameters b.degree ν H ℓ W) : ℝ) *
        tripleSummandBound (tripleParameters b.degree ν H ℓ W) b B (H : ℝ)
          (Real.exp (a_c * tripleScale ν 9 H ℓ W)) ≤
      Real.exp (tripleOuterConstant b a_c * tripleScale ν 9 H ℓ W) := by
  set X := tripleScale ν 9 H ℓ W
  have hcard := h.card_le b.degree
  rw [← tripleParameters_card] at hcard
  have hfac := h.factorial_T_le (tripleParameters b.degree ν H ℓ W).T (by
    simp only [tripleParameters]; push_cast; ring)
  have hfel := h.feldman_exponent_le (ℓ := ℓ) b.degree
  have hdir := h.direction_pow_le
  have hph := h.phase_le (Real.log (b.u : ℝ)) (Real.log (b.v : ℝ)) (bakerPair_log_u_nonneg b)
    (bakerPair_log_v_nonneg b)
  unfold tripleSummandBound
  simp only [tripleParameters] at hfac ⊢
  have hB0 : (0 : ℝ) ≤ B := by linarith [h.B_one]
  have hU : Real.exp (a_c * X) * ((((ν ^ 8 * H * ℓ).factorial : ℝ) *
        Real.exp (((12 * b.degree * ν ^ 7 * H : ℕ) : ℝ) *
          (6 * ((ν ^ 2 * W : ℕ) : ℝ) + 2 * ((ν * W : ℕ) : ℝ) + 1))) *
        ((((ν ^ 6 * H * ℓ : ℕ) : ℝ) + ((ν ^ 6 * H * ℓ : ℕ) : ℝ) + ((ν ^ 6 * ℓ : ℕ) : ℝ)) * B) ^
          (ν ^ 8 * H * ℓ) *
        Real.exp (6 * ((ν ^ 2 * W : ℕ) : ℝ) * (((ν ^ 6 * H * ℓ : ℕ) : ℝ) * Real.log (b.u : ℝ) +
          ((ν ^ 6 * H * ℓ : ℕ) : ℝ) * Real.log (b.v : ℝ) + ((ν ^ 6 * ℓ : ℕ) : ℝ) * ((H : ℝ) + 1)))) ≤
      Real.exp (a_c * X) * ((Real.exp (5 * X) * Real.exp (108 * (b.degree : ℝ) * X)) *
          Real.exp (3 * X) *
          Real.exp (3 * (Real.log (b.u : ℝ) + Real.log (b.v : ℝ) + 2) * X)) := by
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact mul_le_mul (mul_le_mul (mul_le_mul hfac (Real.exp_le_exp.mpr hfel) (Real.exp_nonneg _)
      (Real.exp_nonneg _)) hdir (pow_nonneg (mul_nonneg (by positivity) hB0) _) (by positivity))
      (Real.exp_le_exp.mpr hph) (Real.exp_nonneg _) (by positivity)
  calc
    _ ≤ Real.exp ((96 * (b.degree : ℝ) + 5) * X) *
        (Real.exp (a_c * X) * ((Real.exp (5 * X) * Real.exp (108 * (b.degree : ℝ) * X)) *
          Real.exp (3 * X) *
          Real.exp (3 * (Real.log (b.u : ℝ) + Real.log (b.v : ℝ) + 2) * X))) :=
      mul_le_mul hcard hU (by positivity) (Real.exp_nonneg _)
    _ ≤ _ := by
      simp only [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      unfold tripleOuterConstant
      have := h.one_le_scale
      nlinarith

end GelfondSarnak.Baker
