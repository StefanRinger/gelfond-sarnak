import GelfondSarnak.Baker.GapField
import GelfondSarnak.Baker.AnalyticBudget

/-!
# A common denominator for the algebraic half-lattice jets of three logarithms

Paper: `cllt:sparse` (Baker core). CW 1977, §4, Lemma 10 (p. 188), denominators.

Generalizes `ValueGapDenominator.lean` and `ValueGapDenominatorBudget.lean` of `LambertDigits`. The
denominator is `D = (2^{J+1})^{2RM} · lcm(1..R)^T · 2^{JT} · N^T · D_w^{2 L₃ S}`, where
`D_w ≤ mulHeight₁ w ≤ e^H` is a denominator of the (non-integral) third number `w` (Mathlib
`NumberField.exists_nat_le_mulHeight₁`, via `houseDenominatorHeight`); `D_w √w` is
integral. The budget is `D ≤ exp((240 d + 14) X)` with `X = ν⁹ H ℓ W`; the term
`2RM log T ≤ 240 d X` uses `log H ≤ ℓ`.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open Polynomial

namespace GelfondSarnak.Baker

open LambertDigits.Transcendence.LinearForms
open Height

/-- The common denominator of stage `J`. -/
def tripleHalfJetDenominator (P : TripleParameters) (N J Dw : ℕ) : ℕ :=
  (2 ^ (J + 1)) ^ (2 * P.R * P.M) * feldmanLcm P.R ^ P.T * 2 ^ (J * P.T) * N ^ P.T *
    Dw ^ (2 * P.L₃ * P.S)

theorem tripleHalfJetDenominator_pos (P : TripleParameters) (N J Dw : ℕ) (hN : 1 ≤ N)
    (hD : 1 ≤ Dw) : 1 ≤ tripleHalfJetDenominator P N J Dw := by
  unfold tripleHalfJetDenominator
  have := feldmanLcm_pos P.R
  apply Nat.one_le_iff_ne_zero.mpr
  positivity

/-- Copy of `cwHalfJet_feldman_common_denominator` of `LambertDigits` for arbitrary `R, M`. -/
theorem triple_feldman_common_denominator {F : Type*} [Field F] [CharZero F]
    (R M J r s T : ℕ) (hr : r ≤ T) (t : Fin R × Fin M) :
    ∃ z : ℤ, ((2 : F) ^ (J + 1)) ^ (2 * R * M) * (feldmanLcm R : F) ^ T *
      (((Polynomial.derivative^[r]) (dyadicFeldmanBasis (F := F) R M t)).eval
        ((s : F) / (2 : F) ^ (J + 1))) = (z : F) := by
  obtain ⟨z, hz⟩ := feldmanBasis_rational_common_denominator (F := F)
    R (2 ^ (J + 1)) (t.1 : ℕ) ((t.2 : ℕ) + 1) M s r T
    (pow_pos (by norm_num) _) (by omega) hr
  refine ⟨z, ?_⟩
  simpa only [Nat.cast_pow, Nat.cast_ofNat, dyadicFeldmanBasis] using hz

/-- The two directions are cleared by `N^T`. -/
theorem triple_direction_common_denominator {F : Type*} [Field F] [CharZero F]
    (i j l : ℕ) (b₁ b₂ : ℤ) (N k₁ k₂ T : ℕ) (hN : 1 ≤ N) (hk : k₁ + k₂ ≤ T) :
    (N : F) ^ T * ((((i : F) - (l : F) * ((b₁ : F) / (N : F))) ^ k₁) *
      (((j : F) - (l : F) * ((b₂ : F) / (N : F))) ^ k₂)) =
      (((N : ℤ) ^ (T - (k₁ + k₂)) * ((N : ℤ) * i - l * b₁) ^ k₁ * ((N : ℤ) * j - l * b₂) ^ k₂ :
        ℤ) : F) := by
  have hN0 : (N : F) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hα : (N : F) * ((i : F) - (l : F) * ((b₁ : F) / (N : F))) =
      (N : F) * (i : F) - (l : F) * (b₁ : F) := by
    field_simp
  have hβ : (N : F) * ((j : F) - (l : F) * ((b₂ : F) / (N : F))) =
      (N : F) * (j : F) - (l : F) * (b₂ : F) := by
    field_simp
  have hT : (N : F) ^ T = (N : F) ^ (T - (k₁ + k₂)) * (N : F) ^ k₁ * (N : F) ^ k₂ := by
    rw [mul_assoc, ← pow_add, ← pow_add, Nat.sub_add_cancel hk]
  rw [hT]
  push_cast
  rw [← hα, ← hβ, mul_pow, mul_pow]
  ring

/-- `D_w √w` is integral when `D_w w` is. -/
theorem sqrt_denominator_isIntegral (b : BakerPair) (w : b.K) (hw : 0 < (w : ℝ)) (Dw : ℕ)
    (hDw : IsIntegral ℤ ((Dw : b.K) * w)) :
    IsIntegral ℤ ((Dw : ℝ) * Real.sqrt (w : ℝ)) := by
  have hreal : IsIntegral ℤ ((Dw : ℝ) * (w : ℝ)) := by
    have := (isIntegral_algebraMap_iff (R := ℤ) (A := b.K) (B := ℝ)).mpr hDw
    rw [map_mul, map_natCast] at this
    exact this
  apply IsIntegral.of_pow (n := 2) (by norm_num)
  have hsq : ((Dw : ℝ) * Real.sqrt (w : ℝ)) ^ 2 = (Dw : ℝ) * ((Dw : ℝ) * (w : ℝ)) := by
    rw [mul_pow, sqrt_sq_of_pos hw]; ring
  rw [hsq]
  exact (isIntegral_natCast Dw).mul hreal

theorem tripleRoot_isIntegral_of_real (b : BakerPair) (w : b.K) (x : tripleRootField b w)
    (h : IsIntegral ℤ (x : ℝ)) : IsIntegral ℤ x :=
  (isIntegral_algebraMap_iff (R := ℤ) (A := tripleRootField b w) (B := ℝ)).mp h

/-- One summand becomes integral after multiplication with the common denominator. -/
theorem tripleHalfJet_summand_isIntegral (b : BakerPair) (w : b.K) (hw : 0 < (w : ℝ))
    (P : TripleParameters) (b₁ b₂ : ℤ) (N J r k₁ k₂ s Dw : ℕ) (hN : 1 ≤ N) (hr : r ≤ P.T)
    (hk : k₁ + k₂ ≤ P.T) (hs : s ≤ 2 ^ (J + 1) * P.S)
    (hDw : IsIntegral ℤ ((Dw : b.K) * w)) (c : TripleCoefficients P)
    (hsupport : tripleSupport P J c) (t : Fin P.R × Fin P.M) (i : Fin (P.L₁ + 1))
    (j : Fin (P.L₂ + 1)) (l : Fin (P.L₃ + 1)) :
    IsIntegral ℤ ((tripleHalfJetDenominator P N J Dw : tripleRootField b w) *
      ((2 : tripleRootField b w) ^ (J * r))⁻¹ *
      ((c t i j l : tripleRootField b w) *
        (((Polynomial.derivative^[r])
          (dyadicFeldmanBasis (F := tripleRootField b w) P.R P.M t)).eval
          ((s : tripleRootField b w) / (2 : tripleRootField b w) ^ (J + 1))) *
        (((i : ℕ) : tripleRootField b w) - ((l : ℕ) : tripleRootField b w) *
          ((b₁ : tripleRootField b w) / (N : tripleRootField b w))) ^ k₁ *
        (((j : ℕ) : tripleRootField b w) - ((l : ℕ) : tripleRootField b w) *
          ((b₂ : tripleRootField b w) / (N : tripleRootField b w))) ^ k₂ *
        (tripleRootU b w ^ ((i : ℕ) * s) * tripleRootV b w ^ ((j : ℕ) * s) *
          tripleRootW b w ^ ((l : ℕ) * s)))) := by
  by_cases hc : c t i j l = 0
  · simp only [hc, Int.cast_zero, zero_mul, mul_zero]
    exact isIntegral_zero
  obtain ⟨_, _, hl⟩ := tripleSupport_index_bounds P J c hsupport t i j l hc
  have hls : (l : ℕ) * s ≤ 2 * P.L₃ * P.S := dyadic_support_exponent_le P.L₃ P.S J l s hl hs
  obtain ⟨z, hz⟩ := triple_feldman_common_denominator (F := tripleRootField b w)
    P.R P.M J r s P.T hr t
  have hf := triple_direction_common_denominator (F := tripleRootField b w) (i : ℕ) (j : ℕ)
    (l : ℕ) b₁ b₂ N k₁ k₂ P.T hN hk
  let ρ : tripleRootField b w := (Dw : tripleRootField b w) * tripleRootW b w
  have hρ : IsIntegral ℤ ρ := tripleRoot_isIntegral_of_real b w ρ (by
    simpa [ρ] using sqrt_denominator_isIntegral b w hw Dw hDw)
  have hU : IsIntegral ℤ (tripleRootU b w) :=
    tripleRoot_isIntegral_of_real b w _ (bakerPair_sqrt_u_isIntegral b)
  have hV : IsIntegral ℤ (tripleRootV b w) :=
    tripleRoot_isIntegral_of_real b w _ (bakerPair_sqrt_v_isIntegral b)
  have hDpow : (Dw : tripleRootField b w) ^ (2 * P.L₃ * P.S) =
      (Dw : tripleRootField b w) ^ (2 * P.L₃ * P.S - (l : ℕ) * s) *
        (Dw : tripleRootField b w) ^ ((l : ℕ) * s) := by
    rw [← pow_add, Nat.sub_add_cancel hls]
  have heq : (tripleHalfJetDenominator P N J Dw : tripleRootField b w) *
      ((2 : tripleRootField b w) ^ (J * r))⁻¹ *
      ((c t i j l : tripleRootField b w) *
        (((Polynomial.derivative^[r])
          (dyadicFeldmanBasis (F := tripleRootField b w) P.R P.M t)).eval
          ((s : tripleRootField b w) / (2 : tripleRootField b w) ^ (J + 1))) *
        (((i : ℕ) : tripleRootField b w) - ((l : ℕ) : tripleRootField b w) *
          ((b₁ : tripleRootField b w) / (N : tripleRootField b w))) ^ k₁ *
        (((j : ℕ) : tripleRootField b w) - ((l : ℕ) : tripleRootField b w) *
          ((b₂ : tripleRootField b w) / (N : tripleRootField b w))) ^ k₂ *
        (tripleRootU b w ^ ((i : ℕ) * s) * tripleRootV b w ^ ((j : ℕ) * s) *
          tripleRootW b w ^ ((l : ℕ) * s))) =
      (2 : tripleRootField b w) ^ (J * (P.T - r)) * (c t i j l : tripleRootField b w) *
        (z : tripleRootField b w) *
        (((N : ℤ) ^ (P.T - (k₁ + k₂)) * ((N : ℤ) * (i : ℕ) - (l : ℕ) * b₁) ^ k₁ *
          ((N : ℤ) * (j : ℕ) - (l : ℕ) * b₂) ^ k₂ : ℤ) : tripleRootField b w) *
        (tripleRootU b w ^ ((i : ℕ) * s) * tripleRootV b w ^ ((j : ℕ) * s)) *
        ((Dw : tripleRootField b w) ^ (2 * P.L₃ * P.S - (l : ℕ) * s) * ρ ^ ((l : ℕ) * s)) := by
    rw [← hz, ← hf, ← dyadic_derivative_denominator_cancel J r P.T hr]
    simp only [tripleHalfJetDenominator, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ρ, mul_pow]
    rw [hDpow]
    ring
  rw [heq]
  exact (((((isIntegral_natCast 2).pow _).mul (isIntegral_intCast _)).mul
    (isIntegral_intCast _)).mul (isIntegral_intCast _)).mul ((hU.pow _).mul (hV.pow _)) |>.mul
      (((isIntegral_natCast Dw).pow _).mul (hρ.pow _))

/-- The algebraic half jet is an algebraic integer after multiplication by `D`. -/
theorem tripleHalfJetAlgebraic_denominator_isIntegral (b : BakerPair) (w : b.K)
    (hw : 0 < (w : ℝ)) (P : TripleParameters) (b₁ b₂ : ℤ) (N J r k₁ k₂ s Dw : ℕ) (hN : 1 ≤ N)
    (hr : r ≤ P.T) (hk : k₁ + k₂ ≤ P.T) (hs : s ≤ 2 ^ (J + 1) * P.S)
    (hDw : IsIntegral ℤ ((Dw : b.K) * w)) (c : TripleCoefficients P)
    (hsupport : tripleSupport P J c) :
    IsIntegral ℤ ((tripleHalfJetDenominator P N J Dw : tripleRootField b w) *
      tripleHalfJetAlgebraic b w P b₁ b₂ N J r k₁ k₂ s c) := by
  classical
  rw [tripleHalfJetAlgebraic, ← mul_assoc, Finset.mul_sum]
  refine IsIntegral.sum _ (fun t _ => ?_)
  rw [Finset.mul_sum]
  refine IsIntegral.sum _ (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine IsIntegral.sum _ (fun j _ => ?_)
  rw [Finset.mul_sum]
  refine IsIntegral.sum _ (fun l _ => ?_)
  exact tripleHalfJet_summand_isIntegral b w hw P b₁ b₂ N J r k₁ k₂ s Dw hN hr hk hs hDw c
    hsupport t i j l

/-! ## Budget of the denominator -/

namespace TripleScaleHyp

variable {ν H ℓ W : ℕ} {B : ℝ} (h : TripleScaleHyp ν H ℓ W B)
include h

/-- `log T ≤ 10 ν ℓ`, using `log H ≤ ℓ`. -/
theorem log_T_le_nu_ell (hlogH : Real.log (H : ℝ) ≤ ℓ) :
    Real.log ((ν : ℝ) ^ 8 * H * ℓ) ≤ 10 * (ν : ℝ) * ℓ := by
  have hν := h.nu_pos
  have hH : (0 : ℝ) < H := by linarith [h.H_one]
  have hℓ : (0 : ℝ) < ℓ := by linarith [h.ell_one]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow]
  have h1 := Real.log_le_sub_one_of_pos hν
  have h2 := Real.log_le_sub_one_of_pos hℓ
  have h3 := h.nu_one
  have h4 := h.ell_one
  push_cast
  nlinarith

/-- `T^T ≤ exp(5X)`. -/
theorem T_pow_T_le (T : ℕ) (hT : (T : ℝ) = (ν : ℝ) ^ 8 * H * ℓ) :
    (T : ℝ) ^ T ≤ Real.exp (5 * tripleScale ν 9 H ℓ W) := by
  have hpos : (0 : ℝ) < T := by
    rw [hT]; have := h.H_one; have := h.ell_one; have := h.nu_pos; positivity
  have hpow : (T : ℝ) ^ T = Real.exp ((T : ℝ) * Real.log T) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hpos, mul_comm]
  have hlog := h.log_T_le
  rw [← hT] at hlog
  have hX := tripleScale_nine_eq ν H ℓ W
  rw [← hT] at hX
  have hW := h.W_one
  rw [hpow]
  apply Real.exp_le_exp.mpr
  have hTl := mul_le_mul_of_nonneg_left hlog hpos.le
  have hν2 := h.nu_two
  have hTW : 0 ≤ (T : ℝ) * W := by positivity
  rw [hX]
  nlinarith

end TripleScaleHyp

/-- Budget of the common denominator: `D ≤ exp((240 d + 14) X)`. -/
theorem tripleHalfJetDenominator_le_exp (d ν H ℓ W : ℕ) (B : ℝ) (N J Dw : ℕ)
    (h : TripleScaleHyp ν H ℓ W B) (hlogH : Real.log (H : ℝ) ≤ ℓ) (hN : 1 ≤ N)
    (hNB : (N : ℝ) ≤ B) (hDw : 1 ≤ Dw) (hDwH : (Dw : ℝ) ≤ Real.exp (H : ℝ))
    (hJ : J < (tripleParameters d ν H ℓ W).last) :
    (tripleHalfJetDenominator (tripleParameters d ν H ℓ W) N J Dw : ℝ) ≤
      Real.exp ((240 * (d : ℝ) + 14) * tripleScale ν 9 H ℓ W) := by
  set X := tripleScale ν 9 H ℓ W with hXdef
  set P := tripleParameters d ν H ℓ W with hP
  have hX1 := h.one_le_scale
  have hν1 := h.nu_one
  have hH1 := h.H_one
  have hℓ1 := h.ell_one
  have hW1 := h.W_one
  have hTr : (P.T : ℝ) = (ν : ℝ) ^ 8 * H * ℓ := by simp only [hP, tripleParameters]; push_cast; ring
  have hTpos : (0 : ℝ) < P.T := by rw [hTr]; positivity
  have hTge : 2 ≤ P.T := by
    have hν2 : 2 ≤ ν := by exact_mod_cast h.nu_two
    have h1 : 1 ≤ H * ℓ := Nat.one_le_iff_ne_zero.mpr (by
      have : 1 ≤ H := by exact_mod_cast hH1
      have : 1 ≤ ℓ := by exact_mod_cast hℓ1
      positivity)
    have h2 : 2 ≤ ν ^ 8 := hν2.trans (Nat.le_self_pow (by norm_num) ν)
    change 2 ≤ ν ^ 8 * H * ℓ
    calc 2 ≤ ν ^ 8 * 1 := by omega
      _ ≤ ν ^ 8 * (H * ℓ) := Nat.mul_le_mul_left _ h1
      _ = ν ^ 8 * H * ℓ := by ring
  have hlast : 2 ^ P.last < P.T := by
    have hpow := Nat.pow_log_le_self 2 (show P.T - 1 ≠ 0 by omega)
    change 2 ^ Nat.log 2 (P.T - 1) < P.T
    omega
  have hJ1 : 2 ^ (J + 1) ≤ P.T :=
    ((Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt hJ)).trans_lt hlast).le
  have hJ0 : 2 ^ J ≤ P.T := (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ J)).trans hJ1
  -- (d1)
  have hd1 : (((2 : ℕ) ^ (J + 1)) ^ (2 * P.R * P.M) : ℝ) ≤ Real.exp (240 * (d : ℝ) * X) := by
    have hb : (((2 : ℕ) ^ (J + 1) : ℕ) : ℝ) ≤ P.T := by exact_mod_cast hJ1
    have hlog := h.log_T_le_nu_ell hlogH
    rw [← hTr] at hlog
    calc
      _ ≤ (P.T : ℝ) ^ (2 * P.R * P.M) := by
        push_cast at hb ⊢; exact pow_le_pow_left₀ (by positivity) hb _
      _ = Real.exp (((2 * P.R * P.M : ℕ) : ℝ) * Real.log P.T) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hTpos, mul_comm]
      _ ≤ Real.exp (((2 * P.R * P.M : ℕ) : ℝ) * (10 * (ν : ℝ) * ℓ)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _))
      _ = _ := by
        congr 1
        simp only [hP, hXdef, tripleParameters, tripleScale]
        push_cast
        ring
  -- (d2)
  have hd2 : ((feldmanLcm P.R : ℕ) : ℝ) ^ P.T ≤ Real.exp (7 * X) := by
    calc
      _ ≤ Real.exp (7 * (P.R : ℝ)) ^ P.T :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (feldmanLcm_le_exp_seven_mul P.R) _
      _ = Real.exp ((P.T : ℝ) * (7 * (P.R : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ = _ := by
        congr 1
        simp only [hP, hXdef, tripleParameters, tripleScale]
        push_cast
        ring
  -- (d3)
  have hd3 : ((2 : ℝ) ^ (J * P.T)) ≤ Real.exp (5 * X) := by
    have hb : (2 : ℝ) ^ J ≤ P.T := by exact_mod_cast hJ0
    calc
      _ = ((2 : ℝ) ^ J) ^ P.T := by rw [pow_mul]
      _ ≤ (P.T : ℝ) ^ P.T := pow_le_pow_left₀ (by positivity) hb _
      _ ≤ _ := h.T_pow_T_le P.T hTr
  -- (d4)
  have hd4 : (N : ℝ) ^ P.T ≤ Real.exp X := by
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hB0 : (0 : ℝ) < B := by linarith [h.B_one]
    calc
      _ ≤ B ^ P.T := pow_le_pow_left₀ hN0.le hNB _
      _ = Real.exp ((P.T : ℝ) * Real.log B) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hB0, mul_comm]
      _ ≤ Real.exp ((P.T : ℝ) * W) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.log_B_le_W hTpos.le)
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have hX := tripleScale_nine_eq ν H ℓ W
        rw [← hTr] at hX
        rw [hXdef, hX]
        have : 0 ≤ (P.T : ℝ) * W := by positivity
        nlinarith
  -- (d5)
  have hd5 : (Dw : ℝ) ^ (2 * P.L₃ * P.S) ≤ Real.exp X := by
    calc
      _ ≤ Real.exp (H : ℝ) ^ (2 * P.L₃ * P.S) := pow_le_pow_left₀ (Nat.cast_nonneg _) hDwH _
      _ = Real.exp (((2 * P.L₃ * P.S : ℕ) : ℝ) * H) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have hm := h.monomial_le 9 le_rfl H ℓ W (Or.inl ⟨hH1, le_rfl⟩) (Or.inl ⟨hℓ1, le_rfl⟩)
          (Or.inl ⟨hW1, le_rfl⟩)
        have hν2 := h.nu_two
        have hY : (0 : ℝ) ≤ (ν : ℝ) ^ 8 * H * ℓ * W := by positivity
        have hXe : X = (ν : ℝ) * ((ν : ℝ) ^ 8 * H * ℓ * W) := by
          simp only [hXdef, tripleScale]; ring
        simp only [hP, tripleParameters]
        push_cast
        rw [hXe]
        nlinarith
  unfold tripleHalfJetDenominator
  push_cast
  calc
    _ ≤ Real.exp (240 * (d : ℝ) * X) * Real.exp (7 * X) * Real.exp (5 * X) * Real.exp X *
        Real.exp X := by
      have e1 : (0 : ℝ) ≤ ((2 : ℝ) ^ (J + 1)) ^ (2 * P.R * P.M) := by positivity
      have e2 : (0 : ℝ) ≤ (feldmanLcm P.R : ℝ) ^ P.T := by positivity
      push_cast at hd1 hd2
      gcongr
    _ = _ := by simp only [← Real.exp_add]; congr 1; ring

end GelfondSarnak.Baker
