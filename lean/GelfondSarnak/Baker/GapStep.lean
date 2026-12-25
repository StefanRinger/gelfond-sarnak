import GelfondSarnak.Baker.GapHouse

/-!
# The value gap for three logarithms

Paper: `cllt:sparse` (Baker core). CW 1977, §4, Lemma 10 (p. 188): a nonzero
half-lattice jet is at least `exp(-g X)` with `X = ν⁹ H ℓ W`.

Liouville in `E = K⟮√u, √v, √w⟯`, `[E : ℚ] ≤ 8d`, via `denominator_embedding_lower_bound` of
`LambertDigits` applied to the real embedding `E → ℝ → ℂ`. Denominator `≤ exp((240 d + 14) X)`
(GapDenominator), house `≤ exp(C_h X)` (GapHouse), so `g = 8d (240 d + 14 + C_h)`; `N₀ = 2`.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open Polynomial

namespace GelfondSarnak.Baker

open LambertDigits.Transcendence.LinearForms
open Height

/-- Liouville in a number field of degree at most `n`, with exponential denominator and house
bounds (generic form of `real_denominator_abs_exp_lower_bound` of `LambertDigits`). -/
theorem numberField_exp_lower_bound {E : Type*} [Field E] [NumberField E] (σ : E →+* ℂ)
    (t : E) (D n : ℕ) (A C X : ℝ) (hn : Module.finrank ℚ E ≤ n) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hX : 0 ≤ X) (hD : 1 ≤ D) (ht : t ≠ 0) (hint : IsIntegral ℤ ((D : E) * t))
    (hden : (D : ℝ) ≤ Real.exp (A * X))
    (hhouse : ∀ τ : E →+* ℂ, ‖τ t‖ ≤ Real.exp (C * X)) :
    Real.exp (-((n : ℝ) * A + (n : ℝ) * C) * X) ≤ ‖σ t‖ := by
  have hH0 : NumberField.house t ≤ Real.exp (C * X) := by
    unfold NumberField.house
    exact (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr (fun τ => hhouse τ)
  have hH : NumberField.house ((D : E) * t) ≤ (D : ℝ) * Real.exp (C * X) := by
    rw [NumberField.house_nat_mul]
    exact mul_le_mul_of_nonneg_left hH0 (Nat.cast_nonneg D)
  have h := denominator_embedding_lower_bound σ hD (Real.exp_pos _) ht hint hH
  set f := Module.finrank ℚ E
  have hAX : 1 ≤ Real.exp (A * X) := Real.one_le_exp (mul_nonneg hA hX)
  have hCX : 1 ≤ Real.exp (C * X) := Real.one_le_exp (mul_nonneg hC hX)
  have hpow : (D : ℝ) ^ f * Real.exp (C * X) ^ (f - 1) ≤
      Real.exp (((n : ℝ) * A + (n : ℝ) * C) * X) := by
    calc
      _ ≤ Real.exp (A * X) ^ f * Real.exp (C * X) ^ (f - 1) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg D) hden _) (by positivity)
      _ ≤ Real.exp (A * X) ^ n * Real.exp (C * X) ^ n :=
        mul_le_mul (pow_le_pow_right₀ hAX hn) (pow_le_pow_right₀ hCX (by omega)) (by positivity)
          (by positivity)
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hpos : 0 < (D : ℝ) ^ f * Real.exp (C * X) ^ (f - 1) := by positivity
  calc
    _ = 1 / Real.exp (((n : ℝ) * A + (n : ℝ) * C) * X) := by
      rw [neg_mul, Real.exp_neg, one_div]
    _ ≤ 1 / ((D : ℝ) ^ f * Real.exp (C * X) ^ (f - 1)) := one_div_le_one_div_of_le hpos hpow
    _ ≤ _ := h

/-- The value-gap constant `g = 8d (240 d + 14 + C_h)`. -/
def tripleGapConstant (b : BakerPair) (a_c : ℝ) : ℝ :=
  ((8 * b.degree : ℕ) : ℝ) * (240 * (b.degree : ℝ) + 14) +
    ((8 * b.degree : ℕ) : ℝ) * tripleHouseConstant b a_c

theorem tripleHouseConstant_nonneg (b : BakerPair) (a_c : ℝ) (ha : 0 ≤ a_c) :
    0 ≤ tripleHouseConstant b a_c := by
  unfold tripleHouseConstant
  have := zero_le_logHeight₁ b.u
  have := zero_le_logHeight₁ b.v
  have : (0 : ℝ) ≤ b.degree := Nat.cast_nonneg _
  linarith

theorem bakerPair_degree_pos (b : BakerPair) : 0 < b.degree := by
  rw [← b.degree_eq]
  exact Module.finrank_pos

theorem tripleGapConstant_pos (b : BakerPair) (a_c : ℝ) (ha : 0 ≤ a_c) :
    0 < tripleGapConstant b a_c := by
  unfold tripleGapConstant
  have hd : (1 : ℝ) ≤ b.degree := by exact_mod_cast bakerPair_degree_pos b
  have hC := tripleHouseConstant_nonneg b a_c ha
  push_cast
  have : 0 ≤ 8 * (b.degree : ℝ) * tripleHouseConstant b a_c := by positivity
  nlinarith

/-- **CW §4, Lemma 10** (proof of `tripleValueGap`). -/
theorem tripleValueGap_holds : tripleValueGap := by
  intro b a_c ha_c
  refine ⟨tripleGapConstant b a_c, tripleGapConstant_pos b a_c ha_c.le, 2, le_rfl, ?_⟩
  intro ν hν w B H ℓ W hR b₁ b₂ N hcr P J hJ c hsupp hcoef r k₁ k₂ s hrk hs _hodd
  have hS : TripleScaleHyp ν H ℓ W (B : ℝ) := TripleScaleHyp.of_range b ν w B H ℓ W hν hR
  have hw := hR.w_pos
  have := tripleRootField_numberField b w hw
  set X := tripleScale ν 9 H ℓ W with hXdef
  have hX0 : 0 ≤ X := hS.scale_pos.le
  -- denominator of `w`
  obtain ⟨-, Dw, hDw1, hDwle, hDwint⟩ := houseDenominatorHeight b.K w
  have hDwH : (Dw : ℝ) ≤ Real.exp (H : ℝ) := by
    calc
      (Dw : ℝ) ≤ mulHeight₁ w := hDwle
      _ = Real.exp (logHeight₁ w) := (Real.exp_log (mulHeight₁_pos w)).symm
      _ ≤ _ := Real.exp_le_exp.mpr hR.height_le
  -- elementary ranges
  have hpowJ : 1 ≤ 2 ^ (J + 1) := Nat.one_le_two_pow
  have hrk' : r + k₁ + k₂ < P.T :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hpowJ) hrk
  have hr : r ≤ P.T := by omega
  have hk : k₁ + k₂ ≤ P.T := by omega
  have hs' : s ≤ 2 ^ (J + 1) * P.S := hs.le
  have hN := hcr.N_pos
  have hNB : (N : ℝ) ≤ (B : ℝ) := by exact_mod_cast hcr.N_le
  have hB1 : (1 : ℝ) ≤ B := hS.B_one
  have hb₁ : |(b₁ : ℝ)| ≤ (B : ℝ) := by
    rw [← Int.cast_abs]; exact_mod_cast hcr.b₁_le
  have hb₂ : |(b₂ : ℝ)| ≤ (B : ℝ) := by
    rw [← Int.cast_abs]; exact_mod_cast hcr.b₂_le
  have hL : 1 ≤ P.L₁ := by
    have hν0 : 0 < ν := by omega
    have hH0 : 0 < H := by have := hR.H_two; omega
    have hℓ0 : 0 < ℓ := by have := hR.ell_one; omega
    exact Nat.mul_pos (Nat.mul_pos (pow_pos hν0 6) hH0) hℓ0
  -- the algebraic jet
  set t := tripleHalfJetAlgebraic b w P b₁ b₂ N J r k₁ k₂ s c with htdef
  have hcoe : (t : ℝ) = tripleJet b w P b₁ b₂ N J r k₁ k₂ c ((s : ℝ) / 2) :=
    tripleHalfJetAlgebraic_coe b w hw P b₁ b₂ N J r k₁ k₂ s c
  by_cases ht : t = 0
  · left
    rw [← hcoe, ht]
    rfl
  right
  have hhouse : ∀ τ : tripleRootField b w →+* ℂ,
      ‖τ t‖ ≤ Real.exp (tripleHouseConstant b a_c * X) := by
    intro τ
    exact (tripleHalfJetAlgebraic_embedding_norm_le b w hw P b₁ b₂ N J r k₁ k₂ s c (B : ℝ)
      (Real.exp (a_c * X)) (H : ℝ) hN hB1 hb₁ hb₂ hL hr hk hs' (Real.exp_pos _).le hcoef hsupp
      hR.height_le τ).trans (triple_house_raw_le_exp b ν H ℓ W (B : ℝ) a_c hS)
  have hden := tripleHalfJetDenominator_le_exp b.degree ν H ℓ W (B : ℝ) N J Dw hS hR.log_H_le
    hN hNB hDw1 hDwH hJ
  have hint := tripleHalfJetAlgebraic_denominator_isIntegral b w hw P b₁ b₂ N J r k₁ k₂ s Dw hN
    hr hk hs' hDwint c hsupp
  let σ₀ : tripleRootField b w →+* ℂ :=
    Complex.ofRealHom.comp (algebraMap (tripleRootField b w) ℝ)
  have hlow := numberField_exp_lower_bound σ₀ t _ (8 * b.degree) (240 * (b.degree : ℝ) + 14)
    (tripleHouseConstant b a_c) X (tripleRootField_finrank_rat_le b w hw) (by positivity)
    (tripleHouseConstant_nonneg b a_c ha_c.le) hX0 (tripleHalfJetDenominator_pos _ N J Dw hN hDw1)
    ht hint hden hhouse
  have hσ : ‖σ₀ t‖ = |tripleJet b w P b₁ b₂ N J r k₁ k₂ c ((s : ℝ) / 2)| := by
    rw [← hcoe]
    change ‖((algebraMap (tripleRootField b w) ℝ t : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs]
    rfl
  rw [hσ] at hlow
  unfold tripleGapConstant
  exact hlow

end GelfondSarnak.Baker
