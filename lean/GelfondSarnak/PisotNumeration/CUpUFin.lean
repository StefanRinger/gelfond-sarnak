import GelfondSarnak.PisotNumeration.CUpULeafNum

/-!
# The final error of c:upper-tree

Paper: c:upper-tree, item 7. With at most `A_max` directions and at most `C_ι` labels, the
total error `2^A 2^{2^A} η + K Z err_L` is at most `C Q^{-1}`, with `C` depending only on the
fixed parameters, `A_max` and `C_ι`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Parameters GelfondSarnak.Targets GelfondSarnak.Drawing Filter Polynomial
open scoped BigOperators
open Classical

namespace CUpUDat

variable {p : CUpUPar} {dstar : ℕ} (D : CUpUDat p dstar) (τL : Fin p.K → ℝ) (F₀ : ℝ)

/-- The constant of one leaf error. -/
def cE (p : CUpUPar) (Amax Cι : ℕ) (cgrid : ℝ) : ℝ :=
  (2 : ℝ) ^ Amax * p.nS * Cι * 2 ^ Amax * (160 * p.d * ((p.s : ℝ) + 1)) *
    (1 / cgrid + 4 * bR (p := p)) + 12 * 2 ^ Amax

/-- The final constant. -/
def cFin (p : CUpUPar) (Amax Cι : ℕ) (cgrid : ℝ) : ℝ :=
  1 + (2 : ℝ) ^ Amax * 2 ^ (2 ^ Amax) +
    (p.K : ℝ) ^ 2 * ((2 : ℝ) ^ Amax * 2 ^ (2 ^ Amax)) * cE p Amax Cι cgrid

theorem na_le_AT (d₀ : ℕ) (e : Fin p.K) :
    (D.leafSys τL F₀).na d₀ e ≤ (D.leafSys τL F₀).AT d₀ := by
  have h := cupTOff_mono_e ((D.leafSys τL F₀).cc) d₀ (show e.val + 1 ≤ p.K by omega)
  show cupTA _ d₀ (cupTOff _ d₀ e.val) ≤ cupTOff _ d₀ p.K
  rw [cupTOff_succ] at h
  omega

theorem off_le_AT (d₀ : ℕ) (e : Fin p.K) :
    (D.leafSys τL F₀).off d₀ e ≤ (D.leafSys τL F₀).AT d₀ :=
  cupTOff_mono_e _ d₀ (show e.val ≤ p.K by omega)

/-- Paper: c:upper-tree. The final error. -/
theorem fin_of (d₀ : ℕ) (R : D.ι → ℕ) (Amax Cι : ℕ) {cgrid Yh : ℝ} (hcg : 0 < cgrid)
    (hAT : (D.leafSys τL F₀).AT d₀ ≤ Amax) (hcard : Fintype.card D.ι ≤ Cι)
    (hQ2 : 2 ≤ D.Q) (hRb : ∀ b, cgrid * D.Q ≤ R b ∧ (R b : ℝ) ≤ 2 * D.Q ^ 10)
    (hR4 : ∀ b, 4 ≤ R b) (hη0 : 0 ≤ D.etaI Yh) (hη : D.etaI Yh ≤ D.Q ^ (-5 : ℝ)) :
    (2 : ℝ) ^ (D.leafSys τL F₀).AT d₀ * 2 ^ (2 ^ (D.leafSys τL F₀).AT d₀) * D.etaI Yh +
      (D.leafSys τL F₀).K * ((D.leafSys τL F₀).Zf d₀ * D.errLv τL F₀ d₀ R) ≤
      cFin p Amax Cι cgrid * D.Q ^ (-1 : ℝ) := by
  have hQ1 : 1 ≤ D.Q := by linarith
  have hQ0 : 0 < D.Q := by linarith
  set Z : ℝ := (2 : ℝ) ^ Amax * 2 ^ (2 ^ Amax) with hZ
  have hZ1 : (1 : ℝ) ≤ Z := by
    have a1 : (1 : ℝ) ≤ 2 ^ Amax := one_le_pow₀ (by norm_num)
    have a2 : (1 : ℝ) ≤ 2 ^ (2 ^ Amax) := one_le_pow₀ (by norm_num)
    nlinarith
  have hZf : (2 : ℝ) ^ (D.leafSys τL F₀).AT d₀ * 2 ^ (2 ^ (D.leafSys τL F₀).AT d₀) ≤ Z := by
    have a1 : (2 : ℝ) ^ (D.leafSys τL F₀).AT d₀ ≤ 2 ^ Amax := pow_le_pow_right₀ (by norm_num) hAT
    have a2 : (2 : ℝ) ^ (2 ^ (D.leafSys τL F₀).AT d₀) ≤ 2 ^ (2 ^ Amax) :=
      pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by norm_num) hAT)
    exact mul_le_mul a1 a2 (by positivity) (by positivity)
  have hQm1 : D.Q ^ (-1 : ℝ) = 1 / D.Q := by rw [Real.rpow_neg_one]; ring
  have hQ5 : D.Q ^ (-5 : ℝ) ≤ D.Q ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
  -- each leaf error is at most `c_E / Q`
  have hσ : ∀ e b, D.sig R e b ≤ (1 / cgrid + 4 * bR (p := p)) / D.Q := by
    intro e b
    unfold sig
    have hRp : (0 : ℝ) < R b := by have := hR4 b; exact_mod_cast (by omega : 0 < R b)
    have h1 : 1 / (R b : ℝ) ≤ 1 / (cgrid * D.Q) :=
      one_div_le_one_div_of_le (by positivity) (hRb b).1
    have hb0 : 0 ≤ bR (p := p) := by unfold bR; positivity
    have h2 : bR (p := p) * 2 * (D.Q ^ 24)⁻¹ * R b ≤ 4 * bR (p := p) / D.Q := by
      have h3 : bR (p := p) * 2 * (D.Q ^ 24)⁻¹ * R b ≤
          bR (p := p) * 2 * (D.Q ^ 24)⁻¹ * (2 * D.Q ^ 10) :=
        mul_le_mul_of_nonneg_left (hRb b).2 (by positivity)
      have h4 : bR (p := p) * 2 * (D.Q ^ 24)⁻¹ * (2 * D.Q ^ 10) = 4 * bR (p := p) / D.Q ^ 14 := by
        field_simp; ring
      have h5 : 4 * bR (p := p) / D.Q ^ 14 ≤ 4 * bR (p := p) / D.Q :=
        div_le_div_of_nonneg_left (by positivity) hQ0 (by
          calc D.Q = D.Q ^ 1 := (pow_one _).symm
            _ ≤ D.Q ^ 14 := pow_le_pow_right₀ hQ1 (by norm_num))
      linarith
    have : 1 / (cgrid * D.Q) = (1 / cgrid) / D.Q := by field_simp
    rw [add_div]
    linarith
  have herrE : ∀ e, D.errE τL F₀ d₀ R e ≤ cE p Amax Cι cgrid / D.Q := by
    intro e
    unfold errE
    have hoff : (2 : ℝ) ^ (D.leafSys τL F₀).off d₀ e ≤ 2 ^ Amax :=
      pow_le_pow_right₀ (by norm_num) ((D.off_le_AT τL F₀ d₀ e).trans hAT)
    have hna : (2 : ℝ) ^ ((D.leafSys τL F₀).na d₀ e - 1) ≤ 2 ^ Amax :=
      pow_le_pow_right₀ (by norm_num) (le_trans (Nat.sub_le _ _) ((D.na_le_AT τL F₀ d₀ e).trans hAT))
    have hna' : (2 : ℝ) ^ ((D.leafSys τL F₀).na d₀ e) ≤ 2 ^ Amax :=
      pow_le_pow_right₀ (by norm_num) ((D.na_le_AT τL F₀ d₀ e).trans hAT)
    set c₁ := (1 / cgrid + 4 * bR (p := p)) with hc₁
    have hc₁0 : 0 ≤ c₁ := by unfold bR at hc₁; rw [hc₁]; positivity
    have hsum : ∑ b, (2 : ℝ) ^ ((D.leafSys τL F₀).na d₀ e - 1) *
        (2 * (p.d * (80 * ((p.s : ℝ) + 1) * D.sig R e b))) ≤
        Cι * (2 ^ Amax * (160 * p.d * ((p.s : ℝ) + 1)) * (c₁ / D.Q)) := by
      calc _ ≤ ∑ _b : D.ι, (2 : ℝ) ^ Amax * (160 * p.d * ((p.s : ℝ) + 1)) * (c₁ / D.Q) := by
            apply Finset.sum_le_sum
            intro b _
            have hs0 := D.sig_nonneg R hQ0 e b
            have := hσ e b
            calc (2 : ℝ) ^ ((D.leafSys τL F₀).na d₀ e - 1) *
                  (2 * (p.d * (80 * ((p.s : ℝ) + 1) * D.sig R e b))) =
                  (2 : ℝ) ^ ((D.leafSys τL F₀).na d₀ e - 1) * (160 * p.d * ((p.s : ℝ) + 1)) *
                    D.sig R e b := by ring
              _ ≤ (2 : ℝ) ^ Amax * (160 * p.d * ((p.s : ℝ) + 1)) * (c₁ / D.Q) := by
                  gcongr
        _ = (Fintype.card D.ι : ℝ) * ((2 : ℝ) ^ Amax * (160 * p.d * ((p.s : ℝ) + 1)) * (c₁ / D.Q)) := by
            simp
        _ ≤ _ := by
            have : (Fintype.card D.ι : ℝ) ≤ Cι := by exact_mod_cast hcard
            gcongr
    have hvd : vdError ((D.leafSys τL F₀).na d₀ e) (1 * D.Bl F₀ e) (D.Yl F₀ e) ≤
        12 * 2 ^ Amax / D.Q := by
      unfold vdError
      have hY := D.Yl_ge F₀ hQ1 e
      have hB := D.Bl_le F₀ hQ1 e
      have hYpos : (0 : ℝ) < D.Yl F₀ e := by exact_mod_cast D.Yl_pos F₀ e
      have hBQ : (D.Bl F₀ e : ℝ) * D.Q ≤ 2 * D.Yl F₀ e := by
        have h1 : D.Q ^ (2 * p.Fl F₀ e) * D.Q ≤ D.Q ^ p.El F₀ e := by
          rw [← pow_succ]
          exact pow_le_pow_right₀ hQ1 (by
            show 2 * p.Fl F₀ e + 1 ≤ 10 * p.Fl F₀ e
            have : 1 ≤ p.Fl F₀ e := Nat.one_le_iff_ne_zero.mpr (by
              unfold CUpUPar.Fl cupLeafF; have := p.hs; simp; omega)
            omega)
        have : (D.Bl F₀ e : ℝ) * D.Q ≤ D.Q ^ (2 * p.Fl F₀ e) * D.Q :=
          mul_le_mul_of_nonneg_right hB hQ0.le
        linarith
      have h2a : (2 : ℝ) ^ (D.leafSys τL F₀).na d₀ e - 1 ≤ 2 ^ Amax := by linarith
      have h2a0 : (0 : ℝ) ≤ 2 ^ (D.leafSys τL F₀).na d₀ e - 1 := by
        have : (1 : ℝ) ≤ 2 ^ (D.leafSys τL F₀).na d₀ e := one_le_pow₀ (by norm_num)
        linarith
      rw [div_le_div_iff₀ hYpos hQ0]
      push_cast
      have hB0 : (0 : ℝ) ≤ D.Bl F₀ e := by positivity
      calc 6 * ((2 : ℝ) ^ (D.leafSys τL F₀).na d₀ e - 1) * (1 * (D.Bl F₀ e : ℝ)) * D.Q =
            6 * ((2 : ℝ) ^ (D.leafSys τL F₀).na d₀ e - 1) * ((D.Bl F₀ e : ℝ) * D.Q) := by ring
        _ ≤ 6 * 2 ^ Amax * (2 * D.Yl F₀ e) := by gcongr
        _ = 12 * 2 ^ Amax * D.Yl F₀ e := by ring
    have hpre : (2 : ℝ) ^ (D.leafSys τL F₀).off d₀ e * p.nS ≤ 2 ^ Amax * p.nS :=
      mul_le_mul_of_nonneg_right hoff (by positivity)
    have hsum0 : 0 ≤ ∑ b, (2 : ℝ) ^ ((D.leafSys τL F₀).na d₀ e - 1) *
        (2 * (p.d * (80 * ((p.s : ℝ) + 1) * D.sig R e b))) :=
      Finset.sum_nonneg (fun b _ => by have := D.sig_nonneg R hQ0 e b; positivity)
    calc _ ≤ (2 ^ Amax * p.nS) * (Cι * (2 ^ Amax * (160 * p.d * ((p.s : ℝ) + 1)) * (c₁ / D.Q))) +
          12 * 2 ^ Amax / D.Q := by
          gcongr
      _ = cE p Amax Cι cgrid / D.Q := by
          unfold cE; rw [← hc₁]; ring
  have herrL : D.errLv τL F₀ d₀ R ≤ p.K * (cE p Amax Cι cgrid / D.Q) := by
    unfold errLv
    calc _ ≤ ∑ _e : Fin p.K, cE p Amax Cι cgrid / D.Q := Finset.sum_le_sum (fun e _ => herrE e)
      _ = _ := by simp
  have herr0 : 0 ≤ D.errLv τL F₀ d₀ R :=
    Finset.sum_nonneg (fun e _ => D.errE_nonneg τL F₀ d₀ R hQ0 e)
  have hcE0 : 0 ≤ cE p Amax Cι cgrid := by unfold cE bR; positivity
  have hZf' : (D.leafSys τL F₀).Zf d₀ ≤ Z := hZf
  have hZf0 : 0 ≤ (D.leafSys τL F₀).Zf d₀ := by unfold CUpTLeaf.Zf; positivity
  have hK : ((D.leafSys τL F₀).K : ℝ) = p.K := rfl
  rw [hK, hQm1]
  rw [hQm1] at hQ5
  have hT1 : (2 : ℝ) ^ (D.leafSys τL F₀).AT d₀ * 2 ^ (2 ^ (D.leafSys τL F₀).AT d₀) * D.etaI Yh ≤
      Z * (1 / D.Q) := mul_le_mul hZf (hη.trans hQ5) hη0 (by positivity)
  have hT2 : (p.K : ℝ) * ((D.leafSys τL F₀).Zf d₀ * D.errLv τL F₀ d₀ R) ≤
      (p.K : ℝ) ^ 2 * Z * cE p Amax Cι cgrid * (1 / D.Q) := by
    calc (p.K : ℝ) * ((D.leafSys τL F₀).Zf d₀ * D.errLv τL F₀ d₀ R) ≤
          (p.K : ℝ) * (Z * (p.K * (cE p Amax Cι cgrid / D.Q))) := by gcongr
      _ = _ := by ring
  have hQi : 0 ≤ 1 / D.Q := by positivity
  unfold cFin
  rw [← hZ]
  nlinarith

end CUpUDat

end GelfondSarnak.PisotNumeration
