import GelfondSarnak.PisotNumeration.CCubeLElemAux

/-!
# The placement of the centres (`c:cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:cube`: "Place `N ≍ W` centres, separated by a
fixed gap, in the window `[R_*, R_* + κW]` below the level `R_*` where the hypotheses on the data
hold." These are the elementary inequalities on the centre depths `b_v = s_d + vG`,
`N = ⌊W/(A₀G)⌋`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

variable {β : ℝ}

theorem ccubeL_gap {L G G' h : ℕ} (hG : G' ≤ G) (e : Fin L → ℕ) (he : ∀ j, e j = (j : ℕ) * G + h)
    (i j : Fin L) (hij : i < j) : e i + G' ≤ e j := by
  have h1 : (i : ℕ) + 1 ≤ j := hij
  have h2 := Nat.mul_le_mul_right G h1
  rw [add_mul, one_mul] at h2
  rw [he, he]; omega

theorem ccubeL_gap_mono {L N G G' : ℕ} (hG : G' ≤ G) (f : Fin L → Fin N) (hf : StrictMono f)
    (e : Fin L → ℕ) (he : ∀ j, e j = (f j : ℕ) * G) (i j : Fin L) (hij : i < j) :
    e i + G' ≤ e j := by
  have h1 : (f i : ℕ) + 1 ≤ f j := hf hij
  have h2 := Nat.mul_le_mul_right G h1
  rw [add_mul, one_mul] at h2
  rw [he, he]; omega

theorem ccubeL_mul_lt {v W A G : ℕ} (hAG : 0 < A * G) (hv : v < W / (A * G)) :
    v * (A * G) < W := by
  have := (Nat.le_div_iff_mul_le hAG).1 hv
  rw [Nat.succ_mul] at this
  omega

theorem ccubeL_pos_bound {η : ℝ} (hη : 0 < η) {A G W v h w₀ : ℕ} (hA : 4 / η ≤ A)
    (hAG : 0 < A * G) (hv : v < W / (A * G)) (hW : 4 * h / η + 2 * w₀ ≤ W) (hw : w₀ ≤ W) :
    ((v * G + h : ℕ) : ℝ) ≤ η / 2 * ((W - w₀ : ℕ) : ℝ) := by
  have h1 := ccubeL_mul_lt hAG hv
  have hA0 : (0 : ℝ) < A := by
    have : 0 < A := Nat.pos_of_mul_pos_right hAG
    exact_mod_cast this
  have h2 : ((v * G : ℕ) : ℝ) * A ≤ W := by
    have : v * G * A ≤ W := by
      have : v * G * A = v * (A * G) := by ring
      omega
    exact_mod_cast this
  have h3 : ((v * G : ℕ) : ℝ) ≤ η / 4 * W := by
    have hηA : 4 ≤ η * A := by rw [div_le_iff₀ hη] at hA; linarith
    have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
    nlinarith
  push_cast [Nat.cast_sub hw] at h3 ⊢
  have h4 : 4 * (h : ℝ) / η + 2 * w₀ ≤ W := hW
  have h5 : (h : ℝ) ≤ η / 4 * (W - 2 * w₀) := by
    have : 4 * (h : ℝ) / η ≤ W - 2 * w₀ := by linarith
    rw [div_le_iff₀ hη] at this
    linarith
  nlinarith

theorem ccubeL_N_lower {A G W : ℕ} (hAG : 0 < A * G) (hW : 2 * (A * G) ≤ W) :
    (W : ℝ) / (2 * ((A * G : ℕ) : ℝ)) ≤ ((W / (A * G) : ℕ) : ℝ) := by
  have hAG' : (0 : ℝ) < ((A * G : ℕ) : ℝ) := by exact_mod_cast hAG
  have h1 : W < W / (A * G) * (A * G) + A * G := Nat.lt_div_mul_add hAG
  have h2 : (W : ℝ) < ((W / (A * G) : ℕ) : ℝ) * ((A * G : ℕ) : ℝ) + ((A * G : ℕ) : ℝ) := by
    exact_mod_cast h1
  have h3 : (2 * ((A * G : ℕ) : ℝ)) ≤ W := by exact_mod_cast hW
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem ccubeL_lam_bound {A G W w₀ : ℕ} (hAG : 0 < A * G) (hW : 2 * (A * G) ≤ W) :
    1 / (2 * ((A * G : ℕ) : ℝ)) * ((W - w₀ : ℕ) : ℝ) ≤ ((W / (A * G) : ℕ) : ℝ) := by
  refine le_trans ?_ (ccubeL_N_lower hAG hW)
  have hAG' : (0 : ℝ) < ((A * G : ℕ) : ℝ) := by exact_mod_cast hAG
  have : ((W - w₀ : ℕ) : ℝ) ≤ W := by exact_mod_cast Nat.sub_le W w₀
  rw [one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right this (by positivity)

theorem ccubeL_reg_small (hβ : 1 < β) {s Ss ε : ℝ} (hs : 0 ≤ s) (hSs : 0 ≤ Ss) (hε : 0 < ε)
    {W N e sd : ℕ} (b : Fin N → ℕ) (hb : ∀ v, sd ≤ b v) (hN : N ≤ W) (he : e + W ≤ sd)
    (hW : 4 * (s * Ss + 1) / ε * W ≤ β ^ W) {t : ℝ} (ht : t ≤ Ss) :
    β ^ e * (∑ v, s / β ^ b v) * t < ε / 2 := by
  have hβ0 : 0 < β := by linarith
  have hsum : ∑ v, s / β ^ b v ≤ N * (s / β ^ sd) := by
    have : ∀ v, s / β ^ b v ≤ s / β ^ sd := fun v =>
      div_le_div_of_nonneg_left hs (pow_pos hβ0 _) (pow_le_pow_right₀ hβ.le (hb v))
    calc ∑ v, s / β ^ b v ≤ ∑ _v : Fin N, s / β ^ sd := Finset.sum_le_sum fun v _ => this v
      _ = N * (s / β ^ sd) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hN' : (N : ℝ) ≤ W := by exact_mod_cast hN
  have hpsd : β ^ e * β ^ W ≤ β ^ sd := by
    rw [← pow_add]; exact pow_le_pow_right₀ hβ.le he
  have hpW : 0 < β ^ W := pow_pos hβ0 _
  have hpe : 0 < β ^ e := pow_pos hβ0 _
  have hpsd0 : 0 < β ^ sd := pow_pos hβ0 _
  have h1 : β ^ e * (∑ v, s / β ^ b v) * t ≤ W * s * Ss / β ^ W := by
    have h2 : β ^ e * (∑ v, s / β ^ b v) * t ≤ β ^ e * (N * (s / β ^ sd)) * Ss := by
      have : 0 ≤ ∑ v, s / β ^ b v := Finset.sum_nonneg fun v _ => by positivity
      calc β ^ e * (∑ v, s / β ^ b v) * t ≤ β ^ e * (∑ v, s / β ^ b v) * Ss :=
            mul_le_mul_of_nonneg_left ht (by positivity)
        _ ≤ β ^ e * (N * (s / β ^ sd)) * Ss := by gcongr
    refine h2.trans ?_
    rw [div_eq_mul_inv, div_eq_mul_inv]
    have h3 : β ^ e * (β ^ sd)⁻¹ ≤ (β ^ W)⁻¹ := by
      rw [← div_eq_mul_inv, div_le_iff₀ hpsd0, ← div_eq_inv_mul, le_div_iff₀ hpW]
      linarith
    have h4 : 0 ≤ s * Ss := mul_nonneg hs hSs
    calc β ^ e * (N * (s * (β ^ sd)⁻¹)) * Ss = (β ^ e * (β ^ sd)⁻¹) * (N * (s * Ss)) := by ring
      _ ≤ (β ^ W)⁻¹ * (W * (s * Ss)) := by
          gcongr
      _ = W * s * Ss * (β ^ W)⁻¹ := by ring
  refine lt_of_le_of_lt h1 ?_
  rw [div_lt_iff₀ hpW]
  have h5 : (W : ℝ) * (s * Ss + 1) ≤ ε / 4 * β ^ W := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hε] at hW
    nlinarith
  have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  nlinarith

end GelfondSarnak.PisotNumeration
