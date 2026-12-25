import GelfondSarnak.LocalLaws.OstWordRec
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Ratio contraction for the word moment generating function (Lemma `cllt:o-mgf`)

Paper, Appendix `pisot-laws.tex`, Lemma `cllt:o-mgf`, proof: "Enumeration by the high digit
gives `A_0(t) = 1`, `A_1(t) = S_{a_1}(t)`, and
`A_l(t) = S_{a_l}(t)A_{l−1}(t) + exp(a_l t)A_{l−2}(t)`. … The ratios `r_l = A_l/A_{l−1}` satisfy
`r_l = S_{a_l} + exp(a_l t)/r_{l−1}`. … in a fixed complex disc `|t| ≤ τ` these ratios stay in a
small neighbourhood of `r_l(0)` … so that `F(t) = ∑_l log(r_l(t)/r_l(0))` is analytic and `O(1)` per
step."

Here (with index shift) `ostRr a h = A_{h+1}/A_h`. The contraction uses `r_h(0) ≥ 1 + 1/(A+1)` for
`h ≥ 1`, the radius `δ = 1/(4(A+1))` and the disc `|t| ≤ τ = δ/(8A²(A+2))`.

Main results:
* `ost_ratio_main`: `A_{h+1}(t) ≠ 0` and `|r_{h+1}(t) − r_{h+1}(0)| ≤ δ` for `|t| ≤ τ`;
* `ostF`, `ostF_exp`, `ostF_zero`, `ostF_norm_le`, `ostF_differentiableOn`:
  `exp F_L = E exp(t z)`, `F_L(0) = 0`, `|F_L| ≤ L/4`, `F_L` analytic on `|t| < τ`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset
open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst

variable {a : ℕ → ℕ} {A : ℕ}

/-- `A_h(t) = ∑_{v<q_h} exp(t z(v))`. -/
def ostAw (a : ℕ → ℕ) (h : ℕ) (t : ℂ) : ℂ := ∑ v ∈ range (q a h), Complex.exp (t * (z a v : ℂ))

/-- `S_m(t) = ∑_{e<m} exp(e t)`. -/
def ostSexp (m : ℕ) (t : ℂ) : ℂ := ∑ e ∈ range m, Complex.exp (t * (e : ℂ))

/-- The ratio `A_{h+1}(t)/A_h(t)` (the paper's `r_{h+1}`). -/
def ostRr (a : ℕ → ℕ) (h : ℕ) (t : ℂ) : ℂ := ostAw a (h + 1) t / ostAw a h t

theorem ostAw_zero_left (a : ℕ → ℕ) (t : ℂ) : ostAw a 0 t = 1 := by
  simp [ostAw, ost_z_zero]

theorem ostAw_at_zero (a : ℕ → ℕ) (h : ℕ) : ostAw a h 0 = q a h := by
  simp [ostAw]

theorem ostSexp_at_zero (m : ℕ) : ostSexp m 0 = m := by
  simp [ostSexp]

theorem ostAw_step (hb : Bounded a A) (h : ℕ) (t : ℂ) :
    ostAw a (h + 1) t = ostSexp (a (h + 1)) t * ostAw a h t +
      Complex.exp (t * (a (h + 1) : ℂ)) *
        ∑ u ∈ range (qPrev a h), Complex.exp (t * (z a u : ℂ)) := by
  have hs := ost_sum_step hb h (fun n : ℕ => Complex.exp (t * (n : ℂ)))
  beta_reduce at hs
  unfold ostAw ostSexp
  rw [hs, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Complex.exp_add]; push_cast; congr 1; ring
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Complex.exp_add]; push_cast; congr 1; ring

theorem ostAw_one (hb : Bounded a A) (t : ℂ) : ostAw a 1 t = ostSexp (a 1) t := by
  rw [ostAw_step hb 0, ostAw_zero_left]; simp

theorem ostAw_succ_succ (hb : Bounded a A) (h : ℕ) (t : ℂ) :
    ostAw a (h + 2) t = ostSexp (a (h + 2)) t * ostAw a (h + 1) t +
      Complex.exp (t * (a (h + 2) : ℂ)) * ostAw a h t := by
  rw [ostAw_step hb (h + 1), qPrev_succ]; rfl

theorem ostRr_succ (hb : Bounded a A) (h : ℕ) (t : ℂ) (hne : ostAw a (h + 1) t ≠ 0) :
    ostRr a (h + 1) t =
      ostSexp (a (h + 2)) t + Complex.exp (t * (a (h + 2) : ℂ)) * (ostRr a h t)⁻¹ := by
  unfold ostRr
  rw [ostAw_succ_succ hb, inv_div]
  field_simp

theorem ostAw_eq_prod (t : ℂ) :
    ∀ L, (∀ h < L, ostAw a h t ≠ 0) → ostAw a L t = ∏ h ∈ range L, ostRr a h t
  | 0, _ => by rw [ostAw_zero_left, prod_range_zero]
  | L + 1, hne => by
    rw [prod_range_succ, ← ostAw_eq_prod t L (fun h hh => hne h (by omega))]
    unfold ostRr
    rw [mul_div_cancel₀ _ (hne L (by omega))]

theorem ostAw_succ_eq {h : ℕ} {t : ℂ} (hne : ostAw a h t ≠ 0) :
    ostAw a (h + 1) t = ostRr a h t * ostAw a h t := by
  unfold ostRr; rw [div_mul_cancel₀ _ hne]

/-! ### The values at `t = 0` -/

/-- `r_{h+1}(0) = q_{h+1}/q_h`. -/
def ostRho0 (a : ℕ → ℕ) (h : ℕ) : ℝ := (q a (h + 1) : ℝ) / q a h

theorem ostRr_at_zero (a : ℕ → ℕ) (h : ℕ) : ostRr a h 0 = (ostRho0 a h : ℂ) := by
  unfold ostRr ostRho0; rw [ostAw_at_zero, ostAw_at_zero]; push_cast; rfl

theorem ostRho0_ge_one (hb : Bounded a A) (h : ℕ) : 1 ≤ ostRho0 a h := by
  unfold ostRho0
  have h0 := cost_q_pos_real hb h
  rw [le_div_iff₀ h0, one_mul]
  have : q a h ≤ q a (h + 1) := by
    rw [q_succ]; have := hb.pos (h + 1) (by omega); nlinarith
  exact_mod_cast this

theorem ostRr_zero_ne (hb : Bounded a A) (h : ℕ) : ostRr a h 0 ≠ 0 := by
  rw [ostRr_at_zero]
  exact_mod_cast (by linarith [ostRho0_ge_one hb h] : ostRho0 a h ≠ 0)

theorem ostRho0_ge (hb : Bounded a A) {h : ℕ} (hh : 1 ≤ h) :
    1 + 1 / ((A : ℝ) + 1) ≤ ostRho0 a h := by
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  unfold ostRho0
  have h0 := cost_q_pos_real hb (k + 1)
  have hk := cost_q_pos_real hb k
  have hrec : (q a (k + 2) : ℝ) = a (k + 2) * q a (k + 1) + q a k := by
    have := q_add_two (a := a) k; exact_mod_cast this
  have ha : (1 : ℝ) ≤ a (k + 2) := by exact_mod_cast hb.pos (k + 2) (by omega)
  have hle : (q a (k + 1) : ℝ) ≤ ((A : ℝ) + 1) * q a k := by
    exact_mod_cast cost_q_succ_le hb k
  rw [show k + 1 + 1 = k + 2 from rfl, hrec, le_div_iff₀ h0]
  have hA : (0 : ℝ) < (A : ℝ) + 1 := by positivity
  have : (q a (k + 1) : ℝ) / ((A : ℝ) + 1) ≤ q a k := by rw [div_le_iff₀ hA]; linarith
  have e1 : (1 + 1 / ((A : ℝ) + 1)) * q a (k + 1) = q a (k + 1) + q a (k + 1) / ((A : ℝ) + 1) := by
    ring
  rw [e1]
  nlinarith

/-! ### Elementary bounds -/

theorem ostSexp_sub_le {m : ℕ} {t : ℂ} (ht : (m : ℝ) * ‖t‖ ≤ 1) :
    ‖ostSexp m t - m‖ ≤ 2 * (m : ℝ) ^ 2 * ‖t‖ := by
  unfold ostSexp
  rw [show (m : ℂ) = ∑ _e ∈ range m, (1 : ℂ) by simp, ← Finset.sum_sub_distrib]
  calc ‖∑ e ∈ range m, (Complex.exp (t * (e : ℂ)) - 1)‖
      ≤ ∑ e ∈ range m, ‖Complex.exp (t * (e : ℂ)) - 1‖ := norm_sum_le _ _
    _ ≤ ∑ _e ∈ range m, 2 * ((m : ℝ) * ‖t‖) := Finset.sum_le_sum fun e he => by
        have hem : (e : ℝ) ≤ m := by exact_mod_cast (Finset.mem_range.mp he).le
        have hle : ‖t * (e : ℂ)‖ ≤ m * ‖t‖ := by
          rw [norm_mul, Complex.norm_natCast, mul_comm]
          exact mul_le_mul_of_nonneg_right hem (norm_nonneg _)
        exact (Complex.norm_exp_sub_one_le (hle.trans ht)).trans (by linarith)
    _ = 2 * (m : ℝ) ^ 2 * ‖t‖ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

/-- The one-step estimate behind the contraction. -/
theorem ost_step_est {S E x x₀ : ℂ} {m : ℝ} (hx : x ≠ 0) (hx₀ : x₀ ≠ 0) :
    ‖(S + E * x⁻¹) - ((m : ℂ) + 1 * x₀⁻¹)‖ ≤
      ‖S - m‖ + ‖E - 1‖ * ‖x⁻¹‖ + ‖x - x₀‖ / (‖x‖ * ‖x₀‖) := by
  have h1 : (S + E * x⁻¹) - ((m : ℂ) + 1 * x₀⁻¹) = (S - m) + (E - 1) * x⁻¹ + (x⁻¹ - x₀⁻¹) := by
    ring
  rw [h1, inv_sub_inv hx hx₀]
  calc ‖(S - m) + (E - 1) * x⁻¹ + (x₀ - x) / (x * x₀)‖
      ≤ ‖(S - m) + (E - 1) * x⁻¹‖ + ‖(x₀ - x) / (x * x₀)‖ := norm_add_le _ _
    _ ≤ ‖S - m‖ + ‖(E - 1) * x⁻¹‖ + ‖(x₀ - x) / (x * x₀)‖ := by
        gcongr; exact norm_add_le _ _
    _ = _ := by rw [norm_mul, norm_div, norm_mul, norm_sub_rev x₀ x]

/-! ### The contraction -/

/-- `δ = 1/(4(A+1))`. -/
def ostDel (A : ℕ) : ℝ := 1 / (4 * ((A : ℝ) + 1))

/-- `τ = δ/(8A²(A+2))`. -/
def ostTau (A : ℕ) : ℝ := ostDel A / (8 * (A : ℝ) ^ 2 * ((A : ℝ) + 2))

theorem ostDel_pos (A : ℕ) : 0 < ostDel A := by unfold ostDel; positivity

theorem ostDel_le (hb : Bounded a A) : ostDel A ≤ 1 / 8 := by
  have hA : (1 : ℝ) ≤ A := by exact_mod_cast ost_one_le_A hb
  unfold ostDel
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem ostTau_pos (hb : Bounded a A) : 0 < ostTau A := by
  have hA : (1 : ℝ) ≤ A := by exact_mod_cast ost_one_le_A hb
  have := ostDel_pos A
  unfold ostTau; positivity

/-- `8 A² τ = δ/(A+2)`. -/
theorem ostTau_mul (hb : Bounded a A) :
    8 * (A : ℝ) ^ 2 * ostTau A = ostDel A / ((A : ℝ) + 2) := by
  have hA : (1 : ℝ) ≤ A := by exact_mod_cast ost_one_le_A hb
  unfold ostTau
  field_simp

theorem ostTau_A_le (hb : Bounded a A) : (A : ℝ) * ostTau A ≤ 1 := by
  have hA : (1 : ℝ) ≤ A := by exact_mod_cast ost_one_le_A hb
  have h1 := ostTau_mul hb
  have hd := ostDel_le hb
  have hτ := ostTau_pos hb
  have h2 : ostDel A / ((A : ℝ) + 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  nlinarith

theorem ost_At_le (hb : Bounded a A) {t : ℂ} (ht : ‖t‖ ≤ ostTau A) : (A : ℝ) * ‖t‖ ≤ 1 := by
  have hA : (1 : ℝ) ≤ A := by exact_mod_cast ost_one_le_A hb
  exact le_trans (mul_le_mul_of_nonneg_left ht (by linarith)) (ostTau_A_le hb)

theorem ost_A2t_le (hb : Bounded a A) {t : ℂ} (ht : ‖t‖ ≤ ostTau A) :
    8 * (A : ℝ) ^ 2 * ‖t‖ ≤ ostDel A / ((A : ℝ) + 2) := by
  rw [← ostTau_mul hb]; exact mul_le_mul_of_nonneg_left ht (by positivity)

theorem ost_del_div_le (A : ℕ) : ostDel A / ((A : ℝ) + 2) ≤ ostDel A :=
  div_le_self (ostDel_pos A).le (by have := Nat.cast_nonneg (α := ℝ) A; linarith)

theorem ost_D0_le (hb : Bounded a A) {t : ℂ} (ht : ‖t‖ ≤ ostTau A) :
    ‖ostRr a 0 t - ostRr a 0 0‖ ≤ 2 * (A : ℝ) ^ 2 * ‖t‖ := by
  have hAt := ost_At_le hb ht
  have e1 : ostRr a 0 t = ostSexp (a 1) t := by
    unfold ostRr; rw [ostAw_one hb, ostAw_zero_left, div_one]
  have e0 : ostRr a 0 0 = (a 1 : ℂ) := by
    unfold ostRr; rw [ostAw_one hb, ostAw_zero_left, div_one, ostSexp_at_zero]
  have ha1 : (a 1 : ℝ) ≤ A := by exact_mod_cast hb.le 1 le_rfl
  have ha1t : (a 1 : ℝ) * ‖t‖ ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right ha1 (norm_nonneg t)) hAt
  rw [e1, e0]
  refine (ostSexp_sub_le ha1t).trans ?_
  have h2 : (a 1 : ℝ) ^ 2 ≤ (A : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) ha1 2
  have := mul_le_mul_of_nonneg_right h2 (norm_nonneg t)
  linarith

theorem ost_low (hb : Bounded a A) {t : ℂ} (h : ℕ)
    (hD : ‖ostRr a h t - ostRr a h 0‖ ≤ ostDel A) : ostRho0 a h - ostDel A ≤ ‖ostRr a h t‖ := by
  have h1 := norm_sub_norm_le (ostRr a h 0) (ostRr a h t)
  have h2 : ‖ostRr a h 0‖ = ostRho0 a h := by
    rw [ostRr_at_zero, Complex.norm_real, Real.norm_of_nonneg (by linarith [ostRho0_ge_one hb h])]
  rw [h2, norm_sub_rev] at h1
  linarith

theorem ost_low78 (hb : Bounded a A) {t : ℂ} (h : ℕ)
    (hD : ‖ostRr a h t - ostRr a h 0‖ ≤ ostDel A) : 7 / 8 ≤ ‖ostRr a h t‖ := by
  have := ost_low hb h hD
  have := ostRho0_ge_one hb h
  have := ostDel_le hb
  linarith

theorem ost_T12 (hb : Bounded a A) {t : ℂ} (ht : ‖t‖ ≤ ostTau A) (h : ℕ)
    (hx78 : 7 / 8 ≤ ‖ostRr a h t‖) :
    ‖ostSexp (a (h + 2)) t - ((a (h + 2) : ℝ) : ℂ)‖ +
      ‖Complex.exp (t * (a (h + 2) : ℂ)) - 1‖ * ‖(ostRr a h t)⁻¹‖ ≤ 5 * ((A : ℝ) ^ 2 * ‖t‖) := by
  have hA : (1 : ℝ) ≤ A := by exact_mod_cast ost_one_le_A hb
  have hAt := ost_At_le hb ht
  have hnt := norm_nonneg t
  have ha2 : (a (h + 2) : ℝ) ≤ A := by exact_mod_cast hb.le (h + 2) (by omega)
  have ha2t : (a (h + 2) : ℝ) * ‖t‖ ≤ 1 := le_trans (mul_le_mul_of_nonneg_right ha2 hnt) hAt
  have hT1 : ‖ostSexp (a (h + 2)) t - ((a (h + 2) : ℝ) : ℂ)‖ ≤ 2 * ((A : ℝ) ^ 2 * ‖t‖) := by
    have h1 := ostSexp_sub_le ha2t
    have h2 : (a (h + 2) : ℝ) ^ 2 ≤ (A : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) ha2 2
    have h3 := mul_le_mul_of_nonneg_right h2 hnt
    rw [Complex.ofReal_natCast]
    linarith
  have hn : ‖t * (a (h + 2) : ℂ)‖ ≤ (A : ℝ) * ‖t‖ := by
    rw [norm_mul, Complex.norm_natCast, mul_comm]
    exact mul_le_mul_of_nonneg_right ha2 hnt
  have he := Complex.norm_exp_sub_one_le (hn.trans hAt)
  have hinv : ‖(ostRr a h t)⁻¹‖ ≤ 8 / 7 := by
    rw [norm_inv, inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hAA : (A : ℝ) * ‖t‖ ≤ (A : ℝ) ^ 2 * ‖t‖ := by
    have : (A : ℝ) ≤ (A : ℝ) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this hnt
  have hT2 : ‖Complex.exp (t * (a (h + 2) : ℂ)) - 1‖ * ‖(ostRr a h t)⁻¹‖ ≤
      (2 * ((A : ℝ) * ‖t‖)) * (8 / 7) :=
    mul_le_mul (he.trans (by linarith)) hinv (norm_nonneg _) (by positivity)
  refine (add_le_add hT1 hT2).trans ?_
  have : 0 ≤ (A : ℝ) ^ 2 * ‖t‖ := by positivity
  linarith

theorem ost_rr_sub_le (hb : Bounded a A) {t : ℂ} (h : ℕ) (hne : ostAw a (h + 1) t ≠ 0)
    (hx : ostRr a h t ≠ 0) :
    ‖ostRr a (h + 1) t - ostRr a (h + 1) 0‖ ≤
      (‖ostSexp (a (h + 2)) t - ((a (h + 2) : ℝ) : ℂ)‖ +
        ‖Complex.exp (t * (a (h + 2) : ℂ)) - 1‖ * ‖(ostRr a h t)⁻¹‖) +
      ‖ostRr a h t - ostRr a h 0‖ / (‖ostRr a h t‖ * ostRho0 a h) := by
  have hx₀ := ostRr_zero_ne hb (a := a) h
  have hne0 : ostAw a (h + 1) 0 ≠ 0 := by
    rw [ostAw_at_zero]; exact_mod_cast Nat.pos_iff_ne_zero.mp (cost_q_pos hb (h + 1))
  have hx₀n : ‖ostRr a h 0‖ = ostRho0 a h := by
    rw [ostRr_at_zero, Complex.norm_real, Real.norm_of_nonneg (by linarith [ostRho0_ge_one hb h])]
  rw [ostRr_succ hb h t hne, ostRr_succ hb h 0 hne0, zero_mul, Complex.exp_zero,
    ostSexp_at_zero, ← hx₀n]
  have := ost_step_est (m := (a (h + 2) : ℝ)) (S := ostSexp (a (h + 2)) t)
    (E := Complex.exp (t * (a (h + 2) : ℂ))) hx hx₀
  rw [Complex.ofReal_natCast] at this ⊢
  exact this

theorem ost_third_zero {D x ρ : ℝ} (hD : 0 ≤ D) (hx : 7 / 8 ≤ x) (hρ : 1 ≤ ρ) :
    D / (x * ρ) ≤ 8 / 7 * D := by
  have hxρ : 7 / 8 ≤ x * ρ := by nlinarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem ost_third_pos {D x ρ c : ℝ} (hD : 0 ≤ D) (hc : 0 < c) (hx : 1 ≤ x) (hρ : 1 + c ≤ ρ) :
    D / (x * ρ) ≤ D - D * c / (1 + c) := by
  have hxρ : 1 + c ≤ x * ρ := by nlinarith
  have e : D - D * c / (1 + c) = D / (1 + c) := by field_simp; ring
  rw [e]
  exact div_le_div_of_nonneg_left hD (by linarith) hxρ

/-- The one-step contraction. -/
theorem ost_step (hb : Bounded a A) {t : ℂ} (ht : ‖t‖ ≤ ostTau A) (h : ℕ)
    (hne : ostAw a (h + 1) t ≠ 0) (hD : ‖ostRr a h t - ostRr a h 0‖ ≤ ostDel A)
    (hD0 : h = 0 → ‖ostRr a h t - ostRr a h 0‖ ≤ 2 * (A : ℝ) ^ 2 * ‖t‖) :
    ‖ostRr a (h + 1) t - ostRr a (h + 1) 0‖ ≤ ostDel A := by
  have hx78 := ost_low78 hb h hD
  have hx : ostRr a h t ≠ 0 := norm_pos_iff.mp (by linarith)
  have h1 := ost_rr_sub_le hb h hne hx
  have h2 := ost_T12 hb ht h hx78
  have h8 := ost_A2t_le hb ht
  have h9 := ost_del_div_le A
  have hDn := norm_nonneg (ostRr a h t - ostRr a h 0)
  rcases Nat.eq_zero_or_pos h with rfl | hpos
  · have h3 := ost_third_zero hDn hx78 (ostRho0_ge_one hb 0)
    have h4 := hD0 rfl
    linarith
  · have hc : (0 : ℝ) < 1 / ((A : ℝ) + 1) := by positivity
    have hρ := ostRho0_ge hb hpos
    have hδρ : ostDel A ≤ 1 / ((A : ℝ) + 1) := by
      have hA : (1 : ℝ) ≤ A := by exact_mod_cast ost_one_le_A hb
      unfold ostDel; rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hx1 : 1 ≤ ‖ostRr a h t‖ := by have := ost_low hb h hD; linarith
    have h3 := ost_third_pos hDn hc hx1 hρ
    have e : ∀ y : ℝ, y - y * (1 / ((A : ℝ) + 1)) / (1 + 1 / ((A : ℝ) + 1)) =
        y * (((A : ℝ) + 1) / ((A : ℝ) + 2)) := by
      intro y; field_simp; ring
    have e' : ostDel A * (((A : ℝ) + 1) / ((A : ℝ) + 2)) = ostDel A - ostDel A / ((A : ℝ) + 2) := by
      field_simp; ring
    have h5 := mul_le_mul_of_nonneg_right hD (by positivity : (0 : ℝ) ≤ ((A : ℝ) + 1) / ((A : ℝ) + 2))
    rw [e] at h3
    rw [e'] at h5
    refine h1.trans ((add_le_add h2 (h3.trans h5)).trans ?_)
    have : 0 ≤ (A : ℝ) ^ 2 * ‖t‖ := by positivity
    linarith

/-- Paper: `cllt:o-mgf` (proof, ratio contraction). For `|t| ≤ τ` and every `h`,
`A_{h+1}(t) ≠ 0` and `|r_{h+1}(t) − r_{h+1}(0)| ≤ δ`. -/
theorem ost_ratio_main (hb : Bounded a A) {t : ℂ} (ht : ‖t‖ ≤ ostTau A) :
    ∀ h, ostAw a (h + 1) t ≠ 0 ∧ ‖ostRr a h t - ostRr a h 0‖ ≤ ostDel A := by
  have hD0 := ost_D0_le hb ht
  have hD0δ : ‖ostRr a 0 t - ostRr a 0 0‖ ≤ ostDel A := by
    have h8 := ost_A2t_le hb ht
    have h9 := ost_del_div_le A
    have : 0 ≤ (A : ℝ) ^ 2 * ‖t‖ := by positivity
    linarith
  intro h
  induction h with
  | zero =>
    refine ⟨?_, hD0δ⟩
    have hx78 := ost_low78 hb 0 hD0δ
    have : ostAw a 1 t = ostRr a 0 t := by unfold ostRr; rw [ostAw_zero_left, div_one]
    rw [this]; exact norm_pos_iff.mp (by linarith)
  | succ h ih =>
    have hD' := ost_step hb ht h ih.1 ih.2 (fun h0 => by subst h0; exact hD0)
    refine ⟨?_, hD'⟩
    have hx78 := ost_low78 hb (h + 1) hD'
    have hrr : ostRr a (h + 1) t ≠ 0 := norm_pos_iff.mp (by linarith)
    rw [ostAw_succ_eq ih.1]
    exact mul_ne_zero hrr ih.1

theorem ostAw_ne_zero (hb : Bounded a A) {t : ℂ} (ht : ‖t‖ ≤ ostTau A) (h : ℕ) :
    ostAw a h t ≠ 0 := by
  rcases h with _ | h
  · rw [ostAw_zero_left]; exact one_ne_zero
  · exact (ost_ratio_main hb ht h).1

/-! ### The logarithm `F_L` -/

/-- `g_h(t) = log(r_{h+1}(t)/r_{h+1}(0))`. -/
def ostG (a : ℕ → ℕ) (h : ℕ) (t : ℂ) : ℂ := Complex.log (ostRr a h t / ostRr a h 0)

/-- `F_L(t) = ∑_{h<L} log(r_{h+1}(t)/r_{h+1}(0))`. -/
def ostF (a : ℕ → ℕ) (L : ℕ) (t : ℂ) : ℂ := ∑ h ∈ range L, ostG a h t

theorem ost_ratio_quot (hb : Bounded a A) {t : ℂ} (ht : ‖t‖ ≤ ostTau A) (h : ℕ) :
    ‖ostRr a h t / ostRr a h 0 - 1‖ ≤ ostDel A := by
  have hne := ostRr_zero_ne hb (a := a) h
  have hρ1 := ostRho0_ge_one hb h
  rw [show ostRr a h t / ostRr a h 0 - 1 = (ostRr a h t - ostRr a h 0) / ostRr a h 0 by
    field_simp, norm_div, ostRr_at_zero, Complex.norm_real, Real.norm_of_nonneg (by linarith),
    ← ostRr_at_zero]
  have hD := (ost_ratio_main hb ht h).2
  calc ‖ostRr a h t - ostRr a h 0‖ / ostRho0 a h ≤ ‖ostRr a h t - ostRr a h 0‖ :=
        div_le_self (norm_nonneg _) hρ1
    _ ≤ ostDel A := hD

theorem ostG_norm_le (hb : Bounded a A) {t : ℂ} (ht : ‖t‖ ≤ ostTau A) (h : ℕ) :
    ‖ostG a h t‖ ≤ 1 / 4 := by
  have hq := ost_ratio_quot hb ht h
  have hδ := ostDel_le hb
  unfold ostG
  have := Complex.norm_log_one_add_half_le_self (z := ostRr a h t / ostRr a h 0 - 1)
    (by linarith)
  rw [add_sub_cancel] at this
  linarith

theorem ostG_exp (hb : Bounded a A) {t : ℂ} (ht : ‖t‖ ≤ ostTau A) (h : ℕ) :
    Complex.exp (ostG a h t) = ostRr a h t / ostRr a h 0 := by
  unfold ostG
  refine Complex.exp_log ?_
  intro h0
  have hq := ost_ratio_quot hb ht h
  rw [h0, zero_sub, norm_neg, norm_one] at hq
  have := ostDel_le hb
  linarith

theorem ostG_zero (hb : Bounded a A) (h : ℕ) : ostG a h 0 = 0 := by
  unfold ostG; rw [div_self (ostRr_zero_ne hb h), Complex.log_one]

theorem ostAw_differentiable (a : ℕ → ℕ) (h : ℕ) : Differentiable ℂ (ostAw a h) := by
  unfold ostAw
  intro t
  have : DifferentiableAt ℂ (fun t : ℂ => ∑ v ∈ range (q a h), Complex.exp (t * (z a v : ℂ))) t :=
    DifferentiableAt.fun_sum fun v _ =>
      ((differentiableAt_id.mul_const (z a v : ℂ)).cexp)
  exact this

theorem ostG_differentiableAt (hb : Bounded a A) {t : ℂ} (ht : ‖t‖ ≤ ostTau A) (h : ℕ) :
    DifferentiableAt ℂ (ostG a h) t := by
  unfold ostG
  refine DifferentiableAt.clog ?_ ?_
  · refine DifferentiableAt.div_const ?_ _
    unfold ostRr
    exact ((ostAw_differentiable a (h + 1)) t).div ((ostAw_differentiable a h) t)
      (ostAw_ne_zero hb ht h)
  · have hq := ost_ratio_quot hb ht h
    have hδ := ostDel_le hb
    have := Complex.mem_slitPlane_of_norm_lt_one (z := ostRr a h t / ostRr a h 0 - 1)
      (by linarith)
    rwa [add_sub_cancel] at this

theorem ostG_differentiableOn (hb : Bounded a A) (h : ℕ) :
    DifferentiableOn ℂ (ostG a h) (Metric.ball (0 : ℂ) (ostTau A)) := fun t ht =>
  (ostG_differentiableAt hb (by simpa using (Metric.mem_ball.mp ht).le) h).differentiableWithinAt

theorem ostF_differentiableOn (hb : Bounded a A) (L : ℕ) :
    DifferentiableOn ℂ (ostF a L) (Metric.ball (0 : ℂ) (ostTau A)) := by
  unfold ostF
  intro t ht
  exact (DifferentiableAt.fun_sum fun h _ =>
    ostG_differentiableAt hb (by simpa using (Metric.mem_ball.mp ht).le) h).differentiableWithinAt

theorem ostF_zero (hb : Bounded a A) (L : ℕ) : ostF a L 0 = 0 := by
  unfold ostF; simp [ostG_zero hb]

theorem ostF_norm_le (hb : Bounded a A) {t : ℂ} (ht : ‖t‖ ≤ ostTau A) (L : ℕ) :
    ‖ostF a L t‖ ≤ L / 4 := by
  unfold ostF
  calc ‖∑ h ∈ range L, ostG a h t‖ ≤ ∑ h ∈ range L, ‖ostG a h t‖ := norm_sum_le _ _
    _ ≤ ∑ _h ∈ range L, (1 / 4 : ℝ) := Finset.sum_le_sum fun h _ => ostG_norm_le hb ht h
    _ = L / 4 := by rw [sum_const, card_range, nsmul_eq_mul]; ring

theorem ostWordMgf_eq (a : ℕ → ℕ) (L : ℕ) (t : ℂ) :
    ostWordMgf a L t = ostAw a L t / (q a L : ℂ) := rfl

/-- Paper: `cllt:o-mgf`. `exp F_L(t) = E exp(t z)` on `|t| ≤ τ`. -/
theorem ostF_exp (hb : Bounded a A) {t : ℂ} (ht : ‖t‖ ≤ ostTau A) (L : ℕ) :
    Complex.exp (ostF a L t) = ostWordMgf a L t := by
  unfold ostF
  rw [Complex.exp_sum, Finset.prod_congr rfl fun h _ => ostG_exp hb ht h, Finset.prod_div_distrib,
    ← ostAw_eq_prod t L (fun h _ => ostAw_ne_zero hb ht h),
    ← ostAw_eq_prod 0 L (fun h _ => ostAw_ne_zero hb (by simpa using (ostTau_pos hb).le) h),
    ostAw_at_zero, ostWordMgf_eq]

end GelfondSarnak.LocalLaws
