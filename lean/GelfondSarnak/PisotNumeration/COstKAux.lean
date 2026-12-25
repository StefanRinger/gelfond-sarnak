import GelfondSarnak.PisotNumeration.COstKGood
import GelfondSarnak.PisotNumeration.COstKCent

/-!
# Marked Ostrowski cube: auxiliary estimates for the final assembly

Paper, Appendix `pisot.tex`, proof of Lemma `c:ostrowski-cube`: elementary bounds used to turn
`(1 - (1-γ)ρ²)^{n/2}` and `2^{-n}` into powers of `Q`.

* `costk_A1_nonneg`, `costk_A1_le_one`: `0 ≤ 𝒜 ≤ 1`;
* `costk_one_sub_exp`: `1 - exp(-2β) ≥ β` for `0 ≤ β ≤ 1/4`;
* `costk_pow_exp`: `(1 - x)^m ≤ exp(-x m)`;
* `costk_exp_rpow`: `exp(-κ' X h) ≤ Q^{-κ X}` when `κ Λ ≤ κ'` and `log Q ≤ h Λ`;
* `costk_tau_le2`, `costk_bad_card`: the parameter bounds.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset MeasureTheory

variable {a : ℕ → ℕ} {A : ℕ}

lemma costk_A1_nonneg {ι : Type*} [Fintype ι] (h : ℕ) (θ c : ι → ℝ) : 0 ≤ costkA1 a h θ c :=
  setIntegral_nonneg measurableSet_Ico fun _ _ => norm_nonneg _

lemma costk_A1_le_one {ι : Type*} [Fintype ι] (h : ℕ) (θ c : ι → ℝ) : costkA1 a h θ c ≤ 1 := by
  have hin : ∀ z, ‖∫ y in Set.Ico (0 : ℝ) 1, costkG a h θ c z y‖ ≤ 1 := fun z => by
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Ico (0 : ℝ) 1) (C := 1)
      (f := costkG a h θ c z) (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)
      (fun y _ => by rw [costk_G_eq, costk_norm_eR])
    simpa [Measure.real, Real.volume_Ico] using this
  unfold costkA1
  have hI : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ico (0 : ℝ) 1) :=
    Measure.integrableOn_of_bounded (M := 1) (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
      aestronglyMeasurable_const (Filter.Eventually.of_forall fun _ => by simp)
  calc ∫ z in Set.Ico (0 : ℝ) 1, ‖∫ y in Set.Ico (0 : ℝ) 1, costkG a h θ c z y‖
      ≤ ∫ z in Set.Ico (0 : ℝ) 1, (1 : ℝ) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hI
          (Filter.Eventually.of_forall hin)
    _ = 1 := by simp [Measure.real, Real.volume_Ico]

lemma costk_one_sub_exp {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1 / 4) : β ≤ 1 - Real.exp (-2 * β) := by
  have h := Real.add_one_le_exp (2 * β)
  have hpos := Real.exp_pos (2 * β)
  have e : Real.exp (-2 * β) = 1 / Real.exp (2 * β) := by
    rw [neg_mul, Real.exp_neg, one_div]
  rw [e, le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hpos]
  nlinarith

lemma costk_pow_exp {x : ℝ} (hx1 : x ≤ 1) (m : ℕ) :
    (1 - x) ^ m ≤ Real.exp (-(x * m)) := by
  calc (1 - x) ^ m ≤ Real.exp (-x) ^ m :=
        pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg x) m
    _ = Real.exp (-(x * m)) := by rw [← Real.exp_nat_mul]; ring_nf

lemma costk_exp_rpow {Q κ κ' X Λ : ℝ} {h : ℕ} (hQ : 1 ≤ Q) (hX : 0 ≤ X) (hκ : 0 ≤ κ)
    (hκκ : κ * Λ ≤ κ') (hlog : Real.log Q ≤ h * Λ) :
    Real.exp (-(κ' * X * h)) ≤ Q ^ (-(κ * X)) := by
  have hQ0 : 0 < Q := by linarith
  rw [Real.rpow_def_of_pos hQ0]
  refine Real.exp_le_exp.mpr ?_
  have hlogQ : 0 ≤ Real.log Q := Real.log_nonneg hQ
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have h1 : κ * X * Real.log Q ≤ κ * X * (h * Λ) :=
    mul_le_mul_of_nonneg_left hlog (mul_nonneg hκ hX)
  have h2 : κ * X * (h * Λ) ≤ κ' * X * h := by
    have := mul_le_mul_of_nonneg_right hκκ (mul_nonneg hX hh); nlinarith
  nlinarith

lemma costk_tau_le2 (hb : Bounded a A) {k e U D B : ℕ} (hU : U = 2 * e + 4) (hD : D = 2 * U + 1)
    (hB : B = 4 * U) (hk : B + 2 ≤ k) :
    4 * ((q a (k - D) + 3 * q a (k - B) : ℕ) : ℝ) / qPrev a (k - U) +
      2 * (4 / q a (k + B)) * q a (k + U) + 4 * (q a k + 1) / qPrev a (k + U - 1) +
      2 * t a k * q a (k - U + 1) ≤ 34 / 2 ^ e := by
  subst hB hD hU
  exact costk_tau_le hb (by omega)

/-- The parameter `e` makes the bad-cell probability small: `8(A+1) · 34/2^e ≤ 2^{-4(R+1)}`. -/
lemma costk_tau_small (A R : ℕ) :
    8 * ((A : ℝ) + 1) * (34 / 2 ^ (4 * R + A + 14)) ≤ (1 / 2) ^ (4 * (R + 1)) := by
  have hA : (A : ℝ) + 1 ≤ 2 ^ A := by
    have : A + 1 ≤ 2 ^ A := Nat.lt_two_pow_self
    exact_mod_cast this
  rw [one_div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have e1 : (2 : ℝ) ^ (4 * R + A + 14) = 2 ^ (4 * (R + 1)) * 2 ^ A * 2 ^ 10 := by
    rw [← pow_add, ← pow_add]; ring_nf
  rw [e1]
  have h2 : (0 : ℝ) < 2 ^ (4 * (R + 1)) := by positivity
  nlinarith

lemma costk_bad_card {n R L : ℕ} (hL : L = n / (2 * (R + 1)) + 1) :
    (n : ℝ) / 2 ≤ ((n - R * (L - 1) : ℕ) : ℝ) ∧ 2 * n ≤ 4 * (R + 1) * L := by
  have h1 : R * (n / (2 * (R + 1))) ≤ n / 2 := by
    have := Nat.div_mul_le_self n (2 * (R + 1))
    have h3 : R * (n / (2 * (R + 1))) * 2 ≤ n := by
      calc R * (n / (2 * (R + 1))) * 2 ≤ (2 * (R + 1)) * (n / (2 * (R + 1))) := by
            have : R * 2 ≤ 2 * (R + 1) := by omega
            calc R * (n / (2 * (R + 1))) * 2 = (R * 2) * (n / (2 * (R + 1))) := by ring
              _ ≤ _ := Nat.mul_le_mul_right _ this
        _ ≤ n := by rw [mul_comm]; exact this
    omega
  subst hL
  rw [Nat.add_sub_cancel]
  constructor
  · have h4 : n / 2 * 2 ≤ n := Nat.div_mul_le_self n 2
    have h5 : (n - R * (n / (2 * (R + 1))) : ℕ) ≥ n - n / 2 := by omega
    have h6 : ((n - n / 2 : ℕ) : ℝ) ≥ (n : ℝ) / 2 := by
      have : n ≤ 2 * (n - n / 2) := by omega
      have : (n : ℝ) ≤ 2 * ((n - n / 2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have : ((n - n / 2 : ℕ) : ℝ) ≤ ((n - R * (n / (2 * (R + 1))) : ℕ) : ℝ) := by
      exact_mod_cast h5
    linarith
  · have := Nat.lt_mul_div_succ n (show 0 < 2 * (R + 1) by omega)
    nlinarith

end GelfondSarnak.PisotNumeration.COst
