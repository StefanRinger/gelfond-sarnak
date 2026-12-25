import GelfondSarnak.PisotNumeration.CFPrmStatement
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The level estimate, Cauchy property of `C_R` and the power estimate

Paper, proof of Theorem `c:finite-state-primes`: "Comparing two `R` against the full dyadic
sample shows that `C_R` is uniformly Cauchy, with `sup_b |C_R(b) − C(b)| ≪ H^{−c₂}`", and "For a
rate take `H ≍ X^ε` … Dyadic summation yields the interval estimate."

The terminal part of the proof (sections `c:terminal`, the comparison, the calibrations
(c:terminal-calibration), (c:averaged-calibration), (c:prime-terminal-limsup) and the cut
shifts) yields, at every level `R` in the range `R₀ ≤ R ≤ ε₁ log_β X`, the estimate
`CFPrmLevelEstimate`:
`|∑_{n ∈ I} Λ(n) a₀(P(n)+b) − |I| C_R(b)| ≤ K(X log(2X) β^{−c₂R} + X^{1−η})`
uniformly in `b ≥ 0` and intervals `I ⊂ [1, X]` (`H = β^w`, `R ≍ (A₃+1)w`; the `log(2X)` is the
one of the growing-scale failure bound). This file derives from it

* `cfprm_CR_norm_le`: `|C_R(b)| ≤ 1` (from `|a₀| ≤ 1` and the existence of the means);
* `cfprm_limit`: the limit `C(b)` exists, with `|C_R(b) − C(b)| ≤ K β^{−cR}` for `R ≥ R₁`
  (comparison of consecutive levels at the scale `X = β^{(R+1)/ε₁}`, then a geometric series);
* `cfprm_power`: `sup_{b, I ⊂ [1, X]} |∑_{n ∈ I} Λ(n) a₀(P(n)+b) − |I| C(b)| ≤ K X^{1−η}`
  (the level `R = ⌊ε₁ log_β X⌋`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open Filter Topology GelfondSarnak.Automata

/-- Paper, proof of c:finite-state-primes, (c:prime-terminal-limsup) and the rate paragraph:
the level estimate. For `R₀ ≤ R ≤ ε₁ log_β X`, uniformly in `b ≥ 0` and `[m₁, m₂] ⊂ [1, X]`,
`|∑_{m₁ ≤ n ≤ m₂} Λ(n) f(P(n)+b) − |I| C_R(b)| ≤ K(X log(2X) β^{−c₂R} + X^{1−η})`. -/
def CFPrmLevelEstimate (β : ℝ) (f : ℕ → ℂ) (P : Polynomial ℚ) (M₀ N : ℕ) : Prop :=
  ∃ ε₁ c₂ η K : ℝ, 0 < ε₁ ∧ 0 < c₂ ∧ 0 < η ∧ ∃ R₀ : ℕ,
    ∀ X : ℝ, 2 ≤ X → ∀ R : ℕ, R₀ ≤ R → (R : ℝ) ≤ ε₁ * Real.logb β X →
      ∀ b m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
        ‖cfprmSum f P b m₁ m₂ - ((Finset.Icc m₁ m₂).card : ℂ) * cfprmCR f P M₀ N R b‖ ≤
          K * (X * Real.log (2 * X) * β ^ (-(c₂ * (R : ℝ))) + X ^ (1 - η))

/-! ### Bounds for the means and for `C_R` -/

theorem cfprm_progressionMean_norm_le {f : ℕ → ℂ} (hf : ∀ v, ‖f v‖ ≤ 1) (M : ℕ) (r : ZMod M)
    (Y : ℕ) : ‖progressionMean f M r Y‖ ≤ 1 := by
  unfold progressionMean progressionCount
  set s := (Finset.range Y).filter (fun n : ℕ => (n : ZMod M) = r)
  have hs : ‖∑ n ∈ s, f n‖ ≤ (s.card : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ s, ‖f n‖ ≤ ∑ _n ∈ s, (1 : ℝ) := Finset.sum_le_sum fun n _ => hf n
      _ = s.card := by simp
  rcases Nat.eq_zero_or_pos s.card with h | h
  · simp [h]
  · rw [norm_div, Complex.norm_natCast]
    exact div_le_one_of_le₀ hs (Nat.cast_nonneg _)

theorem cfprm_mean_eq {f : ℕ → ℂ} {M : ℕ} {r : ZMod M} {ℓ : ℂ}
    (h : Tendsto (progressionMean f M r) atTop (𝓝 ℓ)) : cfprmMean f M r = ℓ :=
  h.limUnder_eq

theorem cfprm_mean_tendsto {f : ℕ → ℂ} {M : ℕ} {r : ZMod M} (h : HasProgressionMean f M r) :
    Tendsto (progressionMean f M r) atTop (𝓝 (cfprmMean f M r)) := by
  obtain ⟨ℓ, hℓ⟩ := h
  rw [cfprm_mean_eq hℓ]
  exact hℓ

theorem cfprm_mean_norm_le {f : ℕ → ℂ} (hf : ∀ v, ‖f v‖ ≤ 1) {M : ℕ} {r : ZMod M}
    (h : HasProgressionMean f M r) : ‖cfprmMean f M r‖ ≤ 1 :=
  le_of_tendsto' (cfprm_mean_tendsto h).norm fun Y => cfprm_progressionMean_norm_le hf M r Y

theorem cfprmM_pos {M₀ N : ℕ} (hM₀ : 1 ≤ M₀) (hN : 1 ≤ N) (R : ℕ) : 1 ≤ cfprmM M₀ N R :=
  Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (pow_ne_zero _ (by omega)))

theorem cfprmT_pos (P : Polynomial ℚ) {M₀ N : ℕ} (hM₀ : 1 ≤ M₀) (hN : 1 ≤ N) (R : ℕ) :
    0 < cfprmT P M₀ N R :=
  Nat.mul_pos (Nat.factorial_pos _) (cfprmM_pos hM₀ hN R)

theorem cfprm_card_coprime (T : ℕ) :
    ((Finset.range T).filter (fun u => Nat.Coprime u T)).card = Nat.totient T := by
  rw [Nat.totient_eq_card_coprime]
  congr 1
  exact Finset.filter_congr fun u _ => Nat.coprime_comm

/-- `|C_R(b)| ≤ 1`. -/
theorem cfprm_CR_norm_le {f : ℕ → ℂ} (hf : ∀ v, ‖f v‖ ≤ 1)
    (hmeans : ∀ M : ℕ, 1 ≤ M → ∀ r : ZMod M, HasProgressionMean f M r) (P : Polynomial ℚ)
    {M₀ N : ℕ} (hM₀ : 1 ≤ M₀) (hN : 1 ≤ N) (R b : ℕ) : ‖cfprmCR f P M₀ N R b‖ ≤ 1 := by
  unfold cfprmCR
  have hT := cfprmT_pos P hM₀ hN R
  have hφ : (0 : ℝ) < (Nat.totient (cfprmT P M₀ N R) : ℝ) := by
    exact_mod_cast Nat.totient_pos.2 hT
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hs : ‖∑ u ∈ (Finset.range (cfprmT P M₀ N R)).filter
      (fun u => Nat.Coprime u (cfprmT P M₀ N R)),
      cfprmMean f (cfprmM M₀ N R) ((intEval P u + b : ℤ) : ZMod (cfprmM M₀ N R))‖ ≤
        (Nat.totient (cfprmT P M₀ N R) : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _u ∈ (Finset.range (cfprmT P M₀ N R)).filter
          (fun u => Nat.Coprime u (cfprmT P M₀ N R)), (1 : ℝ) :=
          Finset.sum_le_sum fun u _ => cfprm_mean_norm_le hf (hmeans _ (cfprmM_pos hM₀ hN R) _)
      _ = _ := by rw [Finset.sum_const, cfprm_card_coprime]; simp
  calc (Nat.totient (cfprmT P M₀ N R) : ℝ)⁻¹ * ‖_‖
      ≤ (Nat.totient (cfprmT P M₀ N R) : ℝ)⁻¹ * (Nat.totient (cfprmT P M₀ N R) : ℝ) :=
        mul_le_mul_of_nonneg_left hs (inv_nonneg.2 hφ.le)
    _ = 1 := inv_mul_cancel₀ hφ.ne'

/-! ### Real-analytic lemmas -/

theorem cfprm_rpow_le_rpow {β : ℝ} (hβ : 1 < β) {a b : ℝ} (h : a ≤ b) : β ^ a ≤ β ^ b :=
  Real.rpow_le_rpow_of_exponent_le hβ.le h

/-- `R β^{−cR} ≤ (2/(c log β)) β^{−(c/2)R}`. -/
theorem cfprm_mul_rpow_le {β : ℝ} (hβ : 1 < β) {c : ℝ} (hc : 0 < c) (R : ℝ) :
    R * β ^ (-(c * R)) ≤ 2 / (c * Real.log β) * β ^ (-(c / 2 * R)) := by
  have hβ0 : 0 < β := by linarith
  have hlog : 0 < Real.log β := Real.log_pos hβ
  have hexp : c / 2 * R * Real.log β < β ^ (c / 2 * R) := by
    rw [Real.rpow_def_of_pos hβ0]
    have := Real.add_one_le_exp (Real.log β * (c / 2 * R))
    nlinarith
  have hR' : R ≤ 2 / (c * Real.log β) * β ^ (c / 2 * R) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  have hsplit : β ^ (-(c * R)) = β ^ (-(c / 2 * R)) * β ^ (-(c / 2 * R)) := by
    rw [← Real.rpow_add hβ0]; ring_nf
  have hcancel : β ^ (c / 2 * R) * β ^ (-(c / 2 * R)) = 1 := by
    rw [← Real.rpow_add hβ0]; simp
  calc R * β ^ (-(c * R))
      ≤ (2 / (c * Real.log β) * β ^ (c / 2 * R)) * β ^ (-(c * R)) :=
        mul_le_mul_of_nonneg_right hR' (Real.rpow_nonneg hβ0.le _)
    _ = 2 / (c * Real.log β) * (β ^ (c / 2 * R) * β ^ (-(c / 2 * R))) *
          β ^ (-(c / 2 * R)) := by rw [hsplit]; ring
    _ = 2 / (c * Real.log β) * β ^ (-(c / 2 * R)) := by rw [hcancel, mul_one]

theorem cfprm_floor_ge_half {X : ℝ} (hX : 2 ≤ X) : X / 2 ≤ (⌊X⌋₊ : ℝ) := by
  have := Nat.lt_floor_add_one X
  linarith

theorem cfprm_rpow_nat {β : ℝ} (hβ : 0 < β) (c : ℝ) (R : ℕ) :
    β ^ (-(c * (R : ℝ))) = (β ^ (-c)) ^ R := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hβ.le]; ring_nf

/-! ### Consecutive levels -/

/-- Consecutive levels: `|C_R(b) − C_{R+1}(b)| ≤ K β^{−cR}` for `R ≥ R₁`. -/
theorem cfprm_step {β : ℝ} (hβ : 1 < β) {f : ℕ → ℂ} {P : Polynomial ℚ} {M₀ N : ℕ}
    (hL : CFPrmLevelEstimate β f P M₀ N) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∃ R₁ : ℕ, ∀ R : ℕ, R₁ ≤ R → ∀ b : ℕ,
      ‖cfprmCR f P M₀ N R b - cfprmCR f P M₀ N (R + 1) b‖ ≤ K * β ^ (-(c * (R : ℝ))) := by
  obtain ⟨ε₁, c₂, η, K, hε₁, hc₂, hη, R₀, hL⟩ := hL
  have hβ0 : 0 < β := by linarith
  have hlog : 0 < Real.log β := Real.log_pos hβ
  set K' := max K 0 with hK'
  set A := Real.log 2 + 2 * Real.log β / ε₁ with hA
  have hA0 : 0 ≤ A := by
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  set c := min (c₂ / 2) (η / ε₁) with hc
  have hcpos : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨c, 4 * K' * (A * (2 / (c₂ * Real.log β)) + 1), hcpos, by positivity,
    max (max R₀ 1) ⌈ε₁ * Real.logb β 2⌉₊, ?_⟩
  intro R hR b
  have hR0 : R₀ ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR
  have hR1 : 1 ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR
  have hR2 : ε₁ * Real.logb β 2 ≤ R := by
    have := le_trans (le_max_right _ _) hR
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
  set X : ℝ := β ^ (((R : ℝ) + 1) / ε₁) with hXdef
  have hlogbX : Real.logb β X = ((R : ℝ) + 1) / ε₁ := Real.logb_rpow hβ0 hβ.ne'
  have hX2 : 2 ≤ X := by
    have h2 : Real.logb β 2 ≤ ((R : ℝ) + 1) / ε₁ := by
      rw [le_div_iff₀ hε₁]; nlinarith
    calc (2 : ℝ) = β ^ Real.logb β 2 := (Real.rpow_logb hβ0 hβ.ne' (by norm_num)).symm
      _ ≤ X := cfprm_rpow_le_rpow hβ h2
  have hXpos : 0 < X := by linarith
  have hεX : ∀ R' : ℕ, R' ≤ R + 1 → (R' : ℝ) ≤ ε₁ * Real.logb β X := by
    intro R' hR'
    rw [hlogbX, mul_div_cancel₀ _ hε₁.ne']
    exact_mod_cast hR'
  set n := ⌊X⌋₊ with hn
  have hcard : ((Finset.Icc 1 n).card : ℂ) = (n : ℂ) := by simp
  have hn2 : X / 2 ≤ (n : ℝ) := cfprm_floor_ge_half hX2
  have hnpos : (0 : ℝ) < n := by linarith
  have h1 := hL X hX2 R hR0 (hεX R (by omega)) b 1 n le_rfl (Nat.floor_le hXpos.le)
  have h2 := hL X hX2 (R + 1) (by omega) (hεX (R + 1) le_rfl) b 1 n le_rfl
    (Nat.floor_le hXpos.le)
  rw [hcard] at h1 h2
  -- the two bounds
  have hβR : β ^ (-(c₂ * ((R + 1 : ℕ) : ℝ))) ≤ β ^ (-(c₂ * (R : ℝ))) :=
    cfprm_rpow_le_rpow hβ (by push_cast; nlinarith)
  have hE : 0 ≤ X * Real.log (2 * X) * β ^ (-(c₂ * (R : ℝ))) + X ^ (1 - η) := by
    have : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
    positivity
  have hK1 : K * (X * Real.log (2 * X) * β ^ (-(c₂ * (R : ℝ))) + X ^ (1 - η)) ≤
      K' * (X * Real.log (2 * X) * β ^ (-(c₂ * (R : ℝ))) + X ^ (1 - η)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hE
  have hK2 : K * (X * Real.log (2 * X) * β ^ (-(c₂ * ((R + 1 : ℕ) : ℝ))) + X ^ (1 - η)) ≤
      K' * (X * Real.log (2 * X) * β ^ (-(c₂ * (R : ℝ))) + X ^ (1 - η)) := by
    have hlog2 : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
    refine le_trans (mul_le_mul_of_nonneg_right (le_max_left K 0) ?_) ?_
    · positivity
    · refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
      gcongr
  have hdiff : ‖(n : ℂ) * (cfprmCR f P M₀ N R b - cfprmCR f P M₀ N (R + 1) b)‖ ≤
      2 * K' * (X * Real.log (2 * X) * β ^ (-(c₂ * (R : ℝ))) + X ^ (1 - η)) := by
    have e : (n : ℂ) * (cfprmCR f P M₀ N R b - cfprmCR f P M₀ N (R + 1) b) =
        (cfprmSum f P b 1 n - (n : ℂ) * cfprmCR f P M₀ N (R + 1) b) -
          (cfprmSum f P b 1 n - (n : ℂ) * cfprmCR f P M₀ N R b) := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    linarith
  rw [norm_mul, Complex.norm_natCast] at hdiff
  -- divide by `n ≥ X/2`
  have hD : ‖cfprmCR f P M₀ N R b - cfprmCR f P M₀ N (R + 1) b‖ ≤
      4 * K' * (Real.log (2 * X) * β ^ (-(c₂ * (R : ℝ))) + X ^ (-η)) := by
    have hXη : X ^ (1 - η) = X * X ^ (-η) := by
      rw [sub_eq_add_neg, Real.rpow_add hXpos, Real.rpow_one]
    rw [hXη] at hdiff
    have hK'0 : 0 ≤ K' := le_max_right _ _
    have hpos : 0 ≤ Real.log (2 * X) * β ^ (-(c₂ * (R : ℝ))) + X ^ (-η) := by
      have : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
      positivity
    have key : (X / 2) * ‖cfprmCR f P M₀ N R b - cfprmCR f P M₀ N (R + 1) b‖ ≤
        X * (2 * K' * (Real.log (2 * X) * β ^ (-(c₂ * (R : ℝ))) + X ^ (-η))) := by
      calc (X / 2) * ‖_‖ ≤ (n : ℝ) * ‖cfprmCR f P M₀ N R b - cfprmCR f P M₀ N (R + 1) b‖ :=
            mul_le_mul_of_nonneg_right hn2 (norm_nonneg _)
        _ ≤ _ := by linarith
    have hX2' : 0 < X / 2 := by linarith
    have := (le_div_iff₀' hX2').2 key
    calc _ ≤ X * (2 * K' * (Real.log (2 * X) * β ^ (-(c₂ * (R : ℝ))) + X ^ (-η))) / (X / 2) :=
          this
      _ = 4 * K' * (Real.log (2 * X) * β ^ (-(c₂ * (R : ℝ))) + X ^ (-η)) := by
          field_simp; ring
  -- the logarithm and the power of `X`
  have hlogX : Real.log (2 * X) ≤ A * R := by
    rw [Real.log_mul (by norm_num) hXpos.ne', hXdef, Real.log_rpow hβ0]
    have hR1' : (1 : ℝ) ≤ R := by exact_mod_cast hR1
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have : ((R : ℝ) + 1) / ε₁ * Real.log β ≤ 2 * Real.log β / ε₁ * R := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hε₁]
      nlinarith
    rw [hA]; nlinarith
  have hXη : X ^ (-η) ≤ β ^ (-(c * (R : ℝ))) := by
    rw [hXdef, ← Real.rpow_mul hβ0.le]
    apply cfprm_rpow_le_rpow hβ
    have hcle : c ≤ η / ε₁ := min_le_right _ _
    have : c * R ≤ η / ε₁ * (R + 1) := by
      have : (0 : ℝ) ≤ R := Nat.cast_nonneg R
      nlinarith
    have e : ((R : ℝ) + 1) / ε₁ * -η = -(η / ε₁ * (R + 1)) := by ring
    rw [e]; linarith
  have hlogβ : Real.log (2 * X) * β ^ (-(c₂ * (R : ℝ))) ≤
      A * (2 / (c₂ * Real.log β)) * β ^ (-(c * (R : ℝ))) := by
    have hRβ := cfprm_mul_rpow_le hβ hc₂ (R : ℝ)
    have hmono : β ^ (-(c₂ / 2 * (R : ℝ))) ≤ β ^ (-(c * (R : ℝ))) :=
      cfprm_rpow_le_rpow hβ (by
        have : c ≤ c₂ / 2 := min_le_left _ _
        have : (0 : ℝ) ≤ R := Nat.cast_nonneg R
        nlinarith)
    calc Real.log (2 * X) * β ^ (-(c₂ * (R : ℝ))) ≤ A * R * β ^ (-(c₂ * (R : ℝ))) :=
          mul_le_mul_of_nonneg_right hlogX (Real.rpow_nonneg hβ0.le _)
      _ = A * (R * β ^ (-(c₂ * (R : ℝ)))) := by ring
      _ ≤ A * (2 / (c₂ * Real.log β) * β ^ (-(c₂ / 2 * (R : ℝ)))) :=
          mul_le_mul_of_nonneg_left hRβ hA0
      _ ≤ A * (2 / (c₂ * Real.log β) * β ^ (-(c * (R : ℝ)))) := by
          gcongr
      _ = _ := by ring
  have hK'0 : 0 ≤ K' := le_max_right _ _
  calc _ ≤ 4 * K' * (Real.log (2 * X) * β ^ (-(c₂ * (R : ℝ))) + X ^ (-η)) := hD
    _ ≤ 4 * K' * (A * (2 / (c₂ * Real.log β)) * β ^ (-(c * (R : ℝ))) +
          β ^ (-(c * (R : ℝ)))) := by gcongr
    _ = _ := by ring

/-! ### The limit `C(b)` -/

/-- Paper, proof of c:finite-state-primes: `C_R` is uniformly Cauchy; its limit `C(b)`
satisfies `|C_R(b) − C(b)| ≤ K β^{−cR}` for `R ≥ R₁`, and `|C(b)| ≤ 1`. -/
theorem cfprm_limit {β : ℝ} (hβ : 1 < β) {f : ℕ → ℂ} (hf : ∀ v, ‖f v‖ ≤ 1)
    (hmeans : ∀ M : ℕ, 1 ≤ M → ∀ r : ZMod M, HasProgressionMean f M r) {P : Polynomial ℚ}
    {M₀ N : ℕ} (hM₀ : 1 ≤ M₀) (hN : 1 ≤ N) (hL : CFPrmLevelEstimate β f P M₀ N) :
    ∃ C : ℕ → ℂ, (∀ b, ‖C b‖ ≤ 1) ∧ ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∃ R₁ : ℕ,
      ∀ R : ℕ, R₁ ≤ R → ∀ b : ℕ, ‖cfprmCR f P M₀ N R b - C b‖ ≤ K * β ^ (-(c * (R : ℝ))) := by
  obtain ⟨c, K, hc, hK, R₁, hstep⟩ := cfprm_step hβ hL
  have hβ0 : 0 < β := by linarith
  set r := β ^ (-c) with hr
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hβ (by linarith)
  have hr0 : 0 ≤ r := Real.rpow_nonneg hβ0.le _
  set u : ℕ → ℕ → ℂ := fun b n => cfprmCR f P M₀ N (R₁ + n) b with hu
  have hgeo : ∀ b n, dist (u b n) (u b (n + 1)) ≤ (K * r ^ R₁) * r ^ n := by
    intro b n
    rw [dist_eq_norm]
    have := hstep (R₁ + n) (by omega) b
    rw [cfprm_rpow_nat hβ0, pow_add] at this
    simpa [hu, mul_assoc, Nat.add_assoc] using this
  have hcauchy : ∀ b, CauchySeq (u b) := fun b => cauchySeq_of_le_geometric r _ hr1 (hgeo b)
  choose C hC using fun b => cauchySeq_tendsto_of_complete (hcauchy b)
  have hbound : ∀ R : ℕ, R₁ ≤ R → ∀ b : ℕ,
      ‖cfprmCR f P M₀ N R b - C b‖ ≤ K / (1 - r) * β ^ (-(c * (R : ℝ))) := by
    intro R hR b
    have := dist_le_of_le_geometric_of_tendsto r _ hr1 (hgeo b) (hC b) (R - R₁)
    rw [dist_eq_norm] at this
    have hRR : R₁ + (R - R₁) = R := by omega
    simp only [hu, hRR] at this
    rw [cfprm_rpow_nat hβ0]
    calc _ ≤ K * r ^ R₁ * r ^ (R - R₁) / (1 - r) := this
      _ = K / (1 - r) * r ^ R := by
          rw [mul_assoc, ← pow_add, hRR]; ring
  refine ⟨C, fun b => ?_, c, K / (1 - r), hc, div_nonneg hK (by linarith), R₁, hbound⟩
  exact le_of_tendsto' (hC b).norm fun n => cfprm_CR_norm_le hf hmeans P hM₀ hN _ _

/-- The uniform convergence `C_R → C`. -/
theorem cfprm_tendstoUniformly {β : ℝ} (hβ : 1 < β) {F : ℕ → ℕ → ℂ} {C : ℕ → ℂ} {c K : ℝ}
    (hc : 0 < c) {R₁ : ℕ} (h : ∀ R : ℕ, R₁ ≤ R → ∀ b : ℕ, ‖F R b - C b‖ ≤ K * β ^ (-(c * (R : ℝ)))) :
    TendstoUniformly F C atTop := by
  have hβ0 : 0 < β := by linarith
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hr1 : β ^ (-c) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hβ (by linarith)
  have hr0 : 0 ≤ β ^ (-c) := Real.rpow_nonneg hβ0.le _
  have ht : Tendsto (fun R : ℕ => K * (β ^ (-c)) ^ R) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul K
  have hev := (ht.eventually (gt_mem_nhds hε))
  rw [eventually_atTop] at hev ⊢
  obtain ⟨R₂, hR₂⟩ := hev
  refine ⟨max R₁ R₂, fun R hR b => ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  calc ‖F R b - C b‖ ≤ K * β ^ (-(c * (R : ℝ))) := h R (le_trans (le_max_left _ _) hR) b
    _ = K * (β ^ (-c)) ^ R := by rw [cfprm_rpow_nat hβ0]
    _ < ε := hR₂ R (le_trans (le_max_right _ _) hR)

/-- In a unit base the reduced-class average does not depend on `R`. -/
theorem cfprm_unit_const (f : ℕ → ℂ) (P : Polynomial ℚ) (M₀ R b : ℕ) :
    cfprmCR f P M₀ 1 R b = cfprmCR f P M₀ 1 0 b := by
  have h : cfprmM M₀ 1 R = cfprmM M₀ 1 0 := by simp [cfprmM]
  let G : ℕ → ℂ := fun M => ((Nat.totient (P.natDegree.factorial * M) : ℕ) : ℂ)⁻¹ *
    ∑ u ∈ (Finset.range (P.natDegree.factorial * M)).filter
      (fun u => Nat.Coprime u (P.natDegree.factorial * M)),
      cfprmMean f M ((intEval P u + b : ℤ) : ZMod M)
  change G (cfprmM M₀ 1 R) = G (cfprmM M₀ 1 0)
  rw [h]

/-- In a unit base the finite reduced-class average already equals the limit. -/
theorem cfprm_unit_eq {f : ℕ → ℂ} {P : Polynomial ℚ} {M₀ : ℕ} {C : ℕ → ℂ}
    (hC : TendstoUniformly (fun R b => cfprmCR f P M₀ 1 R b) C atTop) (R b : ℕ) :
    cfprmCR f P M₀ 1 R b = C b := by
  have h := hC.tendsto_at b
  simp only [cfprm_unit_const f P M₀ _ b] at h
  rw [cfprm_unit_const f P M₀ R b]
  exact tendsto_nhds_unique tendsto_const_nhds h

end GelfondSarnak.PisotNumeration
