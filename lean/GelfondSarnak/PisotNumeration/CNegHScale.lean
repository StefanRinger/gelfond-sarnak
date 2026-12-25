import GelfondSarnak.PisotNumeration.CNegHSep

/-!
# Case (B), part 2 of `c:pisot-separation`: size estimates at the scale `(ε, N)`

Paper, proof of `c:pisot-separation` (2) in case (B). This file collects the estimates at
the scale `(ε, N)` used to turn the two applications of `c:small-coefficients`
(`cnegH_core_three`, `cnegH_core_two`) into the nonvanishing of the mixed rows:

* `cnegH_scale`: for large `N`, `log N ≥ T`, `R_* ≤ M₀`, `log N ≤ 5 R_* log β`,
  `log Q ≤ ε log N` and `Q ≥ 1`;
* `cnegH_eta_facts`: `0 < η_* ≤ 1/200` and `(d + 1) η_* ≤ ν/50`;
* `cnegH_log_rho`: `log ρ = −ν log β`;
* `cnegH_log_xi_low`: `log c − (d−1) η_* log Q ≤ log |ξ(ℓ)^σ|` for `0 < |ℓ| ≤ Q^{η_*}`;
* `cnegH_height_cond`: the coefficient heights are at most `η R_*` once `ε ≤ η/(14 log β)`;
* `cnegH_bound_l`: `|ξ(ℓ)^σ| ≤ C₁ Q^{7/5}` for `|ℓ| ≤ Q^{η_*}`;
* `d = 2`: the bound `cnegH_two_Z` of the right side and the two comparisons
  `cnegH_two_case_le` (`j ≤ R`, through `|ξ(ℓ)'| ≥ c/|ℓ|` and `|β'| ≤ ρ`) and
  `cnegH_two_case_ge` (`R ≤ j`, through `|ξ(k)| ≥ 1/(L² Q^{7/5})` from the norm, and `β^j`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot NumberField

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The scale facts used in part 2 of `c:pisot-separation`, case (B). -/
theorem cnegH_scale (hP : IsPisot β) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 10) (T : ℝ) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → T ≤ Real.log N ∧ csampRstar β ε N ≤ csampM0 β ε N ∧
      Real.log N ≤ 5 * ((csampRstar β ε N : ℝ) * Real.log β) ∧
      Real.log (csampQ β ε N) ≤ ε * Real.log N ∧ 1 ≤ csampQ β ε N := by
  obtain ⟨N₁, hN₁, h⟩ := csmp3_pow_facts hP hε 1
  refine ⟨max N₁ (Real.exp T), fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans hN₁ (le_trans (le_max_left _ _) hN)
  have hN0 : 0 < N := by linarith
  obtain ⟨-, -, hHW, hR1, hR2, hQ1, hQN, -⟩ := h N (le_trans (le_max_left _ _) hN)
  have hβ1 := hP.2.1
  have hβ0 : 0 < β := by linarith
  refine ⟨?_, ?_, ?_, ?_, hQ1.le⟩
  · have := Real.log_le_log (Real.exp_pos T) (le_trans (le_max_right _ _) hN)
    rwa [Real.log_exp] at this
  · have h1 : N ^ (1 / 5 + 2 * ε) ≤ N := by
      calc N ^ (1 / 5 + 2 * ε) ≤ N ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        _ = N := Real.rpow_one N
    have h2 : β ^ (csampH β ε N * csampW β ε N) ≤ β ^ csampM0 β ε N :=
      pow_le_pow_right₀ hβ1.le (by unfold csampM0; exact Nat.mul_le_mul_right _ (by omega))
    exact (pow_le_pow_iff_right₀ hβ1).1 (hR2.trans (h1.trans (hHW.trans h2)))
  · have := Real.log_le_log (by positivity) hR1
    rw [Real.log_rpow hN0, Real.log_pow] at this
    linarith
  · have := Real.log_le_log (by linarith) hQN
    rwa [Real.log_rpow hN0] at this

theorem cnegH_eta_facts (hP : IsPisot β) (hd : 2 ≤ dimP β) :
    0 < csampEtaStar β ∧ csampEtaStar β ≤ 1 / 200 ∧
      ((dimP β : ℝ) + 1) * csampEtaStar β ≤ csampNu β / 50 := by
  have hν := csep_nu_pos hP hd
  have hν1 := csep_nu_le_one hP hd
  have hd' : (2 : ℝ) ≤ dimP β := by exact_mod_cast hd
  have hdp : (0 : ℝ) < 100 * dimP β := by positivity
  unfold csampEtaStar
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ hdp]; nlinarith
  · rw [← mul_div_assoc, div_le_div_iff₀ hdp (by norm_num)]; nlinarith

theorem cnegH_log_rho (hP : IsPisot β) (hd : 2 ≤ dimP β) :
    Real.log (csampRho β) = -(csampNu β * Real.log β) := by
  have h := csep_rpow_nu hP hd
  have hβ0 : 0 < β := by linarith [hP.2.1]
  have hρ := csep_rho_pos hP hd
  have := congrArg Real.log h
  rw [Real.log_rpow hβ0, one_div, Real.log_inv] at this
  linarith

/-- `log c − (d − 1) η_* log Q ≤ log |ξ(ℓ)^σ|` for `0 < |ℓ| ≤ Q^{η_*}`. -/
theorem cnegH_log_xi_low {c : ℝ} (hc : 0 < c)
    (htd : ∀ (k : Fin (dimP β) → ℤ) (σ : Emb β),
      k ≠ 0 → c ≤ ‖σ (calgXi β k)‖ * ‖k‖ ^ (dimP β - 1))
    {Q e : ℝ} (hQ1 : 1 ≤ Q) {ℓ : Fin (dimP β) → ℤ} (hℓ : ℓ ≠ 0) (hℓQ : (‖ℓ‖ : ℝ) ≤ Q ^ e)
    (σ : Emb β) :
    Real.log c - ((dimP β - 1 : ℕ) : ℝ) * (e * Real.log Q) ≤ Real.log ‖σ (calgXi β ℓ)‖ := by
  have h1 := htd ℓ σ hℓ
  have hl1 : (1 : ℝ) ≤ ‖ℓ‖ := calg_one_le_norm hℓ
  have hx : 0 < ‖σ (calgXi β ℓ)‖ :=
    norm_pos_iff.2 ((map_ne_zero _).2 (calgXi_ne_zero hℓ))
  have h2 := Real.log_le_log hc h1
  rw [Real.log_mul hx.ne' (by positivity), Real.log_pow] at h2
  have h3 : Real.log ‖ℓ‖ ≤ e * Real.log Q := by
    have := Real.log_le_log (by linarith) hℓQ
    rwa [Real.log_rpow (by linarith)] at this
  have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (dimP β - 1))
  linarith

/-- The height condition `2 log |L| + log(C₁ Q^{7/5}) ≤ η R_*` at large scales. -/
theorem cnegH_height_cond {lb η ε lN lQ R X : ℝ} (hlb : 0 < lb) (hη : 0 < η) (hε : 0 < ε)
    (hεη : ε ≤ η / (14 * lb)) (hlogR : lN ≤ 5 * (R * lb)) (hlQ : lQ ≤ ε * lN)
    (hlQ0 : 0 ≤ lQ) (hT : 10 * lb * X / η ≤ lN) :
    X + 7 / 5 * lQ ≤ η * R := by
  have h1 : 10 * lb * X ≤ η * lN := by rwa [div_le_iff₀ hη, mul_comm lN] at hT
  have h2 : ε * (14 * lb) ≤ η := by rwa [le_div_iff₀ (by positivity)] at hεη
  have hlN0 : 0 ≤ lN := by
    by_contra h
    have := mul_neg_of_pos_of_neg hε (not_le.1 h)
    linarith
  have h3 : η * lN ≤ η * (5 * (R * lb)) := mul_le_mul_of_nonneg_left hlogR hη.le
  have h4 : ε * lN ≤ ε * (5 * (R * lb)) := mul_le_mul_of_nonneg_left hlogR hε.le
  have hR0 : 0 ≤ R * lb := by nlinarith
  have h5 : ε * (14 * lb) * R ≤ η * R := by
    have hR : 0 ≤ R := by
      by_contra hneg
      have := mul_neg_of_neg_of_pos (not_le.1 hneg) hlb
      linarith
    exact mul_le_mul_of_nonneg_right h2 hR
  have h6 : 10 * lb * X ≤ 10 * lb * (η * R / 2) := by nlinarith
  have h7 : X ≤ η * R / 2 := le_of_mul_le_mul_left h6 (by positivity)
  nlinarith

/-! ### `d = 2`: the two size comparisons

After `c:small-coefficients` (`cnegH_core_two`) the two terms `ξ(ℓ)' β'^{-R}` and `ξ(k) β^j`
are both bounded by `e^{δ(R+j)} |ξ(ℓ) β^{-R} − ξ(k)' β'^j|`; the larger of them gives the
uniform inequality
`min(log c, −2 log |L|) − (7/5) log Q + (ν log β/2) R ≤ log(C₁ + 1) + 2 η_* log Q`
(`cnegH_two_case_le` for `j ≤ R`, `cnegH_two_case_ge` for `R ≤ j`). -/

/-- `|ξ(ℓ)^σ| ≤ C₁ Q^{7/5}` for `|ℓ| ≤ Q^{η_*}` (`C₁ = max 1 C`). -/
theorem cnegH_bound_l {C Q : ℝ} (hQ1 : 1 ≤ Q) (hηs : csampEtaStar β ≤ 7 / 5)
    (htd : ∀ (k : Fin (dimP β) → ℤ) (σ : Emb β), ‖σ (calgXi β k)‖ ≤ C * ‖k‖)
    {ℓ : Fin (dimP β) → ℤ} (hℓQ : (‖ℓ‖ : ℝ) ≤ Q ^ csampEtaStar β) (ψ : Emb β) :
    ‖ψ (calgXi β ℓ)‖ ≤ max 1 C * Q ^ (7 / 5 : ℝ) :=
  (htd ℓ ψ).trans (mul_le_mul (le_max_right _ _) (hℓQ.trans (csep_rpow_mono hQ1 hηs))
    (norm_nonneg _) (by positivity))

/-- The right side for `d = 2`: `|ξ(ℓ) β^{-R} − ξ(k)' β'^j| ≤ (C₁ + 1) Q^{2η_*}`. -/
theorem cnegH_two_Z (hP : IsPisot β) {σ' : Emb β} (hσ' : σ' ≠ realEmb β) {C Q : ℝ}
    (hQ1 : 1 ≤ Q) (hηs0 : 0 ≤ csampEtaStar β)
    (htd : ∀ (k : Fin (dimP β) → ℤ) (σ : Emb β), ‖σ (calgXi β k)‖ ≤ C * ‖k‖) (R j : ℕ)
    {k ℓ : Fin (dimP β) → ℤ} (hℓQ : (‖ℓ‖ : ℝ) ≤ Q ^ csampEtaStar β)
    (hkσ : ∀ σ : Emb β, σ ≠ realEmb β → ‖σ (calgXi β k)‖ ≤ Q ^ (2 * csampEtaStar β)) :
    ‖realEmb β ((gen β)⁻¹ ^ R * calgXi β ℓ) - σ' (gen β ^ j * calgXi β k)‖ ≤
      (max 1 C + 1) * Q ^ (2 * csampEtaStar β) := by
  have hβ1 : 1 < β := hP.2.1
  have hQe : Q ^ csampEtaStar β ≤ Q ^ (2 * csampEtaStar β) := csep_rpow_mono hQ1 (by linarith)
  have hz1 : ‖realEmb β ((gen β)⁻¹ ^ R * calgXi β ℓ)‖ ≤
      max 1 C * Q ^ (2 * csampEtaStar β) := by
    rw [map_mul, norm_mul, map_pow, map_inv₀, norm_pow, norm_inv, realEmb_apply β (gen β),
      coe_gen, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have h1 : (β⁻¹) ^ R ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hβ1.le)
    have h2 : ‖realEmb β (calgXi β ℓ)‖ ≤ max 1 C * Q ^ (2 * csampEtaStar β) :=
      (htd ℓ _).trans (mul_le_mul (le_max_right _ _) (hℓQ.trans hQe) (norm_nonneg _)
        (by positivity))
    calc (β⁻¹) ^ R * ‖realEmb β (calgXi β ℓ)‖ ≤ 1 * (max 1 C * Q ^ (2 * csampEtaStar β)) :=
          mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hz2 : ‖σ' (gen β ^ j * calgXi β k)‖ ≤ Q ^ (2 * csampEtaStar β) := by
    rw [map_mul, norm_mul, map_pow, norm_pow]
    have := pow_le_one₀ (norm_nonneg _) (norm_emb_gen_lt_one hP σ' hσ').le (n := j)
    calc _ ≤ 1 * Q ^ (2 * csampEtaStar β) :=
          mul_le_mul this (hkσ σ' hσ') (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ _ := by linarith

/-- `d = 2`, `j ≤ R`: the comparison through the nonphysical term `ξ(ℓ)' β'^{-R}`. -/
theorem cnegH_two_case_le (hP : IsPisot β) (hd2 : dimP β = 2) {σ' : Emb β}
    (hσ' : σ' ≠ realEmb β) {c C : ℝ} (hc : 0 < c)
    (htd : ∀ (k : Fin (dimP β) → ℤ) (σ : Emb β),
      k ≠ 0 → c ≤ ‖σ (calgXi β k)‖ * ‖k‖ ^ (dimP β - 1))
    {Q : ℝ} (hQ1 : 1 ≤ Q) {R j : ℕ} (hjR : j ≤ R) {ℓ : Fin (dimP β) → ℤ} (hℓ : ℓ ≠ 0)
    (hℓQ : (‖ℓ‖ : ℝ) ≤ Q ^ csampEtaStar β) {Z : ℝ}
    (hZ : Z ≤ (max 1 C + 1) * Q ^ (2 * csampEtaStar β))
    (m1 : Real.exp (-(csampNu β * Real.log β / 4 * ((R : ℝ) + j))) *
      (‖σ' (calgXi β ℓ)‖ * ‖σ' (gen β)‖⁻¹ ^ R) ≤ Z) :
    Real.log c - 7 / 5 * Real.log Q + csampNu β * Real.log β / 2 * R ≤
      Real.log (max 1 C + 1) + 2 * csampEtaStar β * Real.log Q := by
  have hβ0 : β ≠ 0 := by linarith [hP.2.1]
  have hd : 2 ≤ dimP β := by omega
  have hν := csep_nu_pos hP hd
  have hlb : 0 < Real.log β := Real.log_pos hP.2.1
  obtain ⟨hηs0, hηs1, -⟩ := cnegH_eta_facts hP hd
  have hQ0 : 0 < Q := by linarith
  have hlQ0 : 0 ≤ Real.log Q := Real.log_nonneg hQ1
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hjR' : (j : ℝ) ≤ R := by exact_mod_cast hjR
  have hx : 0 < ‖σ' (calgXi β ℓ)‖ := norm_pos_iff.2 ((map_ne_zero _).2 (calgXi_ne_zero hℓ))
  have hg : 0 < ‖σ' (gen β)‖ :=
    norm_pos_iff.2 ((map_ne_zero _).2 (cnegH_gen_ne_zero hβ0))
  have hlx := cnegH_log_xi_low hc htd hQ1 hℓ hℓQ σ'
  have hd1 : ((dimP β - 1 : ℕ) : ℝ) = 1 := by rw [hd2]; norm_num
  rw [hd1, one_mul] at hlx
  have hlg : csampNu β * Real.log β ≤ Real.log (‖σ' (gen β)‖⁻¹) := by
    rw [Real.log_inv]
    have := Real.log_le_log hg (csep_le_rho hσ')
    linarith [cnegH_log_rho hP hd]
  have hZ0 : 0 < (max 1 C + 1) * Q ^ (2 * csampEtaStar β) := by positivity
  have hL1 := Real.log_le_log (by positivity) (m1.trans hZ)
  rw [Real.log_mul (Real.exp_pos _).ne' (mul_pos hx (pow_pos (inv_pos.2 hg) R)).ne',
    Real.log_exp, Real.log_mul hx.ne' (pow_pos (inv_pos.2 hg) R).ne', Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_rpow hQ0] at hL1
  have f1 : (R : ℝ) * (csampNu β * Real.log β) ≤ R * Real.log (‖σ' (gen β)‖⁻¹) :=
    mul_le_mul_of_nonneg_left hlg hR0
  have f2 : csampNu β * Real.log β * j ≤ csampNu β * Real.log β * R :=
    mul_le_mul_of_nonneg_left hjR' (by positivity)
  have f3 : csampEtaStar β * Real.log Q ≤ 7 / 5 * Real.log Q :=
    mul_le_mul_of_nonneg_right (by linarith) hlQ0
  linarith

/-- `d = 2`, `R ≤ j`: the comparison through the physical term `ξ(k) β^j`. -/
theorem cnegH_two_case_ge (hP : IsPisot β) (hd2 : dimP β = 2) {L : ℤ} (hL : L ≠ 0)
    (hLint : ∀ k : Fin (dimP β) → ℤ, IsIntegral ℤ ((L : Fld β) * calgXi β k)) {C Q : ℝ}
    (hQ1 : 1 ≤ Q) {R j : ℕ} (hRj : R ≤ j) {k : Fin (dimP β) → ℤ} (hk0 : k ≠ 0)
    (hkall : ∀ ψ : Emb β, ‖ψ (calgXi β k)‖ ≤ Q ^ (7 / 5 : ℝ)) {Z : ℝ}
    (hZ : Z ≤ (max 1 C + 1) * Q ^ (2 * csampEtaStar β))
    (m2 : Real.exp (-(csampNu β * Real.log β / 4 * ((R : ℝ) + j))) *
      (‖realEmb β (calgXi β k)‖ * β ^ j) ≤ Z) :
    -(2 * Real.log |(L : ℝ)|) - 7 / 5 * Real.log Q + csampNu β * Real.log β / 2 * R ≤
      Real.log (max 1 C + 1) + 2 * csampEtaStar β * Real.log Q := by
  have hβ1 : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  have hd : 2 ≤ dimP β := by omega
  have hν := csep_nu_pos hP hd
  have hν1 := csep_nu_le_one hP hd
  have hlb : 0 < Real.log β := Real.log_pos hβ1
  have hQ0 : 0 < Q := by linarith
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hRj' : (R : ℝ) ≤ j := by exact_mod_cast hRj
  have hLpos : (0 : ℝ) < |(L : ℝ)| := abs_pos.2 (by exact_mod_cast hL)
  have hxk : 0 < ‖realEmb β (calgXi β k)‖ :=
    norm_pos_iff.2 ((map_ne_zero _).2 (calgXi_ne_zero hk0))
  have hQr : 0 < Q ^ (7 / 5 : ℝ) := by positivity
  -- the lower bound `|ξ(k)| ≥ 1/(L² Q^{7/5})` from the norm
  have hnl := calg_norm_lower (hLint k)
    (mul_ne_zero (by exact_mod_cast hL) (calgXi_ne_zero hk0)) (realEmb β)
    (U := |(L : ℝ)| * Q ^ (7 / 5 : ℝ)) fun τ => by
      rw [map_mul, map_intCast, norm_mul, Complex.norm_intCast]
      exact mul_le_mul_of_nonneg_left (hkall τ) (abs_nonneg _)
  have hd1 : dimP β - 1 = 1 := by omega
  rw [hd1, pow_one, map_mul, map_intCast, norm_mul, Complex.norm_intCast] at hnl
  have hl2 := Real.log_le_log one_pos hnl
  rw [Real.log_one, Real.log_mul (mul_pos hLpos hxk).ne' (mul_pos hLpos hQr).ne',
    Real.log_mul hLpos.ne' hxk.ne', Real.log_mul hLpos.ne' hQr.ne', Real.log_rpow hQ0] at hl2
  have hZ0 : 0 < (max 1 C + 1) * Q ^ (2 * csampEtaStar β) := by positivity
  have hL1 := Real.log_le_log (by positivity) (m2.trans hZ)
  rw [Real.log_mul (Real.exp_pos _).ne' (mul_pos hxk (pow_pos hβ0 j)).ne', Real.log_exp,
    Real.log_mul hxk.ne' (pow_pos hβ0 j).ne', Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_rpow hQ0] at hL1
  have f1 : csampNu β * Real.log β * R ≤ csampNu β * Real.log β * j :=
    mul_le_mul_of_nonneg_left hRj' (by positivity)
  have f2 : csampNu β * (Real.log β * j) ≤ 1 * (Real.log β * j) :=
    mul_le_mul_of_nonneg_right hν1 (by positivity)
  have f3 : Real.log β * R ≤ Real.log β * j := mul_le_mul_of_nonneg_left hRj' hlb.le
  have f4 : csampNu β * (Real.log β * R) ≤ 1 * (Real.log β * R) :=
    mul_le_mul_of_nonneg_right hν1 (by positivity)
  linarith

end GelfondSarnak.PisotNumeration
