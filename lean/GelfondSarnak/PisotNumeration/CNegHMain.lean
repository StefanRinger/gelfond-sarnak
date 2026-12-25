import GelfondSarnak.PisotNumeration.CNegHScale
import GelfondSarnak.Pisot.ParamCount

/-!
# Case (B): part 2 of `c:pisot-separation` from `c:small-coefficients`

Paper, Appendix `pisot.tex`, Lemma `c:pisot-separation` (2) in case (B) of Master
Theorem C (i): the mixed rows `k w_{-j} + ℓ w_{R_*}` of the negative discarded windows are
nonzero for small `ε` and large `N` (`CNegSepTwoStatement`), given Lemma
`c:small-coefficients` (`CSmallCoefficientsSum`). This is `cnegSepTwo_holds :
CNegSepTwoFromSmallCoefficients`.

If the row vanishes, `β^j ξ(k) + β^{-R_*} ξ(ℓ) ∈ ℚ` (`cnegT_mixed_row_eq_zero_iff`).

* `d ≥ 3` (`cnegH_sepTwo_three`): comparing two nonphysical embeddings,
  `c:small-coefficients` (`cnegH_core_three`) gives
  `e^{-δ R_*} |ξ(ℓ)^{σ₂}| ρ^{-R_*} ≤ 2 Q^{2η_*}`, with `δ = ν log β/2`,
  `|ξ(ℓ)^{σ₂}| ≥ c Q^{-(d−1)η_*}` and `β^{R_*} ≥ N^{1/5}`: impossible for large `N`.
* `d = 2`, `N_β > 1` (`cnegH_sepTwo_two`): comparing the physical and the nonphysical
  embedding (`cnegH_core_two`, `H = R_* + j`, `δ = ν log β/4`) and using the larger of the
  two terms (`β'^{-R_*}` if `j ≤ R_*`, `β^j` otherwise) gives the same contradiction.

The window index `r` of the negative window only enters through `j = rW − u_0 ≥ 0`; the
proof works for every `j`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot NumberField

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: c:pisot-separation (2), case (B), `d ≥ 3`. -/
theorem cnegH_sepTwo_three (hS : CSmallCoefficientsSum) (hP : IsPisot β) (hd3 : 3 ≤ dimP β) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → CNegSepTwoAtScale β ε N := by
  have hβ1 : 1 < β := hP.2.1
  have hβ0 : β ≠ 0 := by linarith
  have hd : 2 ≤ dimP β := by omega
  obtain ⟨L, hL, hLint⟩ := csep_xi_integral (β := β)
  obtain ⟨σ₂, σ₃, h2, h3, η, H₀, hη, core⟩ := cnegH_core_three hS hP hd3 hL hLint
  obtain ⟨c, C, hc, hC, htd⟩ := calg_trace_dual (β := β)
  have hlb : 0 < Real.log β := Real.log_pos hβ1
  have hν := csep_nu_pos hP hd
  obtain ⟨hηs0, hηs1, hηsd⟩ := cnegH_eta_facts hP hd
  have hlρ := cnegH_log_rho hP hd
  have hC₁1 : (1 : ℝ) ≤ max 1 C := le_max_left _ _
  set X := 2 * Real.log |(L : ℝ)| + Real.log (max 1 C) with hX
  set A := |Real.log 2 - Real.log c| with hA
  set T := max (max (10 * Real.log β * X / η) (5 * Real.log β * H₀))
    (13 * (A + 1) / csampNu β) with hT
  refine ⟨min (1 / 10) (η / (14 * Real.log β)), by positivity, fun ε hε hεε => ?_⟩
  have hε1 : ε ≤ 1 / 10 := hεε.trans (min_le_left _ _)
  have hεη : ε ≤ η / (14 * Real.log β) := hεε.trans (min_le_right _ _)
  obtain ⟨N₀, hN₀⟩ := cnegH_scale hP hε hε1 T
  refine ⟨N₀, fun N hN r _ k hk ℓ hℓ hℓQ hrow => ?_⟩
  obtain ⟨hTN, hRM, hlogR, hlogQ, hQ1⟩ := hN₀ N hN
  obtain ⟨-, -, hkσ⟩ := hk
  set R := csampRstar β ε N with hRdef
  set Q := csampQ β ε N with hQdef
  set j := r * csampW β ε N - csampU0 β ε N
  obtain ⟨q, hq⟩ := (cnegT_mixed_row_eq_zero_iff hβ0 hRM j k ℓ).1 hrow
  have hQ0 : 0 < Q := by linarith
  have hlQ0 : 0 ≤ Real.log Q := Real.log_nonneg hQ1
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hlN0 : 0 ≤ Real.log N := le_trans (by positivity) ((le_max_right _ _).trans hTN)
  -- the coefficient bound `B = C₁ Q^{7/5}`
  set B := max 1 C * Q ^ (7 / 5 : ℝ) with hB
  have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le hC₁1 (Real.one_le_rpow hQ1 (by norm_num))
  have hbℓ := cnegH_bound_l hQ1 (by linarith) (fun k σ => (htd k σ).1) hℓQ
  have hlogB : Real.log B = Real.log (max 1 C) + 7 / 5 * Real.log Q := by
    rw [hB, Real.log_mul (by positivity) (by positivity), Real.log_rpow hQ0]
  have hηB : 2 * Real.log |(L : ℝ)| + Real.log B ≤ η * R := by
    rw [hlogB, ← add_assoc]
    exact cnegH_height_cond hlb hη hε hεη hlogR hlogQ hlQ0
      ((le_max_left _ _).trans ((le_max_left _ _).trans hTN))
  have hH : H₀ ≤ R := by
    have h5 : 5 * Real.log β * H₀ ≤ Real.log N :=
      (le_max_right _ _).trans ((le_max_left _ _).trans hTN)
    have : 5 * Real.log β * H₀ ≤ 5 * Real.log β * R := by linarith
    exact le_of_mul_le_mul_left this (by positivity)
  have hmain := core R j k ℓ q B hH hℓ hB1 hbℓ hηB hq
  -- upper bound of the right side
  have hZ : ‖σ₃ (gen β) ^ j * σ₃ (calgXi β k) - σ₂ (gen β) ^ j * σ₂ (calgXi β k)‖ ≤
      2 * Q ^ (2 * csampEtaStar β) := by
    have hb : ∀ σ : Emb β, σ ≠ realEmb β →
        ‖σ (gen β) ^ j * σ (calgXi β k)‖ ≤ Q ^ (2 * csampEtaStar β) := fun σ hσ => by
      rw [norm_mul, norm_pow]
      have := pow_le_one₀ (norm_nonneg _) (norm_emb_gen_lt_one hP σ hσ).le (n := j)
      calc _ ≤ 1 * Q ^ (2 * csampEtaStar β) :=
            mul_le_mul this (hkσ σ hσ) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    calc _ ≤ ‖σ₃ (gen β) ^ j * σ₃ (calgXi β k)‖ + ‖σ₂ (gen β) ^ j * σ₂ (calgXi β k)‖ :=
          norm_sub_le _ _
      _ ≤ _ := by linarith [hb σ₃ h3, hb σ₂ h2]
  -- logarithms
  have hx : 0 < ‖σ₂ (calgXi β ℓ)‖ := norm_pos_iff.2 ((map_ne_zero _).2 (calgXi_ne_zero hℓ))
  have hg : 0 < ‖σ₂ (gen β)‖ :=
    norm_pos_iff.2 ((map_ne_zero _).2 (cnegH_gen_ne_zero hβ0))
  have hlx := cnegH_log_xi_low hc (fun k σ hk => (htd k σ).2 hk) hQ1 hℓ hℓQ σ₂
  have hlg : csampNu β * Real.log β ≤ Real.log (‖σ₂ (gen β)‖⁻¹) := by
    rw [Real.log_inv]
    have := Real.log_le_log hg (csep_le_rho h2)
    linarith
  have hL1 := Real.log_le_log (by positivity) (hmain.trans hZ)
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
    Real.log_mul hx.ne' (by positivity), Real.log_pow, Real.log_mul (by norm_num) (by positivity),
    Real.log_rpow hQ0] at hL1
  -- the final comparison
  have f1 : (R : ℝ) * (csampNu β * Real.log β) ≤ R * Real.log (‖σ₂ (gen β)‖⁻¹) :=
    mul_le_mul_of_nonneg_left hlg hR0
  have f2 : ((dimP β - 1 : ℕ) : ℝ) * (csampEtaStar β * Real.log Q) +
      2 * csampEtaStar β * Real.log Q ≤ csampNu β / 50 * Real.log Q := by
    have e : ((dimP β - 1 : ℕ) : ℝ) * (csampEtaStar β * Real.log Q) +
        2 * csampEtaStar β * Real.log Q =
        ((dimP β : ℝ) + 1) * csampEtaStar β * Real.log Q := by
      rw [Nat.cast_sub (by omega : 1 ≤ dimP β), Nat.cast_one]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hηsd hlQ0
  have hlQ10 : Real.log Q ≤ Real.log N / 10 := hlogQ.trans (by nlinarith)
  have f3 : csampNu β / 50 * Real.log Q ≤ csampNu β / 50 * (Real.log N / 10) :=
    mul_le_mul_of_nonneg_left hlQ10 (by positivity)
  have f4 : csampNu β * Real.log N ≤ 5 * ((R : ℝ) * Real.log β) * csampNu β := by
    rw [mul_comm (csampNu β)]; exact mul_le_mul_of_nonneg_right hlogR hν.le
  have f5 : 13 * (A + 1) ≤ csampNu β * Real.log N := by
    have := (le_max_right _ _).trans hTN
    rwa [div_le_iff₀ hν, mul_comm (Real.log N)] at this
  have f6 : Real.log 2 - Real.log c ≤ A := le_abs_self _
  have f7 : 0 ≤ A := abs_nonneg _
  linarith

/-- Paper: c:pisot-separation (2), case (B), `d = 2`, `N_β > 1`. -/
theorem cnegH_sepTwo_two (hS : CSmallCoefficientsSum) (hP : IsPisot β) (hd2 : dimP β = 2)
    (hN : 1 < calgNβ β) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → CNegSepTwoAtScale β ε N := by
  have hβ1 : 1 < β := hP.2.1
  have hβ0 : β ≠ 0 := by linarith
  have hd : 2 ≤ dimP β := by omega
  obtain ⟨L, hL, hLint⟩ := csep_xi_integral (β := β)
  obtain ⟨σ', hσ', η, H₀, hη, core⟩ := cnegH_core_two hS hP hd2 hN hL hLint
  obtain ⟨c, C, hc, hC, htd⟩ := calg_trace_dual (β := β)
  have hlb : 0 < Real.log β := Real.log_pos hβ1
  have hν := csep_nu_pos hP hd
  have hν1 := csep_nu_le_one hP hd
  obtain ⟨hηs0, hηs1, -⟩ := cnegH_eta_facts hP hd
  have hlρ := cnegH_log_rho hP hd
  have hC₁1 : (1 : ℝ) ≤ max 1 C := le_max_left _ _
  have hLpos : (0 : ℝ) < |(L : ℝ)| := abs_pos.2 (by exact_mod_cast hL)
  set X := 2 * Real.log |(L : ℝ)| + Real.log (max 1 C) with hX
  set m := min (Real.log c) (-(2 * Real.log |(L : ℝ)|)) with hm
  set A := |Real.log (max 1 C + 1) - m| with hA
  set T := max (max (10 * Real.log β * X / η) (5 * Real.log β * H₀))
    (20 * (A + 1) / csampNu β) with hT
  refine ⟨min (1 / 10) (min (η / (14 * Real.log β)) (csampNu β / 40)), by positivity,
    fun ε hε hεε => ?_⟩
  have hε1 : ε ≤ 1 / 10 := hεε.trans (min_le_left _ _)
  have hεη : ε ≤ η / (14 * Real.log β) := hεε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεν : ε ≤ csampNu β / 40 := hεε.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨N₀, hN₀⟩ := cnegH_scale hP hε hε1 T
  refine ⟨N₀, fun N hN r _ k hk ℓ hℓ hℓQ hrow => ?_⟩
  obtain ⟨hTN, hRM, hlogR, hlogQ, hQ1⟩ := hN₀ N hN
  obtain ⟨hk0, hkphys, hkσ⟩ := hk
  set R := csampRstar β ε N with hRdef
  set Q := csampQ β ε N with hQdef
  set j := r * csampW β ε N - csampU0 β ε N
  obtain ⟨q, hq⟩ := (cnegT_mixed_row_eq_zero_iff hβ0 hRM j k ℓ).1 hrow
  have hQ0 : 0 < Q := by linarith
  have hlQ0 : 0 ≤ Real.log Q := Real.log_nonneg hQ1
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hlN0 : 0 ≤ Real.log N := le_trans (by positivity) ((le_max_right _ _).trans hTN)
  have hQ75 : Q ^ (2 * csampEtaStar β) ≤ Q ^ (7 / 5 : ℝ) := csep_rpow_mono hQ1 (by linarith)
  -- all conjugates of `ξ(k)` are at most `Q^{7/5}`
  have hkall : ∀ ψ : Emb β, ‖ψ (calgXi β k)‖ ≤ Q ^ (7 / 5 : ℝ) := fun ψ => by
    by_cases hψ : ψ = realEmb β
    · subst hψ
      rw [realEmb_apply, Complex.norm_real, Real.norm_eq_abs]; exact hkphys
    · exact (hkσ ψ hψ).trans hQ75
  set B := max 1 C * Q ^ (7 / 5 : ℝ) with hB
  have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le hC₁1 (Real.one_le_rpow hQ1 (by norm_num))
  have hbℓ := cnegH_bound_l hQ1 (by linarith) (fun k σ => (htd k σ).1) hℓQ
  have hbk : ∀ ψ : Emb β, ‖ψ (calgXi β k)‖ ≤ B := fun ψ =>
    (hkall ψ).trans (le_mul_of_one_le_left (by positivity) hC₁1)
  have hlogB : Real.log B = Real.log (max 1 C) + 7 / 5 * Real.log Q := by
    rw [hB, Real.log_mul (by positivity) (by positivity), Real.log_rpow hQ0]
  have hηB : 2 * Real.log |(L : ℝ)| + Real.log B ≤ η * R := by
    rw [hlogB, ← add_assoc]
    exact cnegH_height_cond hlb hη hε hεη hlogR hlogQ hlQ0
      ((le_max_left _ _).trans ((le_max_left _ _).trans hTN))
  have hH : H₀ ≤ R := by
    have h5 : 5 * Real.log β * H₀ ≤ Real.log N :=
      (le_max_right _ _).trans ((le_max_left _ _).trans hTN)
    have : 5 * Real.log β * H₀ ≤ 5 * Real.log β * R := by linarith
    exact le_of_mul_le_mul_left this (by positivity)
  obtain ⟨m1, m2⟩ := core R j k ℓ q B hH hk0 hℓ hB1 hbℓ hbk hηB hq
  have hZ := cnegH_two_Z hP hσ' hQ1 hηs0.le (fun k σ => (htd k σ).1) R j hℓQ hkσ
  -- the uniform inequality from both cases
  have hcase : m - 7 / 5 * Real.log Q + csampNu β * Real.log β / 2 * R ≤
      Real.log (max 1 C + 1) + 2 * csampEtaStar β * Real.log Q := by
    rcases le_total j R with hjR | hRj
    · have := cnegH_two_case_le hP hd2 hσ' hc (fun k σ hk => (htd k σ).2 hk) hQ1 hjR hℓ hℓQ
        hZ m1
      have : m ≤ Real.log c := min_le_left _ _
      linarith
    · have := cnegH_two_case_ge hP hd2 hL hLint hQ1 hRj hk0 hkall hZ m2
      have : m ≤ -(2 * Real.log |(L : ℝ)|) := min_le_right _ _
      linarith
  -- the final comparison
  have hlQ2 : Real.log Q ≤ csampNu β / 40 * Real.log N :=
    hlogQ.trans (mul_le_mul_of_nonneg_right hεν hlN0)
  have f4 : csampNu β * Real.log N ≤ 5 * ((R : ℝ) * Real.log β) * csampNu β := by
    rw [mul_comm (csampNu β)]; exact mul_le_mul_of_nonneg_right hlogR hν.le
  have f5 : 20 * (A + 1) ≤ csampNu β * Real.log N := by
    have := (le_max_right _ _).trans hTN
    rwa [div_le_iff₀ hν, mul_comm (Real.log N)] at this
  have f6 : Real.log (max 1 C + 1) - m ≤ A := le_abs_self _
  have f7 : 0 ≤ A := abs_nonneg _
  have f8 : 2 * csampEtaStar β * Real.log Q ≤ 1 / 100 * Real.log Q :=
    mul_le_mul_of_nonneg_right (by linarith) hlQ0
  linarith

/-- Paper: c:pisot-separation, part 2, in case (B) of Theorem `c:pisot-character`
(Theorem C (i)): Lemma `c:small-coefficients` implies that the mixed rows
`k w_{-j} + ℓ w_{R_*}` of the negative discarded windows are nonzero for small `ε` and large
`N`, for every nonintegral Pisot number with `d ≥ 3` or `N_β > 1`. -/
theorem cnegSepTwo_holds : CNegSepTwoFromSmallCoefficients := by
  intro hS β _ hP hnI hB
  have hd := two_le_dimP hnI
  rcases hB with h3 | hN
  · exact cnegH_sepTwo_three hS hP h3
  · by_cases h3 : 3 ≤ dimP β
    · exact cnegH_sepTwo_three hS hP h3
    · exact cnegH_sepTwo_two hS hP (by omega) hN

end GelfondSarnak.PisotNumeration
