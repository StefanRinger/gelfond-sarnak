import GelfondSarnak.PisotNumeration.CXFnwSepOpp
import GelfondSarnak.PisotNumeration.CNegTSep

/-!
# Opposite-side mixed rows, `d = 2`, and the assembled statement

Paper, proof of Lemma `c:negative-window`, "Nonzero lower rows", opposite sides, the case
`d = 2`, `N_β > 1` (`cxfnw_sepOpp_two`): the physical and the nonphysical embedding and
`c:small-coefficients` with `H = b + j` (`cxfnw_core_two`); the larger of `ξ(k)'β'^{-b}` and
`ξ(ℓ)β^j` gives the contradiction.  The case `d ≥ 3` is `cxfnw_sepOpp_three` (`CXFnwSepOpp`).

`cxfnw_sepOpp_holds : CSmallCoefficientsSum → CXFnwSepOppStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot NumberField

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-! ### `d = 2`, `N_β > 1` -/

/-- Paper, c:negative-window, opposite sides, `d = 2`, `N_β > 1`: the application of
c:small-coefficients to the physical and the nonphysical embedding (`δ = ν log β/4`,
`H = R + j`), with the height condition stated at `H = R + j` (`cnegH_core_two` states it
at `R`). -/
theorem cxfnw_core_two (hS : CSmallCoefficientsSum) (hP : IsPisot β) (hd2 : dimP β = 2)
    (hN : 1 < calgNβ β) {L : ℤ} (hL : L ≠ 0)
    (hLint : ∀ k : Fin (dimP β) → ℤ, IsIntegral ℤ ((L : Fld β) * calgXi β k)) :
    ∃ σ' : Emb β, σ' ≠ realEmb β ∧ ∃ η H₀ : ℝ, 0 < η ∧
      ∀ (R j : ℕ) (k ℓ : Fin (dimP β) → ℤ) (q : ℚ) (B : ℝ), H₀ ≤ (R : ℝ) + j → k ≠ 0 →
        ℓ ≠ 0 → 1 ≤ B → (∀ ψ : Emb β, ‖ψ (calgXi β ℓ)‖ ≤ B) →
        (∀ ψ : Emb β, ‖ψ (calgXi β k)‖ ≤ B) →
        2 * Real.log |(L : ℝ)| + Real.log B ≤ η * ((R : ℝ) + j) →
        gen β ^ j * calgXi β k + (gen β)⁻¹ ^ R * calgXi β ℓ = algebraMap ℚ (Fld β) q →
        Real.exp (-(csampNu β * Real.log β / 4 * ((R : ℝ) + j))) *
            (‖σ' (calgXi β ℓ)‖ * ‖σ' (gen β)‖⁻¹ ^ R) ≤
          ‖realEmb β ((gen β)⁻¹ ^ R * calgXi β ℓ) - σ' (gen β ^ j * calgXi β k)‖ ∧
        Real.exp (-(csampNu β * Real.log β / 4 * ((R : ℝ) + j))) *
            (‖realEmb β (calgXi β k)‖ * β ^ j) ≤
          ‖realEmb β ((gen β)⁻¹ ^ R * calgXi β ℓ) - σ' (gen β ^ j * calgXi β k)‖ := by
  have hβ1 : 1 < β := hP.2.1
  have hβ0 : β ≠ 0 := by linarith
  have hd : 2 ≤ dimP β := by omega
  have hlb : 0 < Real.log β := Real.log_pos hβ1
  have hlN : 0 < Real.log (calgNβ β) := Real.log_pos (by exact_mod_cast hN)
  obtain ⟨σ', hσ'⟩ := csep_exists_nonphys (β := β) hd
  have hn : (0 : ℝ) < Module.finrank ℚ (cnegHK β) := by exact_mod_cast Module.finrank_pos
  obtain ⟨η, H₀, hη, hsm⟩ := cnegH_small_two
    (c₀ := Real.log (calgNβ β) / (2 * Module.finrank ℚ (cnegHK β)))
    (C₀ := Real.log β) (δ := csampNu β * Real.log β / 4) hS hβ0 (by positivity) hlb
    (by have := csep_nu_pos hP hd; positivity)
  refine ⟨σ', hσ', η, H₀, hη, fun R j k ℓ q B hH hk hℓ hB hbℓ hbk hηB hq => ?_⟩
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hu : cnegHι σ' ((gen β)⁻¹ ^ R) / cnegHι (realEmb β) (gen β ^ j) =
      (cnegHι (realEmb β) (gen β ^ j) * cnegHι σ' (gen β ^ R))⁻¹ := by
    rw [cnegH_ι_inv_pow, mul_inv, div_eq_mul_inv, mul_comm]
  have hratio : Real.log (calgNβ β) / (2 * Module.finrank ℚ (cnegHK β)) * ((R : ℝ) + j) ≤
      absLogHeight₁ (cnegHι σ' ((gen β)⁻¹ ^ R) / cnegHι (realEmb β) (gen β ^ j)) := by
    rw [hu, cnegH_absLogHeight₁_inv]
    have := cnegH_ratio_low_two hP hd2 hσ' R j
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have key := hsm ((R : ℝ) + j) hH (cnegHι σ' ((gen β)⁻¹ ^ R))
    (cnegHι (realEmb β) (gen β ^ j)) (cnegHι σ' (calgXi β ℓ))
    (cnegHι (realEmb β) (calgXi β (-k)))
    (cnegH_sunit_inv_pow hβ0 σ' R) (cnegH_sunit_pow hβ0 (realEmb β) j)
    ((cnegH_height_inv_pow_le hP σ' R).trans (by nlinarith))
    ((cnegH_height_pow_le hP (realEmb β) j).trans (by nlinarith)) hratio
    (cnegH_ι_ne_zero σ' hℓ) (cnegH_ι_ne_zero _ (neg_ne_zero.2 hk))
    ((cnegH_height_xi_le hL hLint σ' ℓ hB hbℓ).trans hηB)
    ((cnegH_height_xi_neg_le hL hLint (realEmb β) k hB hbk).trans hηB)
  have e0 : cnegHφ β (cnegHι σ' (calgXi β ℓ) * cnegHι σ' ((gen β)⁻¹ ^ R)) =
      σ' ((gen β)⁻¹ ^ R * calgXi β ℓ) := by
    rw [map_mul, cnegHφ_ι, cnegHφ_ι, ← map_mul, mul_comm]
  have e1 : cnegHφ β (cnegHι (realEmb β) (calgXi β (-k)) * cnegHι (realEmb β) (gen β ^ j)) =
      -realEmb β (gen β ^ j * calgXi β k) := by
    rw [map_mul, cnegHφ_ι, cnegHφ_ι, ← map_mul, cnegH_calgXi_neg, mul_comm, mul_neg, map_neg]
  have hsum : cnegHφ β (cnegHι σ' (calgXi β ℓ) * cnegHι σ' ((gen β)⁻¹ ^ R) +
      cnegHι (realEmb β) (calgXi β (-k)) * cnegHι (realEmb β) (gen β ^ j)) =
      realEmb β ((gen β)⁻¹ ^ R * calgXi β ℓ) - σ' (gen β ^ j * calgXi β k) := by
    rw [map_add, e0, e1, cnegH_emb_rel hq σ']
    have h := congrArg (realEmb β) hq
    rw [map_add, AlgHom.commutes] at h
    rw [show (q : ℂ) = algebraMap ℚ ℂ q by simp, ← h]
    ring
  rw [hsum] at key
  refine ⟨?_, ?_⟩
  · have := key.1
    rw [e0, map_mul, map_pow, map_inv₀, norm_mul, norm_pow, norm_inv, mul_comm
      (‖σ' (gen β)‖⁻¹ ^ R)] at this
    exact this
  · have := key.2
    rw [e1, norm_neg, map_mul, map_pow, norm_mul, norm_pow, realEmb_apply β (gen β),
      coe_gen, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
      mul_comm (β ^ j)] at this
    exact this

set_option maxHeartbeats 800000 in
/-- Paper, c:negative-window, opposite sides, `d = 2`, `N_β > 1`. -/
theorem cxfnw_sepOpp_two (hS : CSmallCoefficientsSum) (hP : IsPisot β) (hd2 : dimP β = 2)
    (hN : 1 < calgNβ β) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → CXFnwSepOppAtScale β ε N := by
  have hβ1 : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  have hβne : β ≠ 0 := by linarith
  have hd : 2 ≤ dimP β := by omega
  obtain ⟨L, hL, hLint⟩ := csep_xi_integral (β := β)
  obtain ⟨σ', hσ', η, H₀, hη, core⟩ := cxfnw_core_two hS hP hd2 hN hL hLint
  obtain ⟨c, C, hc, hC, htd⟩ := calg_trace_dual (β := β)
  have hlb : 0 < Real.log β := Real.log_pos hβ1
  have hν := csep_nu_pos hP hd
  have hν1 := csep_nu_le_one hP hd
  obtain ⟨hηs0, hηs1, -⟩ := cnegH_eta_facts hP hd
  have hlρ := cnegH_log_rho hP hd
  have hC₁1 : (1 : ℝ) ≤ max 1 C := le_max_left _ _
  have hLpos : (0 : ℝ) < |(L : ℝ)| := abs_pos.2 (by exact_mod_cast hL)
  set X := 2 * Real.log |(L : ℝ)| + Real.log (max 1 C) with hX
  set A := |Real.log (max 1 C + 1) - Real.log c| + abs (Real.log (max 1 C + 1) +
    2 * Real.log |(L : ℝ)|) with hA
  have hA0 : 0 ≤ A := add_nonneg (abs_nonneg _) (abs_nonneg _)
  set T := max (max (50 * (A + 1)) (20 * H₀ * Real.log β / 3 + 1))
    (40 * X * Real.log β / (3 * η) + 1) with hT
  refine ⟨min (1 / 100) (3 * η / (56 * Real.log β)), by positivity, fun ε hε hεε => ?_⟩
  have hε1 : ε ≤ 1 / 100 := hεε.trans (min_le_left _ _)
  have hεη : ε ≤ 3 * η / (56 * Real.log β) := hεε.trans (min_le_right _ _)
  obtain ⟨N₀, hN₀⟩ := cxfnw_scale hP hd hε T
  refine ⟨N₀, fun N hN r hr k hk ℓ hℓ hℓQ hrow => ?_⟩
  obtain ⟨hTN, -, hlogQ, hQ1, -, -, hstar⟩ := hN₀ N hN
  set Q := csampQ β ε N with hQdef
  set b := r * csampW β ε N + csampU0 β ε N with hb
  set j := cxfnwStar β ε N with hj
  have hbM : b ≤ csampM0 β ε N := cxfnw_pos_le_M0 hr
  obtain ⟨q, hq⟩ := (cnegT_mixed_row_eq_zero_iff hβne hbM j ℓ k).1 (by rw [add_comm]; exact hrow)
  have hk0 : k ≠ 0 := hk.1
  have hQ0 : 0 < Q := by linarith
  have hlQ0 : 0 ≤ Real.log Q := Real.log_nonneg hQ1
  have hlN0 : 0 ≤ Real.log N := le_trans (by positivity) ((le_max_left _ _).trans
    ((le_max_left _ _).trans hTN))
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hkall := cxfnw_sepRange_all hQ1 (by linarith) hk
  have hbℓ := cnegH_bound_l hQ1 (by linarith) (fun k σ => (htd k σ).1) hℓQ
  have hlQε : Real.log Q ≤ ε * Real.log N := hlogQ
  have hεN : ε * Real.log N ≤ 1 / 100 * Real.log N := mul_le_mul_of_nonneg_right hε1 hlN0
  have hjN := cxfnw_jN hν hν1 hlN0 hstar
  have hjlog : 3 / 20 * Real.log N ≤ (j : ℝ) * Real.log β := by linarith
  have hblb : 0 ≤ (b : ℝ) * Real.log β := mul_nonneg hb0 hlb.le
  have hbjlog : 3 / 20 * Real.log N ≤ ((b : ℝ) + j) * Real.log β := by
    have : ((b : ℝ) + j) * Real.log β = b * Real.log β + j * Real.log β := by ring
    linarith
  set B := max 1 C * Q ^ (7 / 5 : ℝ) with hB
  have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le hC₁1 (Real.one_le_rpow hQ1 (by norm_num))
  have hbk : ∀ ψ : Emb β, ‖ψ (calgXi β k)‖ ≤ B := fun ψ =>
    (hkall ψ).trans (le_mul_of_one_le_left (by positivity) hC₁1)
  have hlogB : Real.log B = Real.log (max 1 C) + 7 / 5 * Real.log Q := by
    rw [hB, Real.log_mul (by positivity) (by positivity), Real.log_rpow hQ0]
  have hηB : 2 * Real.log |(L : ℝ)| + Real.log B ≤ η * ((b : ℝ) + j) := by
    rw [hlogB, ← add_assoc]
    have g1 : 40 * X * Real.log β / (3 * η) ≤ Real.log N :=
      le_trans (by linarith) ((le_max_right _ _).trans hTN)
    have g2 : 40 * X * Real.log β ≤ 3 * η * Real.log N := by
      rwa [div_le_iff₀ (by positivity), mul_comm (Real.log N)] at g1
    have g3 : ε * (56 * Real.log β) ≤ 3 * η := by
      rwa [le_div_iff₀ (by positivity)] at hεη
    exact cxfnw_height_aux (κ := 3 / 20) hlb hη hlN0 hlQε (by linarith) (by linarith) hbjlog
  have hH : H₀ ≤ (b : ℝ) + j := by
    have g1 : 20 * H₀ * Real.log β / 3 ≤ Real.log N :=
      le_trans (by linarith) ((le_max_right _ _).trans ((le_max_left _ _).trans hTN))
    have : H₀ * Real.log β ≤ ((b : ℝ) + j) * Real.log β := by linarith
    exact le_of_mul_le_mul_right this hlb
  obtain ⟨m1, m2⟩ := core b j ℓ k q B hH hℓ hk0 hB1 hbk hbℓ hηB hq
  -- the right side
  have hZ : ‖realEmb β ((gen β)⁻¹ ^ b * calgXi β k) - σ' (gen β ^ j * calgXi β ℓ)‖ ≤
      (max 1 C + 1) * Q ^ (7 / 5 : ℝ) := by
    have z1 : ‖realEmb β ((gen β)⁻¹ ^ b * calgXi β k)‖ ≤ Q ^ (7 / 5 : ℝ) := by
      rw [cxfnw_norm_inv_pow, realEmb_apply β (gen β), coe_gen, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hβ0]
      have h1 : β⁻¹ ^ b ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hβ1.le)
      calc β⁻¹ ^ b * ‖realEmb β (calgXi β k)‖ ≤ 1 * Q ^ (7 / 5 : ℝ) :=
            mul_le_mul h1 (hkall _) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    have z2 : ‖σ' (gen β ^ j * calgXi β ℓ)‖ ≤ max 1 C * Q ^ (7 / 5 : ℝ) := by
      rw [map_mul, map_pow, norm_mul, norm_pow]
      have := pow_le_one₀ (norm_nonneg _) (norm_emb_gen_lt_one hP σ' hσ').le (n := j)
      calc _ ≤ 1 * (max 1 C * Q ^ (7 / 5 : ℝ)) :=
            mul_le_mul this (hbℓ σ') (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := by linarith
  have hZ0 : 0 < (max 1 C + 1) * Q ^ (7 / 5 : ℝ) := by positivity
  have f0 : Real.log (max 1 C + 1) - Real.log c ≤ A := by
    have := le_abs_self (Real.log (max 1 C + 1) - Real.log c)
    have := abs_nonneg (Real.log (max 1 C + 1) + 2 * Real.log |(L : ℝ)|)
    linarith
  have f0' : Real.log (max 1 C + 1) + 2 * Real.log |(L : ℝ)| ≤ A := by
    have := le_abs_self (Real.log (max 1 C + 1) + 2 * Real.log |(L : ℝ)|)
    have := abs_nonneg (Real.log (max 1 C + 1) - Real.log c)
    linarith
  have fT : 50 * (A + 1) ≤ Real.log N := (le_max_left _ _).trans ((le_max_left _ _).trans hTN)
  rcases le_total b j with hbj | hjb
  · -- `b ≤ j`: the term `ξ(ℓ) β^j`
    have hbj' : (b : ℝ) ≤ j := by exact_mod_cast hbj
    have hx : 0 < ‖realEmb β (calgXi β ℓ)‖ :=
      norm_pos_iff.2 ((map_ne_zero _).2 (calgXi_ne_zero hℓ))
    have hlx := cnegH_log_xi_low hc (fun k σ hk => (htd k σ).2 hk) hQ1 hℓ hℓQ (realEmb β)
    have hd1 : ((dimP β - 1 : ℕ) : ℝ) = 1 := by rw [hd2]; norm_num
    rw [hd1, one_mul] at hlx
    have hL1 := Real.log_le_log (by positivity) (m2.trans hZ)
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
      Real.log_mul hx.ne' (by positivity), Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_rpow hQ0] at hL1
    have e1 : csampNu β * ((b : ℝ) + j) ≤ (b : ℝ) + j :=
      mul_le_of_le_one_left (by positivity) hν1
    have e2 : Real.log β / 4 * (csampNu β * ((b : ℝ) + j)) ≤ Real.log β / 4 * (2 * j) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e3 : csampEtaStar β * Real.log Q ≤ 1 / 200 * Real.log Q :=
      mul_le_mul_of_nonneg_right hηs1 hlQ0
    linarith
  · -- `j ≤ b`: the term `ξ(k)' β'^{-b}`
    have hjb' : (j : ℝ) ≤ b := by exact_mod_cast hjb
    have hx : 0 < ‖σ' (calgXi β k)‖ := norm_pos_iff.2 ((map_ne_zero _).2 (calgXi_ne_zero hk0))
    have hg : 0 < ‖σ' (gen β)‖ :=
      norm_pos_iff.2 ((map_ne_zero _).2 (cnegH_gen_ne_zero hβne))
    have hlx := cxfnw_log_xi_norm hL hLint hQ1 hk0 hkall σ'
    have hd1 : ((dimP β - 1 : ℕ) : ℝ) = 1 := by rw [hd2]; norm_num
    have hd1' : (dimP β : ℝ) = 2 := by rw [hd2]; norm_num
    rw [hd1, hd1'] at hlx
    have hlg : csampNu β * Real.log β ≤ Real.log (‖σ' (gen β)‖⁻¹) := by
      rw [Real.log_inv]
      have := Real.log_le_log hg (csep_le_rho hσ')
      linarith
    have hL1 := Real.log_le_log (by positivity) (m1.trans hZ)
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
      Real.log_mul hx.ne' (by positivity), Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_rpow hQ0] at hL1
    have f1 : (b : ℝ) * (csampNu β * Real.log β) ≤ b * Real.log (‖σ' (gen β)‖⁻¹) :=
      mul_le_mul_of_nonneg_left hlg hb0
    have f2 : csampNu β * Real.log β / 4 * ((j : ℝ) - b) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have f3 : (j : ℝ) * Real.log β * csampNu β ≤ (b : ℝ) * Real.log β * csampNu β :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hjb' hlb.le) hν.le
    have f4 : (Real.log N / (5 * csampNu β) - Real.log Q / 2) * csampNu β ≤
        (j : ℝ) * Real.log β * csampNu β := mul_le_mul_of_nonneg_right hstar hν.le
    have f5 : (Real.log N / (5 * csampNu β) - Real.log Q / 2) * csampNu β =
        Real.log N / 5 - csampNu β * Real.log Q / 2 := by field_simp
    have f6 : csampNu β * Real.log Q ≤ Real.log Q := mul_le_of_le_one_left hlQ0 hν1
    linarith

/-- Paper: c:negative-window, "Nonzero lower rows", opposite sides: Lemma
c:small-coefficients implies that the mixed rows `k w_{h+u_0} + ℓ w_{R_{*,-}}` of the positive
discarded windows are nonzero for small `ε` and large `N`, for every nonintegral Pisot number
with `d ≥ 3` or `N_β > 1`. -/
theorem cxfnw_sepOpp_holds : CSmallCoefficientsSum → CXFnwSepOppStatement := by
  intro hS β _ hP hnI hB
  have hd := two_le_dimP hnI
  rcases hB with h3 | hN
  · exact cxfnw_sepOpp_three hS hP h3
  · by_cases h3 : 3 ≤ dimP β
    · exact cxfnw_sepOpp_three hS hP h3
    · exact cxfnw_sepOpp_two hS hP (by omega) hN

/-! ### The individual rows at the levels of the negative retained window

Paper, proof of Lemma `c:negative-window`, "Nonzero lower rows": "At `R_{*,-}` and `R_-` the
physical embedding of `ξ(k)β^{-R_{*,-}}` dominates, giving nonzero individual rows": for small
`ε` and large `N`, the rows `k w_{R_-}` and `k w_{R_{*,-}}`, `0 < |k| ≤ Q^{200d}`, are nonzero
(`cxfnw_rows_ne_zero`). These are the forms of the slope test (c) of `CXFnwSlopeTests`. As in
`cnegT_sep_part1`, the bound is `cnegT_row_ne_zero` at a depth `≥ (A_1 − 1)W`.
-/

section Rows

open Matrix

/-- Every row `k w_{-j}`, `0 < |k| ≤ Q^{200d}`, at a depth `j ≥ (A_1 − 1)W` is nonzero once
`Q > |L| M` (`cnegT_row_ne_zero`). -/
theorem cxfnw_row_ne_zero_of_depth (hP : IsPisot β) (hd : 2 ≤ dimP β) {L : ℤ} (hL : L ≠ 0)
    (hLint : ∀ k : Fin (dimP β) → ℤ, IsIntegral ℤ ((L : Fld β) * calgXi β k)) {ε N : ℝ}
    (hQbig : |(L : ℝ)| * cnegSDualM β < csampQ β ε N) {j : ℕ}
    (hj : (csampA1 β - 1) * csampW β ε N ≤ j) {k : Fin (dimP β) → ℤ} (hk : k ≠ 0)
    (hkQ : (‖k‖ : ℝ) ≤ csampQ β ε N ^ (200 * dimP β)) :
    k ᵥ* cnegW β (csampM0 β ε N) j ≠ 0 := by
  have hβ1 : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  have hM := cnegS_dualM_nonneg (β := β)
  obtain ⟨-, hA1ν⟩ := cnegT_A1_facts hP hd
  have hρ0 := csep_rho_pos hP hd
  have hρ1 := csep_rho_lt_one hP hd
  refine cnegT_row_ne_zero hP hd hL hLint _ _ hk ?_
  set W := csampW β ε N with hW
  set Q := csampQ β ε N with hQ
  have hρj : csampRho β ^ j ≤ csampRho β ^ ((csampA1 β - 1) * W) :=
    pow_le_pow_of_le_one hρ0.le hρ1.le hj
  have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have hρβ : csampRho β ^ ((csampA1 β - 1) * W) * β ^ ((200 * dimP β + 1) * W) ≤ 1 := by
    refine csep_rho_beta_le_one hP hd ?_
    rw [Nat.cast_mul, Nat.cast_mul]
    have := mul_le_mul_of_nonneg_right hA1ν hW0
    linarith
  have hQ0 : 0 < Q := pow_pos hβ0 _
  have hQpow : β ^ ((200 * dimP β + 1) * W) = Q ^ (200 * dimP β) * Q := by
    rw [pow_mul', pow_succ]; rfl
  have hρ' : csampRho β ^ j ≤ 1 / (Q ^ (200 * dimP β) * Q) := by
    rw [le_div_iff₀ (by positivity)]
    calc csampRho β ^ j * (Q ^ (200 * dimP β) * Q)
        ≤ csampRho β ^ ((csampA1 β - 1) * W) * (Q ^ (200 * dimP β) * Q) :=
          mul_le_mul_of_nonneg_right hρj (by positivity)
      _ = csampRho β ^ ((csampA1 β - 1) * W) * β ^ ((200 * dimP β + 1) * W) := by rw [hQpow]
      _ ≤ 1 := hρβ
  calc |(L : ℝ)| * (‖k‖ * cnegSDualM β * csampRho β ^ j)
      ≤ |(L : ℝ)| * (Q ^ (200 * dimP β) * cnegSDualM β * (1 / (Q ^ (200 * dimP β) * Q))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_right hkQ hM) hρ'
          (pow_nonneg hρ0.le _) (mul_nonneg (by positivity) hM)) (abs_nonneg _)
    _ = |(L : ℝ)| * cnegSDualM β / Q := by field_simp
    _ < 1 := by rw [div_lt_one hQ0]; exact hQbig

/-- Paper, c:negative-window, "Nonzero lower rows": for `ε ≤ 1/(10(A_1 + 2))` and large `N`
the individual rows at the top level `R_-` and at the target level `R_{*,-}` of the negative
retained window are nonzero. -/
theorem cxfnw_rows_ne_zero (hP : IsPisot β) (hd : 2 ≤ dimP β) {ε : ℝ} (hε : 0 < ε)
    (hεA : ε ≤ 1 / (10 * ((csampA1 β : ℝ) + 2))) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ k : Fin (dimP β) → ℤ, k ≠ 0 →
      (‖k‖ : ℝ) ≤ csampQ β ε N ^ (200 * dimP β) →
        k ᵥ* cnegW β (csampM0 β ε N) (cxfnwTop β ε N) ≠ 0 ∧
        k ᵥ* cnegW β (csampM0 β ε N) (cxfnwStar β ε N) ≠ 0 := by
  obtain ⟨L, hL, hLint⟩ := csep_xi_integral (β := β)
  have hβ1 : 1 < β := hP.2.1
  have hlb : 0 < Real.log β := Real.log_pos hβ1
  have hν := csep_nu_pos hP hd
  have hν1 := csep_nu_le_one hP hd
  obtain ⟨Wmin, hWmin⟩ := pow_unbounded_of_one_lt (|(L : ℝ)| * cnegSDualM β) hβ1
  obtain ⟨N₁, -, hpow⟩ := csmp3_pow_facts hP hε Wmin
  obtain ⟨N₂, hN₂⟩ := cxfnw_scale hP hd hε 1
  refine ⟨max N₁ N₂, fun N hN k hk hkQ => ?_⟩
  obtain ⟨hWm, -, -⟩ := hpow N (le_trans (le_max_left _ _) hN)
  obtain ⟨hT1, hW1, hlQ, -, -, -, -⟩ := hN₂ N (le_trans (le_max_right _ _) hN)
  have hQbig : |(L : ℝ)| * cnegSDualM β < csampQ β ε N :=
    lt_of_lt_of_le hWmin (pow_le_pow_right₀ hβ1.le hWm)
  -- `m_- ≥ A_1 + 1`
  have hlQ0 : 0 < Real.log (csampQ β ε N) := by
    unfold csampQ
    rw [Real.log_pow]
    have : (1 : ℝ) ≤ csampW β ε N := by exact_mod_cast hW1
    nlinarith
  set x := Real.logb (csampQ β ε N) N with hx
  have hA0 : (0 : ℝ) ≤ csampA1 β := Nat.cast_nonneg _
  have hεA' : ε * (10 * ((csampA1 β : ℝ) + 2)) ≤ 1 := by
    rwa [le_div_iff₀ (by positivity)] at hεA
  have hxA : 10 * ((csampA1 β : ℝ) + 2) ≤ x := by
    rw [hx, Real.logb, le_div_iff₀ hlQ0]
    have h1 : ε * Real.log N * (10 * ((csampA1 β : ℝ) + 2)) ≤ Real.log N := by
      have := mul_le_mul_of_nonneg_left hεA' (by linarith : (0 : ℝ) ≤ Real.log N)
      linarith
    nlinarith
  have h5 : (csampA1 β : ℝ) + 1 < x / (5 * csampNu β) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hM : csampA1 β + 1 < cxfnwM β ε N + 1 := by
    have : csampA1 β + 1 < cxfnwM β ε N := by
      unfold cxfnwM
      rw [← hx]
      exact Nat.lt_ceil.2 (by exact_mod_cast h5)
    omega
  have hM2 : 2 ≤ cxfnwM β ε N := by
    have : 1 ≤ csampA1 β := (cnegT_A1_facts hP hd).1
    omega
  have hdepth : (csampA1 β - 1) * csampW β ε N ≤ cxfnwTop β ε N := by
    obtain ⟨m', hm'⟩ : ∃ m', cxfnwM β ε N = m' + 2 := ⟨cxfnwM β ε N - 2, by omega⟩
    have hK : cxfnwK β ε N = csampW β ε N * m' + 2 * csampW β ε N := by
      unfold cxfnwK; rw [hm']; ring
    have hTop : cxfnwTop β ε N = csampW β ε N * m' := by unfold cxfnwTop; omega
    rw [hTop, mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have hTS : cxfnwTop β ε N ≤ cxfnwStar β ε N := by
    unfold cxfnwTop cxfnwStar; omega
  exact ⟨cxfnw_row_ne_zero_of_depth hP hd hL hLint hQbig hdepth hk hkQ,
    cxfnw_row_ne_zero_of_depth hP hd hL hLint hQbig (hdepth.trans hTS) hk hkQ⟩

end Rows

end GelfondSarnak.PisotNumeration
