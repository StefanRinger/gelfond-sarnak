import GelfondSarnak.PisotNumeration.CXFnwStatement
import GelfondSarnak.PisotNumeration.CNegHMain

/-!
# The opposite-side mixed rows of the negative retained window

Paper, proof of Lemma `c:negative-window`, "Nonzero lower rows", the paragraph "For opposite
sides write `b > 0`, `j = −R_{*,-} > 0`": for a positive discarded window, read at the height
`b = rW + u_0`, and the negative target level `R_{*,-}` of depth `j`, the mixed row
`k w_b + ℓ w_{R_{*,-}}` (`k` in the anisotropic range, `0 < |ℓ| ≤ Q^{η_*}`) is nonzero.

If the row vanishes, `β^j ξ(ℓ) + β^{-b} ξ(k) ∈ ℚ` (`cnegT_mixed_row_eq_zero_iff`, with the roles
of the two rows exchanged).

* `d ≥ 3`, `2νb ≤ j` (`cxfnw_sepOpp_three`, first case): the physical image is at least
  `β^j Q^{-(d−1)η_*}`, every other image is `O(Q^{7/5} ρ^{-b}) = O(Q^{7/5} β^{j/2})`;
* `d ≥ 3`, `2νb > j`: two nonphysical images and `c:small-coefficients` (`cnegH_core_three`
  with `H = b ≍ log N`) make the difference of the `k`-terms at least
  `e^{-νb log β/2} ρ^{-b} |L|^{-d} Q^{-7(d−1)/5}`, a positive power of `N`, while the `ℓ`-terms
  total `O(Q^{7/5})`;
* `d = 2`, `N_β > 1` (`cxfnw_sepOpp_two`): the physical and the nonphysical embedding and
  `c:small-coefficients` with `H = b + j` (`cxfnw_core_two`; the ratio of the two powers has
  height at least `(b + j) log N_β/2`); the larger of `ξ(k)'β'^{-b}` and `ξ(ℓ)β^j` gives the
  contradiction.

This file: the scale facts and the case `d ≥ 3`; the case `d = 2` and the assembled theorem
`cxfnw_sepOpp_holds : CSmallCoefficientsSum → CXFnwSepOppStatement` are in `CXFnwSepOppTwo`.
The only hypothesis is `c:small-coefficients` (`CSmallCoefficientsSum`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot NumberField

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-! ### Scale facts at the negative target level -/

/-- The scale facts at the negative target level: for large `N`, `log N ≥ T`, `W ≥ 1`,
`log Q ≤ ε log N`, `Q ≥ 1`, `m_- ≥ 1`, `log N/(5ν) ≤ |K_-| log β` and
`log N/(5ν) − log Q/2 ≤ |R_{*,-}| log β`. -/
theorem cxfnw_scale (hP : IsPisot β) (hd : 2 ≤ dimP β) {ε : ℝ} (hε : 0 < ε) (T : ℝ) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → T ≤ Real.log N ∧ 1 ≤ csampW β ε N ∧
      Real.log (csampQ β ε N) ≤ ε * Real.log N ∧ 1 ≤ csampQ β ε N ∧ 1 ≤ cxfnwM β ε N ∧
      Real.log N / (5 * csampNu β) ≤ (cxfnwK β ε N : ℝ) * Real.log β ∧
      Real.log N / (5 * csampNu β) - Real.log (csampQ β ε N) / 2 ≤
        (cxfnwStar β ε N : ℝ) * Real.log β := by
  obtain ⟨N₁, hN₁, h⟩ := csmp3_pow_facts hP hε 1
  have hβ1 := hP.2.1
  have hβ0 : 0 < β := by linarith
  have hlb : 0 < Real.log β := Real.log_pos hβ1
  have hν := csep_nu_pos hP hd
  refine ⟨max N₁ (Real.exp (max T 1)), fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans hN₁ (le_trans (le_max_left _ _) hN)
  have hN0 : 0 < N := by linarith
  obtain ⟨-, hW1, -, -, -, hQ1, hQN, -⟩ := h N (le_trans (le_max_left _ _) hN)
  have hlogN : max T 1 ≤ Real.log N := by
    have := Real.log_le_log (Real.exp_pos _) (le_trans (le_max_right _ _) hN)
    rwa [Real.log_exp] at this
  have hlN1 : 1 ≤ Real.log N := (le_max_right _ _).trans hlogN
  set W := csampW β ε N with hWdef
  set Q := csampQ β ε N with hQdef
  have hQW : Real.log Q = W * Real.log β := by rw [hQdef, csampQ, Real.log_pow]
  have hW1' : (1 : ℝ) ≤ W := by exact_mod_cast hW1
  have hlQ : 0 < Real.log Q := by rw [hQW]; positivity
  have hmc : Real.logb Q N / (5 * csampNu β) ≤ cxfnwM β ε N := Nat.le_ceil _
  have hlogbQ : Real.logb Q N = Real.log N / Real.log Q := rfl
  have hpos : 0 < Real.logb Q N / (5 * csampNu β) := by
    rw [hlogbQ]; have : 0 < Real.log N := by linarith
    positivity
  have hm1 : 1 ≤ cxfnwM β ε N := (Nat.ceil_pos.2 hpos : 0 < cxfnwM β ε N)
  have hK : (cxfnwK β ε N : ℝ) = W * cxfnwM β ε N := by unfold cxfnwK; push_cast; ring
  have hKl : Real.log N / (5 * csampNu β) ≤ (cxfnwK β ε N : ℝ) * Real.log β := by
    rw [hK]
    have h1 : Real.log N / (5 * csampNu β) =
        Real.logb Q N / (5 * csampNu β) * Real.log Q := by
      rw [hlogbQ]; field_simp
    rw [h1, hQW]
    have := mul_le_mul_of_nonneg_right hmc (by positivity : (0 : ℝ) ≤ W * Real.log β)
    linarith
  refine ⟨(le_max_left _ _).trans hlogN, hW1, ?_, hQ1.le, hm1, hKl, ?_⟩
  · have := Real.log_le_log (by linarith) hQN
    rwa [Real.log_rpow hN0] at this
  · have hle : W / 2 ≤ cxfnwK β ε N := by
      unfold cxfnwK
      calc W / 2 ≤ W := Nat.div_le_self _ _
        _ ≤ csampW β ε N * cxfnwM β ε N := Nat.le_mul_of_pos_right _ hm1
    have hstar : (cxfnwStar β ε N : ℝ) = (cxfnwK β ε N : ℝ) - ((W / 2 : ℕ) : ℝ) := by
      unfold cxfnwStar; rw [Nat.cast_sub hle]
    have hdiv : ((W / 2 : ℕ) : ℝ) ≤ (W : ℝ) / 2 := Nat.cast_div_le
    rw [hstar, hQW]
    nlinarith

/-- The positive discarded heights `b = rW + u_0 ≤ M_0`. -/
theorem cxfnw_pos_le_M0 {ε N : ℝ} {r : ℕ} (hr : r ∈ cxfnwPosSet β ε N) :
    r * csampW β ε N + csampU0 β ε N ≤ csampM0 β ε N := by
  unfold cxfnwPosSet at hr
  rw [Finset.mem_Ioc] at hr
  have h1 : r * csampW β ε N ≤ csampH β ε N * csampW β ε N := Nat.mul_le_mul_right _ hr.2
  have h2 : csampU0 β ε N ≤ csampW β ε N := Nat.div_le_self _ _
  have h3 : csampM0 β ε N = csampH β ε N * csampW β ε N + 2 * csampW β ε N := by
    unfold csampM0; ring
  omega

/-- Applying all embeddings to the rationality relation. -/
theorem cxfnw_rel {j b : ℕ} {k ℓ : Fin (dimP β) → ℤ} {q : ℚ}
    (hq : gen β ^ j * calgXi β ℓ + (gen β)⁻¹ ^ b * calgXi β k = algebraMap ℚ (Fld β) q)
    (σ : Emb β) :
    σ (gen β ^ j * calgXi β ℓ) + σ ((gen β)⁻¹ ^ b * calgXi β k) = algebraMap ℚ ℂ q := by
  rw [← map_add, hq, AlgHom.commutes]

omit [Fact (IsIntegral ℤ β)] in
theorem cxfnw_norm_real_pow (hβ0 : 0 < β) (j : ℕ) (x : Fld β) :
    ‖realEmb β (gen β ^ j * x)‖ = β ^ j * ‖realEmb β x‖ := by
  rw [map_mul, map_pow, norm_mul, norm_pow, realEmb_apply β (gen β), coe_gen, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hβ0]

omit [Fact (IsIntegral ℤ β)] in
theorem cxfnw_norm_inv_pow (σ : Emb β) (b : ℕ) (x : Fld β) :
    ‖σ ((gen β)⁻¹ ^ b * x)‖ = ‖σ (gen β)‖⁻¹ ^ b * ‖σ x‖ := by
  rw [map_mul, map_pow, map_inv₀, norm_mul, norm_pow, norm_inv]

/-- The anisotropic range bounds all conjugates by `Q^{7/5}`. -/
theorem cxfnw_sepRange_all {ε N : ℝ} (hQ1 : 1 ≤ csampQ β ε N) (hηs : csampEtaStar β ≤ 7 / 10)
    {k : Fin (dimP β) → ℤ} (hk : CSampSepRange ε N k) (ψ : Emb β) :
    ‖ψ (calgXi β k)‖ ≤ csampQ β ε N ^ (7 / 5 : ℝ) := by
  obtain ⟨-, hkphys, hkσ⟩ := hk
  by_cases hψ : ψ = realEmb β
  · subst hψ
    rw [realEmb_apply, Complex.norm_real, Real.norm_eq_abs]; exact hkphys
  · exact (hkσ ψ hψ).trans (csep_rpow_mono hQ1 (by linarith))

/-- The lower bound `log ‖ξ(k)^σ‖ ≥ −d log |L| − (7/5)(d−1) log Q` from the norm, for `k` whose
conjugates are all at most `Q^{7/5}`. -/
theorem cxfnw_log_xi_norm {L : ℤ} (hL : L ≠ 0)
    (hLint : ∀ k : Fin (dimP β) → ℤ, IsIntegral ℤ ((L : Fld β) * calgXi β k)) {Q : ℝ}
    (hQ1 : 1 ≤ Q) {k : Fin (dimP β) → ℤ} (hk0 : k ≠ 0)
    (hkall : ∀ ψ : Emb β, ‖ψ (calgXi β k)‖ ≤ Q ^ (7 / 5 : ℝ)) (σ : Emb β) :
    -((dimP β : ℝ) * Real.log |(L : ℝ)|) - 7 / 5 * ((dimP β - 1 : ℕ) : ℝ) * Real.log Q ≤
      Real.log ‖σ (calgXi β k)‖ := by
  have hQ0 : 0 < Q := by linarith
  have hLpos : (0 : ℝ) < |(L : ℝ)| := abs_pos.2 (by exact_mod_cast hL)
  have hxk : 0 < ‖σ (calgXi β k)‖ := norm_pos_iff.2 ((map_ne_zero _).2 (calgXi_ne_zero hk0))
  have hQr : 0 < Q ^ (7 / 5 : ℝ) := by positivity
  have hnl := calg_norm_lower (hLint k)
    (mul_ne_zero (by exact_mod_cast hL) (calgXi_ne_zero hk0)) σ
    (U := |(L : ℝ)| * Q ^ (7 / 5 : ℝ)) fun τ => by
      rw [map_mul, map_intCast, norm_mul, Complex.norm_intCast]
      exact mul_le_mul_of_nonneg_left (hkall τ) (abs_nonneg _)
  rw [map_mul, map_intCast, norm_mul, Complex.norm_intCast] at hnl
  have hl2 := Real.log_le_log one_pos hnl
  rw [Real.log_one, Real.log_mul (mul_pos hLpos hxk).ne' (pow_pos (mul_pos hLpos hQr) _).ne',
    Real.log_mul hLpos.ne' hxk.ne', Real.log_pow, Real.log_mul hLpos.ne' hQr.ne',
    Real.log_rpow hQ0] at hl2
  have hd1 : ((dimP β - 1 : ℕ) : ℝ) = (dimP β : ℝ) - 1 := by
    rw [Nat.cast_sub (by have := calg_dimP_pos (β := β); omega), Nat.cast_one]
  rw [hd1] at hl2 ⊢
  nlinarith

/-! ### `d ≥ 3` -/

/-- The coefficient-height condition of c:small-coefficients at the scale `(ε, N)`:
`X + (7/5) log Q ≤ η H` once `κ log N ≤ H log β` and `ε`, `X` are small against `κ η`. -/
theorem cxfnw_height_aux {X lQ lb lN η ε H κ : ℝ} (hlb : 0 < lb) (hη : 0 < η) (hlN : 0 ≤ lN)
    (hlQ : lQ ≤ ε * lN) (hεη : 7 / 5 * (ε * lb) ≤ κ * η / 2) (hX : X * lb ≤ κ * η * lN / 2)
    (hH : κ * lN ≤ H * lb) : X + 7 / 5 * lQ ≤ η * H := by
  have e1 : lQ * lb ≤ ε * lN * lb := mul_le_mul_of_nonneg_right hlQ hlb.le
  have e2 : 7 / 5 * (ε * lb) * lN ≤ κ * η / 2 * lN := mul_le_mul_of_nonneg_right hεη hlN
  have e3 : η * (κ * lN) ≤ η * (H * lb) := mul_le_mul_of_nonneg_left hH hη.le
  have e4 : (X + 7 / 5 * lQ) * lb ≤ (η * H) * lb := by linarith
  exact le_of_mul_le_mul_right e4 hlb

/-- `log N/5 − log Q/2 ≤ j log β` from the scale facts (`ν ≤ 1`). -/
theorem cxfnw_jN {lN lQ jl ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) (hlN0 : 0 ≤ lN)
    (h : lN / (5 * ν) - lQ / 2 ≤ jl) : lN / 5 - lQ / 2 ≤ jl := by
  have : lN / 5 ≤ lN / (5 * ν) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) hlN0
  linarith

set_option maxHeartbeats 800000 in
/-- Paper, c:negative-window, opposite sides, `d ≥ 3`. -/
theorem cxfnw_sepOpp_three (hS : CSmallCoefficientsSum) (hP : IsPisot β) (hd3 : 3 ≤ dimP β) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → CXFnwSepOppAtScale β ε N := by
  have hβ1 : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  have hβne : β ≠ 0 := by linarith
  have hd : 2 ≤ dimP β := by omega
  obtain ⟨L, hL, hLint⟩ := csep_xi_integral (β := β)
  obtain ⟨σ₂, σ₃, h2, h3, η, H₀, hη, core⟩ := cnegH_core_three hS hP hd3 hL hLint
  obtain ⟨c, C, hc, hC, htd⟩ := calg_trace_dual (β := β)
  obtain ⟨σ₀, hσ₀, hσ₀ρ⟩ := csep_rho_attained (β := β) hd
  have hlb : 0 < Real.log β := Real.log_pos hβ1
  have hν := csep_nu_pos hP hd
  have hν1 := csep_nu_le_one hP hd
  obtain ⟨hηs0, hηs1, hηsd⟩ := cnegH_eta_facts hP hd
  have hlρ := cnegH_log_rho hP hd
  have hρ0 := csep_rho_pos hP hd
  have hC₁1 : (1 : ℝ) ≤ max 1 C := le_max_left _ _
  have hLpos : (0 : ℝ) < |(L : ℝ)| := abs_pos.2 (by exact_mod_cast hL)
  have hd0 : (3 : ℝ) ≤ dimP β := by exact_mod_cast hd3
  set X := 2 * Real.log |(L : ℝ)| + Real.log (max 1 C) with hX
  set A := |Real.log (max 1 C + 2) - Real.log c| with hA
  set A₂ := abs (Real.log (2 * max 1 C) + (dimP β : ℝ) * Real.log |(L : ℝ)|) with hA₂
  have hA0 : 0 ≤ A := abs_nonneg _
  have hA₂0 : 0 ≤ A₂ := abs_nonneg _
  set T := max (max (20 * (A + 1)) (100 * (A₂ + 1)))
    (max (40 * H₀ * Real.log β / 3 + 1) (80 * X * Real.log β / (3 * η) + 1)) with hT
  refine ⟨min (1 / 40) (min (1 / (100 * dimP β)) (3 * η / (112 * Real.log β))), by positivity,
    fun ε hε hεε => ?_⟩
  have hε1 : ε ≤ 1 / 40 := hεε.trans (min_le_left _ _)
  have hεd : ε ≤ 1 / (100 * dimP β) := hεε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεη : ε ≤ 3 * η / (112 * Real.log β) :=
    hεε.trans ((min_le_right _ _).trans (min_le_right _ _))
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
  have hlN0 : 0 ≤ Real.log N := le_trans (by positivity) ((le_max_left _ _).trans hTN)
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hkall := cxfnw_sepRange_all hQ1 (by linarith) hk
  have hbℓ := cnegH_bound_l hQ1 (by linarith) (fun k σ => (htd k σ).1) hℓQ
  have hjN := cxfnw_jN hν hν1 hlN0 hstar
  have hlQε : Real.log Q ≤ ε * Real.log N := hlogQ
  have hεN : ε * Real.log N ≤ 1 / 40 * Real.log N := mul_le_mul_of_nonneg_right hε1 hlN0
  by_cases hcase : 2 * csampNu β * b ≤ j
  · -- the physical image dominates
    have hrel0 := cxfnw_rel hq σ₀
    have hrel1 := cxfnw_rel hq (realEmb β)
    have heq : realEmb β (gen β ^ j * calgXi β ℓ) = σ₀ (gen β ^ j * calgXi β ℓ) +
        σ₀ ((gen β)⁻¹ ^ b * calgXi β k) - realEmb β ((gen β)⁻¹ ^ b * calgXi β k) := by
      rw [hrel0, ← hrel1]; ring
    have hn := congrArg norm heq
    have htri : ‖realEmb β (gen β ^ j * calgXi β ℓ)‖ ≤ ‖σ₀ (gen β ^ j * calgXi β ℓ)‖ +
        ‖σ₀ ((gen β)⁻¹ ^ b * calgXi β k)‖ + ‖realEmb β ((gen β)⁻¹ ^ b * calgXi β k)‖ := by
      rw [hn]
      have := norm_add_le (σ₀ (gen β ^ j * calgXi β ℓ)) (σ₀ ((gen β)⁻¹ ^ b * calgXi β k))
      exact (norm_sub_le _ _).trans (by linarith)
    set ρi := (csampRho β)⁻¹ with hρi
    have hρi1 : 1 ≤ ρi := by
      rw [hρi]; exact one_le_inv₀ hρ0 |>.2 (csep_rho_lt_one hP hd).le
    have hρib : 1 ≤ ρi ^ b := one_le_pow₀ hρi1
    have t1 : ‖σ₀ (gen β ^ j * calgXi β ℓ)‖ ≤ max 1 C * Q ^ (7 / 5 : ℝ) * ρi ^ b := by
      rw [map_mul, map_pow, norm_mul, norm_pow]
      have := pow_le_one₀ (norm_nonneg _) (norm_emb_gen_lt_one hP σ₀ hσ₀).le (n := j)
      calc _ ≤ 1 * (max 1 C * Q ^ (7 / 5 : ℝ)) :=
            mul_le_mul this (hbℓ σ₀) (norm_nonneg _) zero_le_one
        _ ≤ _ := by rw [one_mul]; exact le_mul_of_one_le_right (by positivity) hρib
    have t2 : ‖σ₀ ((gen β)⁻¹ ^ b * calgXi β k)‖ ≤ Q ^ (7 / 5 : ℝ) * ρi ^ b := by
      rw [cxfnw_norm_inv_pow, hσ₀ρ, mul_comm]
      exact mul_le_mul_of_nonneg_right (hkall σ₀) (by positivity)
    have t3 : ‖realEmb β ((gen β)⁻¹ ^ b * calgXi β k)‖ ≤ Q ^ (7 / 5 : ℝ) * ρi ^ b := by
      rw [cxfnw_norm_inv_pow, realEmb_apply β (gen β), coe_gen, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hβ0]
      have h1 : β⁻¹ ^ b ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hβ1.le)
      calc β⁻¹ ^ b * ‖realEmb β (calgXi β k)‖ ≤ 1 * Q ^ (7 / 5 : ℝ) :=
            mul_le_mul h1 (hkall _) (norm_nonneg _) zero_le_one
        _ ≤ _ := by rw [one_mul]; exact le_mul_of_one_le_right (by positivity) hρib
    have hsum : β ^ j * ‖realEmb β (calgXi β ℓ)‖ ≤ (max 1 C + 2) * Q ^ (7 / 5 : ℝ) * ρi ^ b := by
      rw [← cxfnw_norm_real_pow hβ0]; linarith
    have hx : 0 < ‖realEmb β (calgXi β ℓ)‖ :=
      norm_pos_iff.2 ((map_ne_zero _).2 (calgXi_ne_zero hℓ))
    have hlx := cnegH_log_xi_low hc (fun k σ hk => (htd k σ).2 hk) hQ1 hℓ hℓQ (realEmb β)
    have hL1 := Real.log_le_log (by positivity) hsum
    rw [Real.log_mul (by positivity) hx.ne', Real.log_pow, Real.log_mul (by positivity)
      (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_rpow hQ0,
      Real.log_pow, hρi, Real.log_inv, hlρ] at hL1
    have e : ((dimP β - 1 : ℕ) : ℝ) ≤ (dimP β : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
    have f0 : ((dimP β - 1 : ℕ) : ℝ) * csampEtaStar β ≤ 1 / 50 := by
      have := mul_le_mul_of_nonneg_right e hηs0.le
      linarith
    have f1 : ((dimP β - 1 : ℕ) : ℝ) * (csampEtaStar β * Real.log Q) ≤ 1 / 50 * Real.log Q := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right f0 hlQ0
    have f2 : (2 * csampNu β * b) * (Real.log β / 2) ≤ (j : ℝ) * (Real.log β / 2) :=
      mul_le_mul_of_nonneg_right hcase (by positivity)
    have f3 : Real.log (max 1 C + 2) - Real.log c ≤ A := le_abs_self _
    have f4 : 20 * (A + 1) ≤ Real.log N :=
      (le_max_left _ _).trans ((le_max_left _ _).trans hTN)
    linarith
  · -- two nonphysical images and c:small-coefficients
    have hjb : (j : ℝ) < 2 * csampNu β * b := lt_of_not_ge hcase
    have e1 : (j : ℝ) * Real.log β ≤ (2 * csampNu β * b) * Real.log β :=
      mul_le_mul_of_nonneg_right hjb.le hlb.le
    have e2 : csampNu β * b ≤ b := mul_le_of_le_one_left hb0 hν1
    have e3 : (2 * (csampNu β * b)) * Real.log β ≤ (2 * b) * Real.log β :=
      mul_le_mul_of_nonneg_right (by linarith) hlb.le
    have hblog : 3 / 40 * Real.log N ≤ (b : ℝ) * Real.log β := by linarith
    set B := max 1 C * Q ^ (7 / 5 : ℝ) with hB
    have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le hC₁1 (Real.one_le_rpow hQ1 (by norm_num))
    have hbk : ∀ ψ : Emb β, ‖ψ (calgXi β k)‖ ≤ B := fun ψ =>
      (hkall ψ).trans (le_mul_of_one_le_left (by positivity) hC₁1)
    have hlogB : Real.log B = Real.log (max 1 C) + 7 / 5 * Real.log Q := by
      rw [hB, Real.log_mul (by positivity) (by positivity), Real.log_rpow hQ0]
    have hηB : 2 * Real.log |(L : ℝ)| + Real.log B ≤ η * b := by
      rw [hlogB, ← add_assoc]
      have g1 : 80 * X * Real.log β / (3 * η) ≤ Real.log N :=
        le_trans (by linarith) ((le_max_right _ _).trans ((le_max_right _ _).trans hTN))
      have g2 : 80 * X * Real.log β ≤ 3 * η * Real.log N := by
        rwa [div_le_iff₀ (by positivity), mul_comm (Real.log N)] at g1
      have g3 : ε * (112 * Real.log β) ≤ 3 * η := by
        rwa [le_div_iff₀ (by positivity)] at hεη
      exact cxfnw_height_aux (κ := 3 / 40) hlb hη hlN0 hlQε (by linarith) (by linarith) hblog
    have hH : H₀ ≤ b := by
      have g1 : 40 * H₀ * Real.log β / 3 ≤ Real.log N :=
        le_trans (by linarith) ((le_max_left _ _).trans ((le_max_right _ _).trans hTN))
      have : H₀ * Real.log β ≤ b * Real.log β := by linarith
      exact le_of_mul_le_mul_right this hlb
    have hmain := core b j ℓ k q B hH hk0 hB1 hbk hηB hq
    have hZ : ‖σ₃ (gen β) ^ j * σ₃ (calgXi β ℓ) - σ₂ (gen β) ^ j * σ₂ (calgXi β ℓ)‖ ≤
        2 * max 1 C * Q ^ (7 / 5 : ℝ) := by
      have hb' : ∀ σ : Emb β, σ ≠ realEmb β →
          ‖σ (gen β) ^ j * σ (calgXi β ℓ)‖ ≤ max 1 C * Q ^ (7 / 5 : ℝ) := fun σ hσ => by
        rw [norm_mul, norm_pow]
        have := pow_le_one₀ (norm_nonneg _) (norm_emb_gen_lt_one hP σ hσ).le (n := j)
        calc _ ≤ 1 * (max 1 C * Q ^ (7 / 5 : ℝ)) :=
              mul_le_mul this (hbℓ σ) (norm_nonneg _) zero_le_one
          _ = _ := one_mul _
      calc _ ≤ ‖σ₃ (gen β) ^ j * σ₃ (calgXi β ℓ)‖ + ‖σ₂ (gen β) ^ j * σ₂ (calgXi β ℓ)‖ :=
            norm_sub_le _ _
        _ ≤ _ := by linarith [hb' σ₃ h3, hb' σ₂ h2]
    have hx : 0 < ‖σ₂ (calgXi β k)‖ := norm_pos_iff.2 ((map_ne_zero _).2 (calgXi_ne_zero hk0))
    have hg : 0 < ‖σ₂ (gen β)‖ :=
      norm_pos_iff.2 ((map_ne_zero _).2 (cnegH_gen_ne_zero hβne))
    have hlx := cxfnw_log_xi_norm hL hLint hQ1 hk0 hkall σ₂
    have hlg : csampNu β * Real.log β ≤ Real.log (‖σ₂ (gen β)‖⁻¹) := by
      rw [Real.log_inv]
      have := Real.log_le_log hg (csep_le_rho h2)
      linarith
    have hL1 := Real.log_le_log (by positivity) (hmain.trans hZ)
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
      Real.log_mul hx.ne' (by positivity), Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_rpow hQ0] at hL1
    have f1 : (b : ℝ) * (csampNu β * Real.log β) ≤ b * Real.log (‖σ₂ (gen β)‖⁻¹) :=
      mul_le_mul_of_nonneg_left hlg hb0
    have hd1 : ((dimP β - 1 : ℕ) : ℝ) ≤ dimP β := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
    have f2 : ((dimP β - 1 : ℕ) : ℝ) * Real.log Q ≤ (dimP β : ℝ) * Real.log Q :=
      mul_le_mul_of_nonneg_right hd1 hlQ0
    have g : ε * (100 * dimP β) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hεd
    have f3a : (dimP β : ℝ) * Real.log Q ≤ (dimP β : ℝ) * (ε * Real.log N) :=
      mul_le_mul_of_nonneg_left hlQε (by positivity)
    have f3b : ε * (100 * dimP β) * Real.log N ≤ 1 * Real.log N :=
      mul_le_mul_of_nonneg_right g hlN0
    have f3c : 3 * Real.log Q ≤ (dimP β : ℝ) * Real.log Q := mul_le_mul_of_nonneg_right hd0 hlQ0
    have f4 : Real.log (2 * max 1 C) + (dimP β : ℝ) * Real.log |(L : ℝ)| ≤ A₂ := le_abs_self _
    have f5 : 100 * (A₂ + 1) ≤ Real.log N :=
      (le_max_right _ _).trans ((le_max_left _ _).trans hTN)
    have f6 : (j : ℝ) * (Real.log β / 2) ≤ (2 * csampNu β * b) * (Real.log β / 2) :=
      mul_le_mul_of_nonneg_right hjb.le (by positivity)
    have f8 : Real.log (max 1 C) ≤ Real.log (2 * max 1 C) := by
      rw [Real.log_mul (by norm_num) (by positivity)]
      have := Real.log_pos (by norm_num : (1 : ℝ) < 2); linarith
    linarith

end GelfondSarnak.PisotNumeration
