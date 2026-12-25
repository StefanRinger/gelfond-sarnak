import GelfondSarnak.PisotNumeration.CXFnbSep
import GelfondSarnak.PisotNumeration.CXFnwSepOppTwo

/-!
# The new nonzero mixed rows at one scale

Paper, proof of Lemma `c:negative-window`, "Nonzero lower rows". From the cores of
`CXFnbSep`, for small `ε` and large `N`:

* `cxfnb_same_holds`: the same-side mixed rows `k w_{-(rW−u_0)} + ℓ w_{-j_*}` of the
  distinguished group, `A_1 ≤ r < H_-`, `r ≠ m_- − 1`, `k` in the anisotropic range,
  `0 < |ℓ| ≤ Q^{η_*}`, are nonzero;
* `cxfnb_cent_holds`: the central mixed rows `N_β^{M₀−b₀} k' + ℓ w_{-j_*}`, `|k'| ≤ Q^{F_1}`,
  `0 < |ℓ| ≤ Q^{η_*}`, are nonzero.

Here `j_* = |K_-| − ⌊W/2⌋` is the depth of the target level `R_{*,-}`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Filter Matrix

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The window facts: `W ≥ W_min`, `m_- ≥ A_1 + 2`, `(A_1 − 1) W ≤ |R_-| ≤ j_*`, `A_1 ≤ H`,
`1 < Q ≤ N^ε`, for `ε ≤ 1/(10(A_1+2))` and large `N`. -/
theorem cxfnb_window_facts (hP : IsPisot β) (hd : 2 ≤ dimP β) {ε : ℝ} (hε : 0 < ε)
    (hεA : ε ≤ 1 / (10 * ((csampA1 β : ℝ) + 2))) (Wmin : ℕ) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → Wmin ≤ csampW β ε N ∧ 1 ≤ csampW β ε N ∧
      csampA1 β + 2 ≤ cxfnwM β ε N ∧
      (csampA1 β - 1) * csampW β ε N ≤ cxfnwTop β ε N ∧ cxfnwTop β ε N ≤ cxfnwStar β ε N ∧
      csampA1 β ≤ csampH β ε N ∧ 1 < csampQ β ε N ∧ csampQ β ε N ≤ N ^ ε ∧ 1 ≤ N := by
  have hβ1 : 1 < β := hP.2.1
  have hν := csep_nu_pos hP hd
  have hν1 := csep_nu_le_one hP hd
  obtain ⟨N₁, hN₁1, hpow⟩ := csmp3_pow_facts hP hε Wmin
  obtain ⟨N₂, hN₂⟩ := cxfnw_scale hP hd hε 1
  refine ⟨max N₁ N₂, fun N hN => ?_⟩
  obtain ⟨hWm, hW1', -, -, -, hQ1, hQN, -⟩ := hpow N (le_trans (le_max_left _ _) hN)
  obtain ⟨hT1, hW1, hlQ, -, -, -, -⟩ := hN₂ N (le_trans (le_max_right _ _) hN)
  have hN1 : 1 ≤ N := le_trans hN₁1 (le_trans (le_max_left _ _) hN)
  have hlQ0 : 0 < Real.log (csampQ β ε N) := by
    unfold csampQ
    rw [Real.log_pow]
    have : (1 : ℝ) ≤ csampW β ε N := by exact_mod_cast hW1
    have := Real.log_pos hβ1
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
  have hM : csampA1 β + 1 < cxfnwM β ε N := by
    unfold cxfnwM
    rw [← hx]
    exact Nat.lt_ceil.2 (by exact_mod_cast h5)
  have hH : csampA1 β ≤ csampH β ε N := by
    unfold csampH
    rw [← hx]
    have : (csampA1 β : ℝ) ≤ x := by linarith
    exact_mod_cast this.trans (Nat.le_ceil x)
  obtain ⟨m', hm'⟩ : ∃ m', cxfnwM β ε N = m' + 2 := ⟨cxfnwM β ε N - 2, by omega⟩
  have hK : cxfnwK β ε N = csampW β ε N * m' + 2 * csampW β ε N := by
    unfold cxfnwK; rw [hm']; ring
  have hTop : cxfnwTop β ε N = csampW β ε N * m' := by unfold cxfnwTop; omega
  have hdepth : (csampA1 β - 1) * csampW β ε N ≤ cxfnwTop β ε N := by
    rw [hTop, mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have hTS : cxfnwTop β ε N ≤ cxfnwStar β ε N := by
    unfold cxfnwTop cxfnwStar; omega
  exact ⟨hWm, hW1, by omega, hdepth, hTS, hH, hQ1, hQN, hN1⟩

/-- At depth `j ≥ (A_1 − 1) W`: `ρ^j Q^{200d+1} ≤ 1`. -/
theorem cxfnb_rho_depth (hP : IsPisot β) (hd : 2 ≤ dimP β) {ε N : ℝ} {j : ℕ}
    (hj : (csampA1 β - 1) * csampW β ε N ≤ j) :
    csampRho β ^ j * (csampQ β ε N ^ (200 * dimP β) * csampQ β ε N) ≤ 1 := by
  have hβ0 : 0 < β := by linarith [hP.2.1]
  obtain ⟨-, hA1ν⟩ := cnegT_A1_facts hP hd
  have hρ0 := csep_rho_pos hP hd
  have hρ1 := csep_rho_lt_one hP hd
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
  have hQpow : β ^ ((200 * dimP β + 1) * W) = Q ^ (200 * dimP β) * Q := by
    rw [pow_mul', pow_succ]; rfl
  have hQ0 : 0 < Q := pow_pos hβ0 _
  calc csampRho β ^ j * (Q ^ (200 * dimP β) * Q)
      ≤ csampRho β ^ ((csampA1 β - 1) * W) * (Q ^ (200 * dimP β) * Q) :=
        mul_le_mul_of_nonneg_right hρj (mul_pos (pow_pos hQ0 _) hQ0).le
    _ = csampRho β ^ ((csampA1 β - 1) * W) * β ^ ((200 * dimP β + 1) * W) := by rw [hQpow]
    _ ≤ 1 := hρβ

omit [Fact (IsIntegral ℤ β)] in
/-- `Q^x ≤ β^D` when `W x ≤ D`. -/
theorem cxfnb_Q_rpow_le (hP : IsPisot β) {ε N x : ℝ} {D : ℕ}
    (h : (csampW β ε N : ℝ) * x ≤ D) : csampQ β ε N ^ x ≤ β ^ D := by
  have hβ0 : 0 ≤ β := by linarith [hP.2.1]
  unfold csampQ
  rw [← Real.rpow_natCast β (csampW β ε N), ← Real.rpow_mul hβ0, ← Real.rpow_natCast β D]
  exact Real.rpow_le_rpow_of_exponent_le hP.2.1.le h

/-- `K < Q^c` once `Q ≥ (K+1)^{1/c}`. -/
theorem cxfnb_lt_rpow {K c Q : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (hQ : (K + 1) ^ (1 / c) ≤ Q) :
    K < Q ^ c := by
  have h0 : 0 ≤ (K + 1) ^ (1 / c) := Real.rpow_nonneg (by linarith) _
  have h1 : ((K + 1) ^ (1 / c)) ^ c ≤ Q ^ c := Real.rpow_le_rpow h0 hQ hc.le
  rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hc.ne', Real.rpow_one] at h1
  linarith

/-- The depth arithmetic of the same-side rows: with `j₁ = rW − ⌊W/10⌋`,
`j_* = Wm − ⌊W/2⌋`, `r ≠ m − 1`, `W ≥ 4`: `j₁ ≠ j_*`, `W ≤ 4(j₁ − j_*)` above and
`3W ≤ 2(j_* − j₁)` below. -/
theorem cxfnb_depth_arith {W m r j₁ s : ℕ} (hW4 : 4 ≤ W) (hm : 2 ≤ m) (hr : r ≠ m - 1)
    (hj : j₁ = r * W - W / 10) (hs : s = W * m - W / 2) :
    j₁ ≠ s ∧ (s < j₁ → W ≤ 4 * (j₁ - s)) ∧ (j₁ < s → 3 * W ≤ 2 * (s - j₁)) := by
  have e : W * m = m * W := mul_comm _ _
  rcases Nat.lt_or_ge r (m - 1) with hrm | hrm
  · have h0 : r ≤ m - 2 := by omega
    have h1 : r * W ≤ (m - 2) * W := Nat.mul_le_mul_right _ h0
    have h2 : (m - 2) * W + 2 * W = m * W := by rw [← Nat.add_mul]; congr 1; omega
    refine ⟨by omega, fun h => by omega, fun _ => by omega⟩
  · have h0 : m ≤ r := by omega
    have h1 : m * W ≤ r * W := Nat.mul_le_mul_right _ h0
    have h3 : 2 * W ≤ m * W := Nat.mul_le_mul_right _ hm
    refine ⟨by omega, fun _ => by omega, fun h => by omega⟩

/-- The estimate above the target, for fixed `d`. -/
theorem cxfnb_above_est {C K₀ Q η x : ℝ} {d : ℕ} (hd : 2 ≤ d) (hC : 0 ≤ C) (hη0 : 0 ≤ η)
    (hdη : (d : ℝ) * η ≤ 1 / 100) (hQ1 : 1 ≤ Q) (hK : C * 2 ^ d ≤ K₀)
    (hQK : K₀ < Q ^ (9 / 100 : ℝ)) (hx0 : 0 ≤ x) (hx : x ≤ Q ^ η) :
    C * x * (Q ^ (2 * η) + x) ^ (d - 1) < Q ^ (1 / 4 : ℝ) := by
  have hQ0 : 0 < Q := by linarith
  have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hηQ : Q ^ η ≤ Q ^ (2 * η) := Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
  have hsum : Q ^ (2 * η) + x ≤ 2 * Q ^ (2 * η) := by linarith
  have hpow : (Q ^ (2 * η) + x) ^ (d - 1) ≤ 2 ^ (d - 1) * Q ^ (2 * η * ((d - 1 : ℕ) : ℝ)) := by
    rw [Real.rpow_mul_natCast hQ0.le, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hsum _
  have hexp : η + 2 * η * ((d - 1 : ℕ) : ℝ) ≤ 1 / 50 := by
    rw [hd1]; nlinarith
  have h2d : (2 : ℝ) ^ (d - 1) ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) (by omega)
  have hK0 : 0 ≤ K₀ := le_trans (by positivity) hK
  calc C * x * (Q ^ (2 * η) + x) ^ (d - 1)
      ≤ C * Q ^ η * (2 ^ (d - 1) * Q ^ (2 * η * ((d - 1 : ℕ) : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hx hC) hpow (by positivity) (by positivity)
    _ = C * 2 ^ (d - 1) * Q ^ (η + 2 * η * ((d - 1 : ℕ) : ℝ)) := by
        rw [Real.rpow_add hQ0]; ring
    _ ≤ K₀ * Q ^ (1 / 50 : ℝ) := by
        refine mul_le_mul ((mul_le_mul_of_nonneg_left h2d hC).trans hK)
          (Real.rpow_le_rpow_of_exponent_le hQ1 hexp) (by positivity) hK0
    _ < Q ^ (9 / 100 : ℝ) * Q ^ (1 / 50 : ℝ) := mul_lt_mul_of_pos_right hQK (by positivity)
    _ ≤ Q ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hQ0]
        exact Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)

/-- The estimate below the target, for fixed `d`. -/
theorem cxfnb_below_est {C K₀ Q η x : ℝ} {d : ℕ} (hd : 2 ≤ d) (hC : 0 ≤ C) (hη0 : 0 ≤ η)
    (hdη : (d : ℝ) * η ≤ 1 / 100) (hQ1 : 1 ≤ Q) (hK : C ≤ K₀)
    (hQK : K₀ < Q ^ (9 / 100 : ℝ)) (hx0 : 0 ≤ x) (hx : x ≤ Q ^ η) :
    C * Q ^ (7 / 5 : ℝ) * x ^ (d - 1) < Q ^ (3 / 2 : ℝ) := by
  have hQ0 : 0 < Q := by linarith
  have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hpow : x ^ (d - 1) ≤ Q ^ (η * ((d - 1 : ℕ) : ℝ)) := by
    rw [Real.rpow_mul_natCast hQ0.le]
    exact pow_le_pow_left₀ hx0 hx _
  have hexp : η * ((d - 1 : ℕ) : ℝ) ≤ 1 / 100 := by rw [hd1]; nlinarith
  calc C * Q ^ (7 / 5 : ℝ) * x ^ (d - 1)
      ≤ C * Q ^ (7 / 5 : ℝ) * Q ^ (1 / 100 : ℝ) :=
        mul_le_mul_of_nonneg_left (hpow.trans
          (Real.rpow_le_rpow_of_exponent_le hQ1 hexp)) (by positivity)
    _ ≤ K₀ * (Q ^ (7 / 5 : ℝ) * Q ^ (1 / 100 : ℝ)) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hK (by positivity)
    _ < Q ^ (9 / 100 : ℝ) * (Q ^ (7 / 5 : ℝ) * Q ^ (1 / 100 : ℝ)) :=
        mul_lt_mul_of_pos_right hQK (by positivity)
    _ = Q ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_add hQ0, ← Real.rpow_add hQ0]; norm_num

/-- Paper: c:negative-window, "Nonzero lower rows", the same-side mixed rows of the
distinguished group: for `r ≠ m_- − 1` (`|rW − u_0 − j_*| ≥ ⌊W/2⌋ − u_0` above the target and
`≥ 3W/2` below it). -/
theorem cxfnb_same_holds (hP : IsPisot β) (hd : 2 ≤ dimP β) {ε : ℝ} (hε : 0 < ε)
    (hεA : ε ≤ 1 / (10 * ((csampA1 β : ℝ) + 2))) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ r ∈ cnegNegSet β ε N, r ≠ cxfnwR β ε N →
      ∀ k : Fin (dimP β) → ℤ, CSampSepRange ε N k → (‖k‖ : ℝ) ≤ csampQ β ε N ^ 2 →
      ∀ ℓ : Fin (dimP β) → ℤ, ℓ ≠ 0 → (‖ℓ‖ : ℝ) ≤ csampQ β ε N ^ csampEtaStar β →
        k ᵥ* cnegW β (csampM0 β ε N) (r * csampW β ε N - csampU0 β ε N) +
          ℓ ᵥ* cnegW β (csampM0 β ε N) (cxfnwStar β ε N) ≠ 0 := by
  have hβ1 : 1 < β := hP.2.1
  obtain ⟨C, hC, hcore⟩ := cxfnb_same_core hP hd
  have hη0 := (csep_etaStar_pos hP hd).le
  have hdη := csep_d_etaStar_le hP hd
  obtain ⟨Wmin, hWmin⟩ := pow_unbounded_of_one_lt
    (max (4 * C + 1) ((C * 2 ^ dimP β + 1) ^ (1 / (9 / 100 : ℝ)))) hβ1
  obtain ⟨N₀, hN₀⟩ := cxfnb_window_facts hP hd hε hεA (max Wmin 4)
  refine ⟨N₀, fun N hN r hr hrR k hk hkQ ℓ hℓ hℓQ => ?_⟩
  obtain ⟨hWm, hW1, hM2, hdepth, hTS, -, hQ1, -, -⟩ := hN₀ N hN
  have hW4 : 4 ≤ csampW β ε N := le_trans (le_max_right _ _) hWm
  have hQbig : max (4 * C + 1) ((C * 2 ^ dimP β + 1) ^ (1 / (9 / 100 : ℝ))) ≤
      csampQ β ε N :=
    hWmin.le.trans (pow_le_pow_right₀ hβ1.le (le_trans (le_max_left _ _) hWm))
  have hQ4 : 4 * C + 1 ≤ csampQ β ε N := le_trans (le_max_left _ _) hQbig
  have hQK : C * 2 ^ dimP β < csampQ β ε N ^ (9 / 100 : ℝ) :=
    cxfnb_lt_rpow (by norm_num) (by positivity) (le_trans (le_max_right _ _) hQbig)
  have hQ0 : 0 < csampQ β ε N := by linarith
  have hr1 := Finset.mem_Ico.1 hr
  have hA1 := (cnegT_A1_facts hP hd).1
  obtain ⟨hne, habove, hbelow⟩ := cxfnb_depth_arith (W := csampW β ε N) (m := cxfnwM β ε N)
    (r := r) (j₁ := r * csampW β ε N - csampU0 β ε N) (s := cxfnwStar β ε N) hW4
    (by omega) hrR rfl rfl
  -- the depths
  have hj₁d : (csampA1 β - 1) * csampW β ε N ≤ r * csampW β ε N - csampU0 β ε N := by
    have h1 : (csampA1 β - 1) * csampW β ε N + csampW β ε N ≤ r * csampW β ε N := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    have : csampU0 β ε N ≤ csampW β ε N := Nat.div_le_self _ _
    omega
  have hρ1 := cxfnb_rho_depth hP hd hj₁d
  have hρ2 := cxfnb_rho_depth hP hd (hdepth.trans hTS)
  -- the bounds of `k` and `ℓ`
  have hU1 : |xiF β k| ≤ csampQ β ε N ^ (7 / 5 : ℝ) := by rw [← coe_calgXi]; exact hk.2.1
  have hη1 : csampQ β ε N ^ csampEtaStar β ≤ csampQ β ε N := by
    have hd2 : (2 : ℝ) ≤ dimP β := by exact_mod_cast hd
    have : csampEtaStar β ≤ 1 := by nlinarith
    calc csampQ β ε N ^ csampEtaStar β ≤ csampQ β ε N ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hQ1.le this
      _ = csampQ β ε N := Real.rpow_one _
  refine hcore k ℓ (csampM0 β ε N) _ (cxfnwStar β ε N) (csampQ β ε N ^ (7 / 5 : ℝ))
    (csampQ β ε N ^ (2 * csampEtaStar β)) (2 * csampQ β ε N ^ 2) hk.1 hℓ hne hU1 hk.2.2
    (by positivity) ?_ ?_ ?_ ?_
  · have : ‖ℓ‖ ≤ csampQ β ε N ^ 2 := by
      refine hℓQ.trans (hη1.trans ?_)
      nlinarith
    linarith
  · set Q := csampQ β ε N with hQ
    have hQp : 0 < Q ^ (200 * dimP β) * Q := by positivity
    have e1 : csampRho β ^ (r * csampW β ε N - csampU0 β ε N) ≤
        1 / (Q ^ (200 * dimP β) * Q) := by rw [le_div_iff₀ hQp]; exact hρ1
    have e2 : csampRho β ^ cxfnwStar β ε N ≤ 1 / (Q ^ (200 * dimP β) * Q) := by
      rw [le_div_iff₀ hQp]; exact hρ2
    have hQ2 : Q ^ 2 ≤ Q ^ (200 * dimP β) := pow_le_pow_right₀ hQ1.le (by omega)
    calc C * (2 * Q ^ 2) * (csampRho β ^ (r * csampW β ε N - csampU0 β ε N) +
          csampRho β ^ cxfnwStar β ε N)
        ≤ C * (2 * Q ^ (200 * dimP β)) * (1 / (Q ^ (200 * dimP β) * Q) +
            1 / (Q ^ (200 * dimP β) * Q)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hC.le) (add_le_add e1 e2)
            (add_nonneg (pow_nonneg (csep_rho_pos hP hd).le _)
              (pow_nonneg (csep_rho_pos hP hd).le _))
            (mul_nonneg hC.le (mul_nonneg (by norm_num) (pow_pos hQ0 _).le))
      _ = 4 * C / Q := by field_simp; ring
      _ < 1 := by rw [div_lt_one hQ0]; linarith
  · intro h21
    have hβD : csampQ β ε N ^ (1 / 4 : ℝ) ≤
        β ^ (r * csampW β ε N - csampU0 β ε N - cxfnwStar β ε N) := by
      refine cxfnb_Q_rpow_le hP ?_
      have : (csampW β ε N : ℝ) ≤
          4 * ((r * csampW β ε N - csampU0 β ε N - cxfnwStar β ε N : ℕ) : ℝ) := by
        exact_mod_cast habove h21
      linarith
    exact (cxfnb_above_est hd hC.le hη0 hdη hQ1.le le_rfl hQK (norm_nonneg _) hℓQ).trans_le hβD
  · intro h12
    have hβD : csampQ β ε N ^ (3 / 2 : ℝ) ≤
        β ^ (cxfnwStar β ε N - (r * csampW β ε N - csampU0 β ε N)) := by
      refine cxfnb_Q_rpow_le hP ?_
      have : (3 * csampW β ε N : ℝ) ≤
          2 * ((cxfnwStar β ε N - (r * csampW β ε N - csampU0 β ε N) : ℕ) : ℝ) := by
        exact_mod_cast hbelow h12
      linarith
    have hCK : C ≤ C * 2 ^ dimP β := le_mul_of_one_le_right hC.le (one_le_pow₀ (by norm_num))
    exact (cxfnb_below_est hd hC.le hη0 hdη hQ1.le hCK hQK (norm_nonneg _) hℓQ).trans_le hβD

/-- Paper: c:negative-window, "Nonzero lower rows", the central mixed rows near `R_{*,-}`:
for `ε ≤ 1/(20(F_1+1))` the physical size `β^{j_*} ≥ N^{1/10}` beats `Q^{F_1+1} ≤ N^{1/20}`. -/
theorem cxfnb_cent_holds (hP : IsPisot β) (hd : 2 ≤ dimP β) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 100) (hεA : ε ≤ 1 / (10 * ((csampA1 β : ℝ) + 2)))
    (hεF : ε * ((csampF1 β : ℝ) + 1) ≤ 1 / 20) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ k' : Fin (dimP β - 1) → ℤ,
      (‖k'‖ : ℝ) ≤ csampQ β ε N ^ csampF1 β →
      ∀ ℓ : Fin (dimP β) → ℤ, ℓ ≠ 0 → (‖ℓ‖ : ℝ) ≤ csampQ β ε N ^ csampEtaStar β →
        ((calgNβ β : ℤ) ^ (csampM0 β ε N - csampB0 β ε N)) • k' +
          ℓ ᵥ* cnegW β (csampM0 β ε N) (cxfnwStar β ε N) ≠ 0 := by
  have hβ1 : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  have hlb : 0 < Real.log β := Real.log_pos hβ1
  have hν := csep_nu_pos hP hd
  have hν1 := csep_nu_le_one hP hd
  have hη0 := (csep_etaStar_pos hP hd).le
  have hdη := csep_d_etaStar_le hP hd
  have hd2 : (2 : ℝ) ≤ dimP β := by exact_mod_cast hd
  obtain ⟨c₁, C₁, C₂, hc₁, hC₁, hC₂, hcore⟩ := cxfnb_cent_core hP hd
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hF1⟩ := csep_exponents hP hd
  obtain ⟨N₁, hN₁⟩ := cxfnb_window_facts hP hd hε hεA 0
  obtain ⟨N₂, hN₂⟩ := cxfnb_scale hP hd hε hε1 0
  have ev := (eventually_ge_atTop (max N₁ N₂)).and
    (csamp_ev_mul_le (2 * (C₂ + C₁) / c₁) (p := 1 / 20) (q := 1 / 10) (by norm_num))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ev
  refine ⟨N₀, fun N hN k' hk' ℓ hℓ hℓQ => ?_⟩
  obtain ⟨hNm, e1⟩ := hN₀ N hN
  obtain ⟨-, hW1, -, -, -, hAH, hQ1, hQN, hN1⟩ := hN₁ N (le_trans (le_max_left _ _) hNm)
  obtain ⟨-, -, -, hS1, -, -⟩ := hN₂ N (le_trans (le_max_right _ _) hNm)
  have hN0 : 0 < N := by linarith
  set Q := csampQ β ε N with hQ
  have hQ0 : 0 < Q := by linarith
  have hb : csampB0 β ε N ≤ csampM0 β ε N := by
    unfold csampB0 csampM0
    exact Nat.mul_le_mul_right _ (by omega)
  refine hcore k' ℓ (csampM0 β ε N) (csampB0 β ε N) (cxfnwStar β ε N) hℓ hb ?_
  -- the sizes
  have hη1 : csampEtaStar β ≤ 1 := by nlinarith
  have hℓ1 : ‖ℓ‖ ≤ Q := hℓQ.trans (by
    calc Q ^ csampEtaStar β ≤ Q ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ1.le hη1
      _ = Q := Real.rpow_one Q)
  have hd1 : ((dimP β - 1 : ℕ) : ℝ) = (dimP β : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hℓd : ‖ℓ‖ ^ (dimP β - 1) ≤ Q := by
    have h1 : ‖ℓ‖ ^ (dimP β - 1) ≤ Q ^ (csampEtaStar β * ((dimP β - 1 : ℕ) : ℝ)) := by
      rw [Real.rpow_mul_natCast hQ0.le]
      exact pow_le_pow_left₀ (norm_nonneg _) hℓQ _
    refine h1.trans ?_
    calc Q ^ (csampEtaStar β * ((dimP β - 1 : ℕ) : ℝ)) ≤ Q ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hQ1.le (by rw [hd1]; nlinarith)
      _ = Q := Real.rpow_one Q
  have hQF1 : (1 : ℝ) ≤ Q ^ csampF1 β := one_le_pow₀ hQ1.le
  have hQF : Q ^ csampF1 β * Q ≤ N ^ (1 / 20 : ℝ) := by
    have e : Q ^ csampF1 β * Q = Q ^ (((csampF1 β + 1 : ℕ) : ℝ)) := by
      rw [Real.rpow_natCast]; ring
    rw [e]
    calc Q ^ (((csampF1 β + 1 : ℕ) : ℝ)) ≤ (N ^ ε) ^ (((csampF1 β + 1 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow hQ0.le hQN (by positivity)
      _ = N ^ (ε * ((csampF1 β : ℝ) + 1)) := by
          rw [← Real.rpow_mul hN0.le]; push_cast; ring_nf
      _ ≤ N ^ (1 / 20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hεF
  have hstar : N ^ (1 / 10 : ℝ) ≤ β ^ cxfnwStar β ε N := by
    have h1 : N ^ (1 / 10 : ℝ) ≤ N ^ (1 / (10 * csampNu β)) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith)
    refine h1.trans ?_
    rw [Real.rpow_def_of_pos hN0, ← Real.rpow_natCast, Real.rpow_def_of_pos hβ0]
    refine Real.exp_le_exp.2 ?_
    rw [mul_comm (Real.log β)]
    calc Real.log N * (1 / (10 * csampNu β)) = Real.log N / (10 * csampNu β) := by ring
      _ ≤ _ := hS1
  calc (C₂ * ‖k'‖ + C₁ * ‖ℓ‖) * ‖ℓ‖ ^ (dimP β - 1)
      ≤ ((C₂ + C₁) * Q ^ csampF1 β) * Q := by
        refine mul_le_mul ?_ hℓd (by positivity) (by positivity)
        have : ‖ℓ‖ ≤ Q ^ csampF1 β := hℓ1.trans (by
          calc Q = Q ^ 1 := (pow_one Q).symm
            _ ≤ Q ^ csampF1 β := pow_le_pow_right₀ hQ1.le hF1)
        nlinarith [norm_nonneg k', norm_nonneg ℓ]
    _ = (C₂ + C₁) * (Q ^ csampF1 β * Q) := by ring
    _ ≤ (C₂ + C₁) * N ^ (1 / 20 : ℝ) := mul_le_mul_of_nonneg_left hQF (by positivity)
    _ < c₁ * N ^ (1 / 10 : ℝ) := by
        have h2 : 2 * (C₂ + C₁) / c₁ * N ^ (1 / 20 : ℝ) ≤ N ^ (1 / 10 : ℝ) := e1
        rw [div_mul_eq_mul_div, div_le_iff₀ hc₁] at h2
        have : 0 < (C₂ + C₁) * N ^ (1 / 20 : ℝ) := by positivity
        linarith
    _ ≤ c₁ * β ^ cxfnwStar β ε N := mul_le_mul_of_nonneg_left hstar hc₁.le

end GelfondSarnak.PisotNumeration
