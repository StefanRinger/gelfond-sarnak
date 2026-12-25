import GelfondSarnak.PisotNumeration.CNegTRepI
import GelfondSarnak.PisotNumeration.CNegUSlope
import GelfondSarnak.PisotNumeration.CNegSRootI

/-!
# Case (B) sampling: the deep label and the negative frequencies

Paper, proof of Proposition `c:arithmetic-sampling`, case (B), paragraph "Terminal words and
the order of replacement": the deep label `J_-` and the lower bound of the negative frequencies
at the used negative labels, from `c:negative-frequency`.

* `cnegU4_freq_low`: from `c:negative-frequency` with `δ' = log(1/ρ)/(8A)`: if
  `Y^{−A} ≤ ρ^{JW}`, then `‖∑_{σ≠1} ξ(k)^σ β_σ^{j}‖ ≥ ρ^{JW} Y^{−1/8}` for all
  `(H_- − 1)W ≤ j ≤ JW` and `0 < |k| ≤ ⌈Q^{10}⌉` (for small `ε`, large `N`);
* `cnegU4_Jm`: the deep label `H_- ≤ J_- ≤ m` with `T ≤ ρ^{J_- W} Z ≤ T N^ε`, whenever
  `(1 + 4ε) log N ≤ log(Z/T) ≤ L_* ν log N`;
* `cnegU4_Wdec`, `cnegU4_Am`: the eventual conditions `2(2B_0M)^{d−1} < β^W` (decoding of the
  deep reading) and `A_1 ≤ H_-`;
* `cnegU4_final_I`: the final error bound of a Type I box.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Filter

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: c:negative-frequency at the negative labels: the lower bound `ρ^{JW} Y^{−1/8}`
for the negative frequencies at all used negative heights. -/
theorem cnegU4_freq_low (hP : IsPisot β) (hd : 2 ≤ dimP β)
    (hF : ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j →
      ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ Real.exp (η * j) →
        csampRho β ^ j * Real.exp (-(δ * j)) ≤ ‖cnegFreq β k j‖)
    {A : ℝ} (hA : 0 < A) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      ∀ (Y : ℝ) (J : ℕ), 1 ≤ Y → Y ^ (-A) ≤ csampRho β ^ (J * csampW β ε N) →
      ∀ jj : ℕ, (cnegHm β ε N - 1) * csampW β ε N ≤ jj → jj ≤ J * csampW β ε N →
      ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ (⌈csampQ β ε N ^ (10 : ℕ)⌉₊ : ℕ) →
        csampRho β ^ (J * csampW β ε N) * Y ^ (-(1 / 8 : ℝ)) ≤ ‖cnegFreq β k jj‖ := by
  have hρ0 := csep_rho_pos hP hd
  have hρ1 := csep_rho_lt_one hP hd
  have hlρ : 0 < Real.log (1 / csampRho β) :=
    Real.log_pos (by rw [lt_div_iff₀ hρ0]; linarith)
  set lρ := Real.log (1 / csampRho β) with hlρdef
  have hlogρ : Real.log (csampRho β) = -lρ := by rw [hlρdef, one_div, Real.log_inv, neg_neg]
  obtain ⟨η, hη, j₀, hj₀⟩ := hF (lρ / (8 * A)) (by positivity)
  refine ⟨η / (40 * lρ), by positivity, fun ε hε hεle => ?_⟩
  have hε20 : 20 * ε ≤ η / lρ := by
    rw [le_div_iff₀ (by positivity)] at hεle; rw [le_div_iff₀ hlρ]; nlinarith
  obtain ⟨N₁, hN₁1, hrho⟩ := cnegS_rho_pow_le hP hd hε
  obtain ⟨N₂, -, hpow⟩ := csmp3_pow_facts hP hε 0
  have ev := (eventually_ge_atTop (max (max N₁ N₂) (Real.exp (lρ * j₀ + 1)))).and
    (eventually_ge_atTop ((2 : ℝ) ^ (1 / (10 * ε))))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ev
  refine ⟨N₀, fun N hN Y J hY1 hYJ jj hjj1 hjj2 k hk hkQ => ?_⟩
  obtain ⟨hNm, hN2⟩ := hN₀ N hN
  have hNN₁ : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNm
  have hNN₂ : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNm
  have hN1 : 1 ≤ N := le_trans hN₁1 hNN₁
  have hN0 : 0 < N := by linarith
  obtain ⟨-, -, -, -, -, hQ1, hQN, -⟩ := hpow N hNN₂
  have hY0 : 0 < Y := by linarith
  -- `jj log(1/ρ) ≥ log N`
  have hρjj : csampRho β ^ jj ≤ N ^ (-1 : ℝ) :=
    (pow_le_pow_of_le_one hρ0.le hρ1.le hjj1).trans (hrho N hNN₁)
  have hjjlog : Real.log N ≤ jj * lρ := by
    have h := Real.log_le_log (pow_pos hρ0 _) hρjj
    rw [Real.log_pow, hlogρ, Real.log_rpow hN0] at h
    linarith
  -- `jj ≥ j₀`
  have hj₀jj : j₀ ≤ jj := by
    have h1 : lρ * j₀ + 1 ≤ Real.log N := by
      have := Real.log_le_log (Real.exp_pos _) (le_trans (le_max_right _ _) hNm)
      rwa [Real.log_exp] at this
    have h2 : (j₀ : ℝ) * lρ < jj * lρ := by linarith
    have h3 : (j₀ : ℝ) < jj := lt_of_mul_lt_mul_right h2 hlρ.le
    exact_mod_cast h3.le
  -- the frequency range
  have hkexp : (‖k‖ : ℝ) ≤ Real.exp (η * jj) := by
    have hQ0 : 0 < csampQ β ε N := by linarith
    have hc : ((⌈csampQ β ε N ^ (10 : ℕ)⌉₊ : ℕ) : ℝ) ≤ 2 * csampQ β ε N ^ 10 := by
      have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ csampQ β ε N ^ (10 : ℕ) by positivity)
      have h2 : (1 : ℝ) ≤ csampQ β ε N ^ (10 : ℕ) := one_le_pow₀ hQ1.le
      linarith
    have hQ10 : csampQ β ε N ^ 10 ≤ N ^ (10 * ε) := by
      calc csampQ β ε N ^ 10 ≤ (N ^ ε) ^ 10 := pow_le_pow_left₀ hQ0.le hQN 10
        _ = N ^ (10 * ε) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; ring_nf
    have h2 : (2 : ℝ) ≤ N ^ (10 * ε) := by
      have := Real.rpow_le_rpow (by positivity) hN2 (show (0 : ℝ) ≤ 10 * ε by positivity)
      rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel (by positivity),
        Real.rpow_one] at this
    have h3 : 2 * csampQ β ε N ^ 10 ≤ N ^ (20 * ε) := by
      calc 2 * csampQ β ε N ^ 10 ≤ N ^ (10 * ε) * N ^ (10 * ε) :=
            mul_le_mul h2 hQ10 (by positivity) (by positivity)
        _ = N ^ (20 * ε) := by rw [← Real.rpow_add hN0]; ring_nf
    have h4 : N ^ (20 * ε) ≤ Real.exp (η * jj) := by
      rw [Real.rpow_def_of_pos hN0]
      apply Real.exp_le_exp.mpr
      have hlN : 0 ≤ Real.log N := Real.log_nonneg hN1
      calc Real.log N * (20 * ε) ≤ (jj * lρ) * (η / lρ) :=
            mul_le_mul hjjlog hε20 (by positivity) (by positivity)
        _ = η * jj := by field_simp
    exact hkQ.trans (hc.trans (h3.trans h4))
  have hmain := hj₀ jj hj₀jj k hk hkexp
  refine le_trans ?_ hmain
  have h1 : csampRho β ^ (J * csampW β ε N) ≤ csampRho β ^ jj :=
    pow_le_pow_of_le_one hρ0.le hρ1.le hjj2
  have hJlog : ((J * csampW β ε N : ℕ) : ℝ) * lρ ≤ A * Real.log Y := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hY0 _) hYJ
    rw [Real.log_rpow hY0, Real.log_pow, hlogρ] at h
    linarith
  have h2 : Y ^ (-(1 / 8 : ℝ)) ≤ Real.exp (-(lρ / (8 * A) * jj)) := by
    rw [Real.rpow_def_of_pos hY0]
    apply Real.exp_le_exp.mpr
    have hjjr : (jj : ℝ) ≤ ((J * csampW β ε N : ℕ) : ℝ) := by exact_mod_cast hjj2
    have : lρ / (8 * A) * jj ≤ Real.log Y / 8 := by
      calc lρ / (8 * A) * jj ≤ lρ / (8 * A) * ((J * csampW β ε N : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hjjr (by positivity)
        _ = (((J * csampW β ε N : ℕ) : ℝ) * lρ) / (8 * A) := by ring
        _ ≤ (A * Real.log Y) / (8 * A) := div_le_div_of_nonneg_right hJlog (by positivity)
        _ = Real.log Y / 8 := by field_simp
    linarith
  exact mul_le_mul h1 h2 (Real.rpow_nonneg hY0.le _) (pow_nonneg hρ0.le _)

/-- Paper: c:arithmetic-sampling, case (B): the deep label `J_-` among the negative upper
labels with `T ≤ ρ^{J_- W} Z ≤ T N^ε`. -/
theorem cnegU4_Jm (hP : IsPisot β) (hd : 2 ≤ dimP β) {ε : ℝ} (hε : 0 < ε) (Lstar : ℝ) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ Z T : ℝ, 0 < T → 0 < Z →
      (1 + 4 * ε) * Real.log N ≤ Real.log (Z / T) →
      Real.log (Z / T) ≤ Lstar * csampNu β * Real.log N →
      ∃ J : ℕ, cnegHm β ε N ≤ J ∧ J ≤ csampUpperCount β Lstar ε N ∧
        T ≤ csampRho β ^ (J * csampW β ε N) * Z ∧
        csampRho β ^ (J * csampW β ε N) * Z ≤ T * N ^ ε := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  have hρ0 := csep_rho_pos hP hd
  have hρ1 := csep_rho_lt_one hP hd
  have hν := csep_nu_pos hP hd
  have hν1 := csep_nu_le_one hP hd
  obtain ⟨N₀, hN₀1, hpow⟩ := csmp3_pow_facts hP hε 0
  refine ⟨N₀, fun N hN Z T hT hZ hlo hup => ?_⟩
  obtain ⟨-, hW1, -, -, -, hQ1, hQN, -⟩ := hpow N hN
  have hN1 : 1 ≤ N := le_trans hN₀1 hN
  have hN0 : 0 < N := by linarith
  have hlβ : 0 < Real.log β := Real.log_pos hβ
  have hlρ : Real.log (1 / csampRho β) = csampNu β * Real.log β := by
    rw [csampNu, Real.logb, div_mul_cancel₀ _ hlβ.ne']
  have hlQ : Real.log (csampQ β ε N) = csampW β ε N * Real.log β := by
    rw [csampQ, Real.log_pow]
  have hQ0 : 0 < csampQ β ε N := by linarith
  have hlQ0 : 0 < Real.log (csampQ β ε N) := Real.log_pos hQ1
  have hx : Real.logb (csampQ β ε N) N * Real.log (csampQ β ε N) = Real.log N := by
    rw [Real.logb, div_mul_cancel₀ _ hlQ0.ne']
  have hlQe : Real.log (csampQ β ε N) ≤ ε * Real.log N := by
    have := Real.log_le_log hQ0 hQN; rwa [Real.log_rpow hN0] at this
  have hx0 : 0 ≤ Real.logb (csampQ β ε N) N := Real.logb_nonneg hQ1 hN1
  have hlρ0 : 0 < Real.log (1 / csampRho β) := by rw [hlρ]; positivity
  have hW0 : (0 : ℝ) ≤ csampW β ε N := Nat.cast_nonneg _
  obtain ⟨J, hJ1, hJ2, hJ3, hJ4⟩ := cnegT_Jm (H := cnegHm β ε N)
    (M := csampUpperCount β Lstar ε N) hρ0 hρ1 hW1 hT hZ (by
      rw [le_div_iff₀ hlρ0, hlρ]
      have hH : (cnegHm β ε N : ℝ) ≤ Real.logb (csampQ β ε N) N / csampNu β + 4 := by
        have := Nat.ceil_lt_add_one (div_nonneg hx0 hν.le)
        have e : (cnegHm β ε N : ℝ) =
            (⌈Real.logb (csampQ β ε N) N / csampNu β⌉₊ : ℝ) + 3 := by
          unfold cnegHm; push_cast; ring
        rw [e]; linarith
      have hlN : 0 ≤ Real.log N := Real.log_nonneg hN1
      push_cast
      calc (cnegHm β ε N : ℝ) * csampW β ε N * (csampNu β * Real.log β)
          ≤ (Real.logb (csampQ β ε N) N / csampNu β + 4) * csampW β ε N *
              (csampNu β * Real.log β) := by gcongr
        _ = Real.logb (csampQ β ε N) N * Real.log (csampQ β ε N) +
              4 * csampNu β * Real.log (csampQ β ε N) := by rw [hlQ]; field_simp
        _ ≤ Real.log N + 4 * 1 * (ε * Real.log N) := by
            rw [hx]; gcongr
        _ = (1 + 4 * ε) * Real.log N := by ring
        _ ≤ _ := hlo) (by
      rw [div_le_iff₀ hlρ0, hlρ]
      have hU : Lstar * Real.logb (csampQ β ε N) N ≤ (csampUpperCount β Lstar ε N : ℝ) :=
        Nat.le_ceil _
      calc Real.log (Z / T) ≤ Lstar * csampNu β * Real.log N := hup
        _ = Lstar * Real.logb (csampQ β ε N) N * (csampW β ε N * (csampNu β * Real.log β)) := by
            rw [← hx, hlQ]; ring
        _ ≤ (csampUpperCount β Lstar ε N : ℝ) * (csampW β ε N * (csampNu β * Real.log β)) :=
            mul_le_mul_of_nonneg_right hU (by positivity)
        _ = ((csampUpperCount β Lstar ε N * csampW β ε N : ℕ) : ℝ) *
              (csampNu β * Real.log β) := by push_cast; ring)
  refine ⟨J, hJ1, hJ2, hJ3, hJ4.trans (mul_le_mul_of_nonneg_left ?_ hT.le)⟩
  have h1 : (1 / csampRho β) ^ csampW β ε N =
      Real.exp (csampW β ε N * Real.log (1 / csampRho β)) := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  have h2 : csampQ β ε N = Real.exp (Real.log (csampQ β ε N)) := (Real.exp_log hQ0).symm
  have h3 : (1 / csampRho β) ^ csampW β ε N ≤ csampQ β ε N := by
    rw [h1, h2]
    apply Real.exp_le_exp.mpr
    rw [hlρ, hlQ]
    have : csampNu β * Real.log β ≤ Real.log β := by nlinarith
    exact mul_le_mul_of_nonneg_left this hW0
  exact h3.trans hQN

/-- `2 (2 B_0 M)^{d−1} < β^W` for large `N` (the decoding condition of the deep reading). -/
theorem cnegU4_Wdec (hP : IsPisot β) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      2 * (2 * cnegSB0 β * cnegSPowM β) ^ (dimP β - 1) < β ^ csampW β ε N := by
  obtain ⟨Wmin, hWmin⟩ := pow_unbounded_of_one_lt (2 * (2 * cnegSB0 β * cnegSPowM β) ^
    (dimP β - 1)) hP.2.1
  obtain ⟨N₀, -, h⟩ := csmp3_scale hP hε Wmin
  refine ⟨N₀, fun N hN => hWmin.trans_le (pow_le_pow_right₀ hP.2.1.le (h N hN).1)⟩

/-- `A_1 ≤ H_-` for small `ε` and large `N`. -/
theorem cnegU4_Am (hP : IsPisot β) (hd : 2 ≤ dimP β) {ε : ℝ} (hε : 0 < ε)
    (hεA : ε * (10 * ((csampA1 β : ℝ) + 1)) ≤ 1) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → csampA1 β ≤ cnegHm β ε N := by
  obtain ⟨N₀, -, h⟩ := cloc_scale hP hε 1 le_rfl
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, hlo, -⟩ := h N hN
  have hν := csep_nu_pos hP hd
  have hν1 := csep_nu_le_one hP hd
  have hA : (csampA1 β : ℝ) ≤ 1 / ε := by
    rw [le_div_iff₀ hε]; nlinarith
  have h1 : 1 / ε ≤ Real.logb (csampQ β ε N) N / csampNu β := by
    rw [le_div_iff₀ hν]
    have : 1 / ε * csampNu β ≤ 1 / ε := by
      have : 0 < 1 / ε := by positivity
      nlinarith
    linarith
  have h2 : Real.logb (csampQ β ε N) N / csampNu β ≤
      (⌈Real.logb (csampQ β ε N) N / csampNu β⌉₊ : ℝ) := Nat.le_ceil _
  have h3 : (csampA1 β : ℝ) ≤ (cnegHm β ε N : ℝ) := by
    unfold cnegHm; push_cast; linarith
  exact_mod_cast h3

omit [Fact (IsIntegral ℤ β)] in
/-- The two logarithmic conditions of `cnegU4_Jm` for `Z = X^s`, `T = Y^{1/4}`, `N = Y^ζ`. -/
theorem cnegU4_Jm_logs {X Y ζ ε Lν : ℝ} {s : ℕ} (hs : 1 ≤ s) (hY1 : 1 ≤ Y) (hYX : Y ≤ X)
    (hXY2 : X ≤ Y ^ 2) (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1 / 100) (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 100)
    (hLs : 2 * (s : ℝ) ≤ Lν * ζ) :
    (1 + 4 * ε) * Real.log (Y ^ ζ) ≤ Real.log (X ^ s / Y ^ (1 / 4 : ℝ)) ∧
      Real.log (X ^ s / Y ^ (1 / 4 : ℝ)) ≤ Lν * Real.log (Y ^ ζ) := by
  have hY0 : 0 < Y := lt_of_lt_of_le one_pos hY1
  have hX0 : 0 < X := lt_of_lt_of_le hY0 hYX
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have e1 : Real.log (X ^ s / Y ^ (1 / 4 : ℝ)) = s * Real.log X - 1 / 4 * Real.log Y := by
    rw [Real.log_div (pow_pos hX0 _).ne' (Real.rpow_pos_of_pos hY0 _).ne', Real.log_pow,
      Real.log_rpow hY0]
  have e2 : Real.log (Y ^ ζ) = ζ * Real.log Y := Real.log_rpow hY0 _
  have hlY : 0 ≤ Real.log Y := Real.log_nonneg hY1
  have hlYX : Real.log Y ≤ Real.log X := Real.log_le_log hY0 hYX
  have hlX2 : Real.log X ≤ 2 * Real.log Y := by
    have := Real.log_le_log hX0 hXY2
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  rw [e1, e2]
  constructor
  · have h1 : (1 + 4 * ε) * ζ ≤ 3 / 4 := by
      have : (1 + 4 * ε) * ζ ≤ 2 * (1 / 100) :=
        mul_le_mul (by linarith) hζ1 hζ0.le (by norm_num)
      linarith
    have h2 : (1 + 4 * ε) * ζ * Real.log Y ≤ 3 / 4 * Real.log Y :=
      mul_le_mul_of_nonneg_right h1 hlY
    have h3 : Real.log X ≤ s * Real.log X := le_mul_of_one_le_left (hlY.trans hlYX) hs1
    nlinarith
  · have h1 : (s : ℝ) * Real.log X ≤ s * (2 * Real.log Y) :=
      mul_le_mul_of_nonneg_left hlX2 (by linarith)
    have h2 : 2 * (s : ℝ) * Real.log Y ≤ Lν * ζ * Real.log Y := mul_le_mul_of_nonneg_right hLs hlY
    nlinarith

omit [Fact (IsIntegral ℤ β)] in
/-- `Y^{−2s} ≤ ρ^{J W}` from `Y^{1/4} ≤ ρ^{JW} X^s` and `X ≤ Y²`. -/
theorem cnegU4_rhoJ_low {ρJ X Y : ℝ} {s : ℕ} (hY1 : 1 ≤ Y) (hX0 : 0 < X) (hXY2 : X ≤ Y ^ 2)
    (hρ : 0 ≤ ρJ) (hlo : Y ^ (1 / 4 : ℝ) ≤ ρJ * X ^ s) : Y ^ (-(2 * (s : ℝ))) ≤ ρJ := by
  have hY0 : 0 < Y := lt_of_lt_of_le one_pos hY1
  have h1 : (1 : ℝ) ≤ Y ^ (1 / 4 : ℝ) := Real.one_le_rpow hY1 (by norm_num)
  have h2 : X ^ s ≤ (Y ^ 2) ^ s := pow_le_pow_left₀ hX0.le hXY2 s
  have e : Y ^ (2 * (s : ℝ)) = (Y ^ 2) ^ s := by
    rw [show (2 * (s : ℝ)) = ((2 * s : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, pow_mul]
  have hpos : 0 < (Y ^ 2) ^ s := by positivity
  rw [Real.rpow_neg hY0.le, e, inv_eq_one_div, div_le_iff₀ hpos]
  calc (1 : ℝ) ≤ ρJ * X ^ s := h1.trans hlo
    _ ≤ ρJ * (Y ^ 2) ^ s := mul_le_mul_of_nonneg_left h2 hρ

omit [Fact (IsIntegral ℤ β)] in
/-- The size condition `2 Q^{10} M N^{−1} (a N^{1/1000}) ≤ (2Y)^{−ζ/4}` for large `N`. -/
theorem cnegU4_big4 {Q N Y M a ε ζ : ℝ} (hY1 : 1 ≤ Y) (hN : N = Y ^ ζ) (hζ0 : 0 < ζ)
    (hζ1 : ζ ≤ 1) (hε1 : ε ≤ 1 / 100) (hQ0 : 0 ≤ Q) (hQN : Q ≤ N ^ ε)
    (hM : 0 ≤ M) (ha : 0 ≤ a) (hbig : (4 * M * a) ^ 2 ≤ N) :
    2 * Q ^ 10 * M * N ^ (-1 : ℝ) * (a * N ^ (1 / 1000 : ℝ)) ≤ (2 * Y) ^ (-(ζ / 4)) := by
  have hY0 : 0 < Y := lt_of_lt_of_le one_pos hY1
  have hN1 : 1 ≤ N := hN ▸ Real.one_le_rpow hY1 hζ0.le
  have hN0 : 0 < N := lt_of_lt_of_le one_pos hN1
  have hQ10 : Q ^ 10 ≤ N ^ (1 / 10 : ℝ) := by
    calc Q ^ 10 ≤ (N ^ ε) ^ 10 := pow_le_pow_left₀ hQ0 hQN 10
      _ = N ^ (10 * ε) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; ring_nf
      _ ≤ N ^ (1 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hMa : 4 * M * a ≤ N ^ (1 / 2 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hbig (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show ((2 : ℕ) : ℝ) * (1 / 2) = 1
      by norm_num, Real.rpow_one] at h
  have e1 : 2 * Q ^ 10 * M * N ^ (-1 : ℝ) * (a * N ^ (1 / 1000 : ℝ)) =
      (4 * M * a) * Q ^ 10 * (N ^ (-1 : ℝ) * N ^ (1 / 1000 : ℝ)) / 2 := by ring
  have e2 : N ^ (-1 : ℝ) * N ^ (1 / 1000 : ℝ) = N ^ (-(999 / 1000) : ℝ) := by
    rw [← Real.rpow_add hN0]; norm_num
  have hpN : 0 ≤ N ^ (-(999 / 1000) : ℝ) := Real.rpow_nonneg hN0.le _
  have h3 : (4 * M * a) * Q ^ 10 * N ^ (-(999 / 1000) : ℝ) ≤
      N ^ (1 / 2 : ℝ) * N ^ (1 / 10 : ℝ) * N ^ (-(999 / 1000) : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul hMa hQ10 (by positivity) (by positivity)) hpN
  have e3 : N ^ (1 / 2 : ℝ) * N ^ (1 / 10 : ℝ) * N ^ (-(999 / 1000) : ℝ) =
      N ^ (-(399 / 1000) : ℝ) := by
    rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; norm_num
  have h4 : N ^ (-(399 / 1000) : ℝ) ≤ N ^ (-(1 / 4) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have e4 : (2 * Y) ^ (-(ζ / 4)) = 2 ^ (-(ζ / 4)) * N ^ (-(1 / 4) : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hY0.le, hN, ← Real.rpow_mul hY0.le]; ring_nf
  have h5 : (1 / 2 : ℝ) ≤ 2 ^ (-(ζ / 4)) := by
    have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
      (show (-1 : ℝ) ≤ -(ζ / 4) by linarith)
    rwa [Real.rpow_neg_one, ← one_div] at this
  rw [e1, e2, e4]
  have hp4 : 0 ≤ N ^ (-(1 / 4) : ℝ) := Real.rpow_nonneg hN0.le _
  have h6 : N ^ (-(1 / 4) : ℝ) / 2 ≤ 2 ^ (-(ζ / 4)) * N ^ (-(1 / 4) : ℝ) := by
    nlinarith
  calc (4 * M * a) * Q ^ 10 * N ^ (-(999 / 1000) : ℝ) / 2 ≤ N ^ (-(1 / 4) : ℝ) / 2 := by
        rw [e3] at h3; linarith
    _ ≤ _ := h6

/-- The final error of a Type I box in case (B). -/
theorem cnegU4_final_I {Y N Cbox C2 C2N C3 C4 cerr a b bN ζ : ℝ} (hY1 : 1 ≤ Y)
    (hN : N = Y ^ ζ) (hCbox : 0 ≤ Cbox) (hC2 : 0 ≤ C2) (hC2N : 0 ≤ C2N) (hC3 : 0 ≤ C3)
    (hC4 : 0 ≤ C4) (h1 : cerr ≤ 2 * ζ) (h2 : cerr ≤ a) (h3 : cerr ≤ b) (h3N : cerr ≤ bN)
    (h4 : cerr ≤ 1 / 2) :
    Cbox * N ^ (-2 : ℝ) + C2 * (Y ^ (-a) + Y ^ (-b)) + C2N * (Y ^ (-a) + Y ^ (-bN)) +
        C3 * Y ^ (-(1 / 2 : ℝ)) + C4 * Y ^ (-(1 / 2 : ℝ)) + 1 / Y ≤
      (Cbox + 2 * C2 + 2 * C2N + C3 + C4 + 3) * Y ^ (-cerr) := by
  have hY0 : 0 < Y := lt_of_lt_of_le one_pos hY1
  have e1 : N ^ (-2 : ℝ) ≤ Y ^ (-cerr) := by
    rw [hN, ← Real.rpow_mul hY0.le]
    exact Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
  have e2 : Y ^ (-a) ≤ Y ^ (-cerr) := csmp4_rpow_le_rpow_neg hY1 h2
  have e3 : Y ^ (-b) ≤ Y ^ (-cerr) := csmp4_rpow_le_rpow_neg hY1 h3
  have e3N : Y ^ (-bN) ≤ Y ^ (-cerr) := csmp4_rpow_le_rpow_neg hY1 h3N
  have e4 : Y ^ (-(1 / 2 : ℝ)) ≤ Y ^ (-cerr) := csmp4_rpow_le_rpow_neg hY1 h4
  have e5 : 1 / Y ≤ Y ^ (-cerr) := by
    have : 1 / Y = Y ^ (-(1 : ℝ)) := by rw [Real.rpow_neg_one, one_div]
    rw [this]; exact csmp4_rpow_le_rpow_neg hY1 (by linarith)
  have hp : 0 ≤ Y ^ (-cerr) := Real.rpow_nonneg hY0.le _
  have f1 := mul_le_mul_of_nonneg_left e1 hCbox
  have f2 := mul_le_mul_of_nonneg_left (add_le_add e2 e3) hC2
  have f2N := mul_le_mul_of_nonneg_left (add_le_add e2 e3N) hC2N
  have f3 := mul_le_mul_of_nonneg_left e4 hC3
  have f4 := mul_le_mul_of_nonneg_left e4 hC4
  nlinarith

end GelfondSarnak.PisotNumeration
