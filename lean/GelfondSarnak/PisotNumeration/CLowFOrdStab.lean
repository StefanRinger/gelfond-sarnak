import GelfondSarnak.PisotNumeration.CLowFOrdLaw
import GelfondSarnak.PisotNumeration.CLowOrd

/-!
# Stability of a discarded ordinary window, numerically

Paper, c:pisot-lower-elimination (proof): "In an ordinary window seek a marker with `h ≤ l`,
`l + J_0 ≤ h + u_0`. Lemma c:separated-trials and the individual Fourier estimates give a
missing-marker probability `O(Q^{-c_2})`. … Pull them back to height `h + u_0` and cover them by
boxes of denominator `⌈Q^5⌉`. … Summing over `O(W)` candidate markers still gives
`O(Q^{-c_3})`, uniformly in the chosen draws and in every other fixed shift of `t`."

`clowF_ord_stab`: there is a ladder box size `c₀ > 0` such that, for large `W`, for every
discarded window `r` with the individual test (b), every argument with `c:pisot-affine`, every
shift `σ` with `|σ| + M + 1 ≤ 2T` and every pair of draws in the ladder box, the window of the
shifted argument changes for at most a proportion `C Q^{-κ}` of `t ∈ [1, T]`. The parameters:
trials `clowTrials G u_0` (`u_0 = ⌊W/10⌋`), reading depth `u_0 + W`, strips
`τ₁ = β^{u_0+W}(2c₀ S_β β^{-J} + N^{-5} S_β)`, `τ₂ = τ₁ + β^{u_0+W} S_β/N_g`, grid
`N_g = ⌈Q^5⌉`, resonances through `K = ⌊Q^{200d}⌋`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak GelfondSarnak.Pisot MeasureTheory Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The grid cost of the linear-flow discrepancy with `N_g = ⌈Q^e⌉` cells per side in `n`
dimensions, resonances through `K = ⌊Q^k⌋`, gap `Q^{-g}` and `T ≥ Q^F`: at most `2 Q^{-1}` for
large `W`, if `en + 2 ≤ k/2` and `en + 2nk + g + 2 ≤ F`. -/
theorem clowF_grid_cost (hβ : 1 < β) (e k n : ℕ) (g F : ℝ) (hn : 1 ≤ n)
    (h1 : (e : ℝ) * n + 2 ≤ k / 2) (h2 : (e : ℝ) * n + 2 * n * k + g + 2 ≤ F) :
    ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W → ∀ T : ℕ, ((β : ℝ) ^ W) ^ F ≤ T →
      (⌈((β : ℝ) ^ W) ^ e⌉₊ : ℝ) ^ n * (18 * (n : ℝ) / Real.sqrt ((⌊((β : ℝ) ^ W) ^ k⌋₊ : ℝ) + 1) +
        ((⌊((β : ℝ) ^ W) ^ k⌋₊ : ℝ) + 1) ^ (2 * n) / (((β : ℝ) ^ W) ^ (-g) * T)) ≤
        2 * ((β : ℝ) ^ W) ^ (-1 : ℝ) := by
  obtain ⟨W₁, hW₁⟩ := clowF_absorb_const hβ (18 * n * 2 ^ n + 8 ^ n) (show (0 : ℝ) < 1 by norm_num)
  refine ⟨W₁, fun W hW T hT => ?_⟩
  have hab := hW₁ W hW
  rw [Real.rpow_one] at hab
  set Q := (β : ℝ) ^ W with hQ
  have hQ1 : 1 ≤ Q := clowF_Q_ge_one hβ W
  have hQ0 : 0 < Q := by linarith
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  -- the grid size
  have hQe1 : (1 : ℝ) ≤ Q ^ e := one_le_pow₀ hQ1
  have hNg : (⌈Q ^ e⌉₊ : ℝ) ≤ 2 * Q ^ e := by
    have := Nat.ceil_lt_add_one (show 0 ≤ Q ^ e by linarith); linarith
  have hNgn : (⌈Q ^ e⌉₊ : ℝ) ^ n ≤ 2 ^ n * Q ^ ((e : ℝ) * n) := by
    calc (⌈Q ^ e⌉₊ : ℝ) ^ n ≤ (2 * Q ^ e) ^ n := pow_le_pow_left₀ (by positivity) hNg _
      _ = 2 ^ n * Q ^ ((e : ℝ) * n) := by
          rw [mul_pow, ← pow_mul, ← Real.rpow_natCast Q (e * n)]; push_cast; ring_nf
  -- the resonance bound
  set K := ⌊Q ^ k⌋₊ with hK
  have hQk1 : (1 : ℝ) ≤ Q ^ k := one_le_pow₀ hQ1
  have hK1 : Q ^ k < (K : ℝ) + 1 := Nat.lt_floor_add_one _
  have hK2 : (K : ℝ) + 1 ≤ 2 * Q ^ k := by have := Nat.floor_le (show 0 ≤ Q ^ k by linarith); linarith
  have hsq : Q ^ ((k : ℝ) / 2) ≤ Real.sqrt ((K : ℝ) + 1) := by
    rw [show Q ^ ((k : ℝ) / 2) = Real.sqrt (Q ^ k) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hQ0.le]; ring_nf]
    exact Real.sqrt_le_sqrt hK1.le
  have hT0 : (0 : ℝ) < T := lt_of_lt_of_le (Real.rpow_pos_of_pos hQ0 _) hT
  have hgT : Q ^ (F - g) ≤ Q ^ (-g) * T := by
    calc Q ^ (F - g) = Q ^ (-g) * Q ^ F := by rw [clowF_rpow_mul hQ0]; ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left hT (Real.rpow_nonneg hQ0.le _)
  have hpos1 : 0 < Q ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos hQ0 _
  have hpos2 : 0 < Q ^ (F - g) := Real.rpow_pos_of_pos hQ0 _
  have hterm1 : 18 * (n : ℝ) / Real.sqrt ((K : ℝ) + 1) ≤ 18 * n * Q ^ (-((k : ℝ) / 2)) := by
    rw [Real.rpow_neg hQ0.le, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity) hpos1 hsq
  have hterm2 : ((K : ℝ) + 1) ^ (2 * n) / (Q ^ (-g) * T) ≤
      4 ^ n * Q ^ ((2 * n * k : ℝ) - (F - g)) := by
    have hKp : ((K : ℝ) + 1) ^ (2 * n) ≤ 4 ^ n * Q ^ ((2 * n * k : ℝ)) := by
      calc ((K : ℝ) + 1) ^ (2 * n) ≤ (2 * Q ^ k) ^ (2 * n) := pow_le_pow_left₀ (by positivity) hK2 _
        _ = 4 ^ n * Q ^ ((2 * n * k : ℝ)) := by
            rw [mul_pow, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, ← pow_mul,
              ← Real.rpow_natCast Q (k * (2 * n))]; push_cast; ring_nf
    calc ((K : ℝ) + 1) ^ (2 * n) / (Q ^ (-g) * T) ≤ 4 ^ n * Q ^ ((2 * n * k : ℝ)) / Q ^ (F - g) :=
          div_le_div₀ (by positivity) hKp hpos2 hgT
      _ = 4 ^ n * Q ^ ((2 * n * k : ℝ) - (F - g)) := by
          rw [mul_div_assoc, ← Real.rpow_sub hQ0]
  have hQpos : 0 < Q ^ ((e : ℝ) * n) := Real.rpow_pos_of_pos hQ0 _
  calc (⌈Q ^ e⌉₊ : ℝ) ^ n * (18 * (n : ℝ) / Real.sqrt ((K : ℝ) + 1) +
        ((K : ℝ) + 1) ^ (2 * n) / (Q ^ (-g) * T))
      ≤ 2 ^ n * Q ^ ((e : ℝ) * n) * (18 * n * Q ^ (-((k : ℝ) / 2)) +
          4 ^ n * Q ^ ((2 * n * k : ℝ) - (F - g))) := by
        gcongr
    _ = 18 * n * 2 ^ n * Q ^ ((e : ℝ) * n + -((k : ℝ) / 2)) +
          8 ^ n * Q ^ ((e : ℝ) * n + ((2 * n * k : ℝ) - (F - g))) := by
        rw [← clowF_rpow_mul hQ0, ← clowF_rpow_mul hQ0,
          show (8 : ℝ) ^ n = 2 ^ n * 4 ^ n by rw [← mul_pow]; norm_num]
        ring
    _ ≤ 18 * n * 2 ^ n * Q ^ (-2 : ℝ) + 8 ^ n * Q ^ (-2 : ℝ) := by
        have e1 : (e : ℝ) * n + -((k : ℝ) / 2) ≤ -2 := by linarith
        have e2 : (e : ℝ) * n + ((2 * n * k : ℝ) - (F - g)) ≤ -2 := by linarith
        exact add_le_add (mul_le_mul_of_nonneg_left (clowF_rpow_mono hQ1 e1) (by positivity))
          (mul_le_mul_of_nonneg_left (clowF_rpow_mono hQ1 e2) (by positivity))
    _ = (18 * n * 2 ^ n + 8 ^ n) * Q ^ (-1 : ℝ) * Q ^ (-1 : ℝ) := by
        rw [mul_assoc _ (Q ^ (-1 : ℝ)), clowF_rpow_mul hQ0]; norm_num; ring
    _ ≤ Q * Q ^ (-1 : ℝ) * Q ^ (-1 : ℝ) := by gcongr
    _ ≤ 2 * Q ^ (-1 : ℝ) := by
        rw [show Q * Q ^ (-1 : ℝ) = 1 by rw [Real.rpow_neg_one, mul_inv_cancel₀ hQ0.ne']]
        have : 0 ≤ Q ^ (-1 : ℝ) := Real.rpow_nonneg hQ0.le _
        linarith

set_option maxHeartbeats 1000000 in
/-- Paper, c:pisot-lower-elimination (proof): stability of a discarded ordinary window along the
affine arguments, for draws in the ladder box. -/
theorem clowF_ord_stab (hP : IsPisot β) (hd : 2 ≤ dimP β) (mk : CLowMarker β) (c : Fld β)
    (hc : 0 < (c : ℝ)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ κ C : ℝ, 0 < κ ∧ ∃ W₀ : ℕ, ∀ ε N : ℝ, W₀ ≤ csampW β ε N → 1 ≤ N →
      N ^ (-5 : ℝ) ≤ csampQ β ε N ^ (-(csampF2 β : ℝ)) →
      ∀ (vel : Fin (dimP β - 1) → ℝ) (arg : ℤ → ℝ), CLocAffine c ε N vel arg →
      ∀ r : ℕ, 1 ≤ r → r * csampW β ε N + csampU0 β ε N ≤ csampM0 β ε N →
      (∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ csampQ β ε N ^ (200 * dimP β) →
        csampQ β ε N ^ (-(10 * (dimP β : ℝ) * csampF1 β)) ≤
          dZ (dotR k (csampWv β c (csampM0 β ε N) (r * csampW β ε N + csampU0 β ε N) vel))) →
      ∀ σ : ℤ, |(σ : ℝ)| + ((clowFm β (csampW β ε N) + 1 : ℕ) : ℝ) + 1 ≤
        2 * (csampT β ε N : ℝ) →
      ∀ x : Fin (clowFm β (csampW β ε N) + 1) × Fin (clowFm β (csampW β ε N) + 1),
        x ∈ clowFOrdLoc c₀ (csampW β ε N)
          (csampWv β c (csampM0 β ε N) (r * csampW β ε N + csampU0 β ε N) vel) →
        (csampT β ε N : ℝ)⁻¹ * ((range (csampT β ε N)).filter fun n : ℕ =>
          clocWord β (arg (1 + n + σ) / (c : ℝ)) (r * csampW β ε N) (csampW β ε N) ≠
          clocWord β (arg (1 + n + σ + drawDifference x) / (c : ℝ)) (r * csampW β ε N)
            (csampW β ε N)).card ≤ C * csampQ β ε N ^ (-κ) := by
  classical
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  obtain ⟨hA, hB1, hF1, hF2, hη, hη1, hd2⟩ := clowF_exps hP hd
  have hF1p : (1 : ℝ) ≤ csampF1 β := by rw [hF1, hB1]; nlinarith
  have hF2ge : (25 : ℝ) ≤ csampF2 β := by rw [hF2]; nlinarith
  obtain ⟨C₁, hC₁, hlad⟩ := clow_pair_ladder hP
  obtain ⟨CA, hCA, hAb⟩ := ctorTor_Amul_iter_bound hP
  obtain ⟨G, hG1, cb, Cb, Cs, hcb, hCb, hCs, ub, hbad⟩ := clow_bad_volume hP mk
  obtain ⟨Sβ, hSβ⟩ : ∃ S : ℝ, (∑ k : Fin (dimP β), β ^ (k : ℕ)) = S := ⟨_, rfl⟩
  have hSβ0 : 0 < Sβ := hSβ ▸ Finset.sum_pos (fun k _ => pow_pos hβ0 _)
    (Finset.univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩)
  have hε0 := mk.ε_pos
  have hε4 := mk.ε_le
  obtain ⟨c₀, hc₀⟩ : ∃ c : ℝ, c = min (1 / (8 * C₁)) (mk.ε / 16) := ⟨_, rfl⟩
  have hc₀a : c₀ ≤ 1 / (8 * C₁) := hc₀ ▸ min_le_left _ _
  have hc₀b : c₀ ≤ mk.ε / 16 := hc₀ ▸ min_le_right _ _
  have hc₀0 : 0 < c₀ := hc₀ ▸ lt_min (by positivity) (by linarith)
  have hc₀1 : C₁ * (2 * c₀) < 1 / 2 := by
    have : C₁ * c₀ ≤ 1 / 8 := by
      calc C₁ * c₀ ≤ C₁ * (1 / (8 * C₁)) := mul_le_mul_of_nonneg_left hc₀a hC₁.le
        _ = 1 / 8 := by field_simp
    linarith
  have hc₀2 : 2 * c₀ < 1 / 2 := by linarith
  have hd0 : (0 : ℝ) < dimP β := by linarith
  have hdn : (1 : ℕ) ≤ dimP β := by omega
  obtain ⟨W₁, hW₁⟩ := clowF_grid_cost hβ 5 (200 * dimP β) (dimP β)
    (10 * (dimP β : ℝ) * csampF1 β) (csampF2 β) hdn (by push_cast; nlinarith)
    (by rw [hF2]; push_cast; nlinarith)
  obtain ⟨W₂, hW₂⟩ := clowF_absorb_const hβ (16 * dimP β * CA / mk.ε) (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨W₃, hW₃⟩ := clowF_absorb hβ (Cs * (2 * c₀ * Sβ + 2 * Sβ)) 1
    (show (0 : ℝ) < 1 / 40 by norm_num)
  refine ⟨c₀, hc₀0, min (cb / 20) (1 / 40), Cb + 3, lt_min (by positivity) (by norm_num),
    max (max W₁ W₂) (max W₃ (max (10 * ub) (20 * mk.J₀ + 20))), ?_⟩
  intro ε N hW hN1 hN5 vel arg haff r hr hlev htest σ hσ x hx
  have hWa : W₁ ≤ csampW β ε N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hW
  have hWb : W₂ ≤ csampW β ε N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hW
  have hWc : W₃ ≤ csampW β ε N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hW
  have hWd : 10 * ub ≤ csampW β ε N :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hW
  have hWe : 20 * mk.J₀ + 20 ≤ csampW β ε N :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hW
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, csampQ β ε N = Q := ⟨_, rfl⟩
  have hQW : (β : ℝ) ^ csampW β ε N = Q := hQdef
  rw [hQdef] at htest hN5 ⊢
  have hQ1 : 1 ≤ Q := hQW ▸ clowF_Q_ge_one hβ _
  have hQ0 : 0 < Q := by linarith
  obtain ⟨u₀, hu₀⟩ : ∃ u : ℕ, csampU0 β ε N = u := ⟨_, rfl⟩
  rw [hu₀] at hlev htest hx
  have hu₀W : u₀ = csampW β ε N / 10 := hu₀.symm
  have hu₀ub : ub ≤ u₀ := by rw [hu₀W]; omega
  have hu₀r : (csampW β ε N : ℝ) / 20 ≤ u₀ := by
    have : (csampW β ε N : ℝ) ≤ 10 * u₀ + 9 := by
      rw [hu₀W]; exact_mod_cast (by omega : csampW β ε N ≤ 10 * (csampW β ε N / 10) + 9)
    have hW20 : (20 : ℝ) ≤ csampW β ε N := by exact_mod_cast (by omega : 20 ≤ csampW β ε N)
    linarith
  have hu₀le : (u₀ : ℝ) ≤ csampW β ε N / 10 := by
    rw [hu₀W]
    have := Nat.div_mul_le_self (csampW β ε N) 10
    have : ((csampW β ε N / 10 : ℕ) : ℝ) * 10 ≤ csampW β ε N := by exact_mod_cast this
    linarith
  obtain ⟨J, hJdef⟩ : ∃ J : ℕ, clowFJ (csampW β ε N) = J := ⟨_, rfl⟩
  have hJu : J = (u₀ + csampW β ε N) + u₀ := by rw [← hJdef, clowFJ, hu₀W]; ring
  obtain ⟨α, hα⟩ : ∃ α : Fin (dimP β) → ℝ,
      csampWv β c (csampM0 β ε N) (r * csampW β ε N + u₀) vel = α := ⟨_, rfl⟩
  rw [hα] at htest hx
  obtain ⟨Ng, hNg⟩ : ∃ n : ℕ, ⌈((β : ℝ) ^ csampW β ε N) ^ 5⌉₊ = n := ⟨_, rfl⟩
  have hNgQ : Q ^ 5 ≤ (Ng : ℝ) := by rw [← hNg, ← hQW]; exact Nat.le_ceil _
  have hQ5 : 0 < Q ^ 5 := pow_pos hQ0 _
  have hNgr : (0 : ℝ) < Ng := lt_of_lt_of_le hQ5 hNgQ
  have hNg0 : 0 < Ng := by exact_mod_cast hNgr
  have hNg5 : 1 / (Ng : ℝ) ≤ Q ^ (-5 : ℝ) := by
    rw [Real.rpow_neg hQ0.le, one_div, show Q ^ (5 : ℝ) = Q ^ (5 : ℕ) by norm_cast]
    exact inv_anti₀ hQ5 hNgQ
  obtain ⟨K, hK⟩ : ∃ n : ℕ, ⌊((β : ℝ) ^ csampW β ε N) ^ (200 * dimP β)⌋₊ = n := ⟨_, rfl⟩
  obtain ⟨δr, hδr⟩ : ∃ t : ℝ, Q ^ (-(10 * (dimP β : ℝ) * csampF1 β)) = t := ⟨_, rfl⟩
  rw [hδr] at htest
  have hδr0 : 0 < δr := hδr ▸ Real.rpow_pos_of_pos hQ0 _
  have hN50 : 0 ≤ N ^ (-5 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hc₀S : 0 ≤ 2 * c₀ * Sβ := mul_nonneg (mul_nonneg zero_le_two hc₀0.le) hSβ0.le
  have hbuWp : (0 : ℝ) ≤ β ^ (u₀ + csampW β ε N) := pow_nonneg hβ0.le _
  obtain ⟨τ₁, hτ₁⟩ : ∃ τ : ℝ,
      τ = β ^ (u₀ + csampW β ε N) * (2 * c₀ * Sβ / β ^ J + N ^ (-5 : ℝ) * Sβ) := ⟨_, rfl⟩
  obtain ⟨τ₂, hτ₂⟩ : ∃ τ : ℝ, τ = τ₁ + β ^ (u₀ + csampW β ε N) * (1 / Ng * Sβ) := ⟨_, rfl⟩
  have hτ₁0 : 0 ≤ τ₁ := by
    rw [hτ₁]
    exact mul_nonneg hbuWp (add_nonneg (div_nonneg hc₀S (pow_nonneg hβ0.le _))
      (mul_nonneg hN50 hSβ0.le))
  have hτ₂0 : 0 ≤ τ₂ := by
    rw [hτ₂]
    exact add_nonneg hτ₁0 (mul_nonneg hbuWp (mul_nonneg (div_nonneg zero_le_one hNgr.le) hSβ0.le))
  -- the trials
  obtain ⟨Lt, e, he⟩ : ∃ (Lt : ℕ) (e : Fin Lt → ℕ), (∀ j, 2 * e j ≤ u₀) ∧
      ∀ τ : ℝ, 0 ≤ τ → ∀ D : ℕ, volume {q : CTorV β | ¬ clowGood mk D e (mk.ε / 2) τ q} ≤
        ENNReal.ofReal (Cb * ((β : ℝ) ^ u₀) ^ (-cb) + Cs * u₀ * τ) :=
    ⟨_, clowTrials G u₀, fun j => clow_trials_le G u₀ j, fun τ hτ D => hbad u₀ hu₀ub D τ hτ⟩
  obtain ⟨he2, hvolb⟩ := he
  have hu₀J : 2 * mk.J₀ ≤ u₀ := by rw [hu₀W]; omega
  have heJ0 : ∀ j, e j + mk.J₀ ≤ u₀ := fun j => by have := he2 j; omega
  have heW : ∀ j, (e j : ℝ) ≤ 1 / 20 * csampW β ε N := fun j => by
    have h1 : ((2 * e j : ℕ) : ℝ) ≤ u₀ := by exact_mod_cast he2 j
    push_cast at h1; linarith
  have heJ : ∀ j, e j ≤ J := fun j => by have := he2 j; rw [hJu]; omega
  -- powers of `β`
  have hbe : ∀ j, (β : ℝ) ^ e j ≤ Q ^ (1 / 20 : ℝ) := fun j => hQW ▸ clowF_beta_pow_le hβ (heW j)
  have hbuW : (β : ℝ) ^ (u₀ + csampW β ε N) ≤ Q ^ (11 / 10 : ℝ) :=
    hQW ▸ clowF_beta_pow_le hβ (by push_cast; linarith)
  have hbu : Q ^ (1 / 20 : ℝ) ≤ (β : ℝ) ^ u₀ := hQW ▸ clowF_rpow_le_beta_pow hβ (by linarith)
  have hab2 := hW₂ _ hWb
  rw [Real.rpow_one, hQW] at hab2
  have hab2e : (dimP β : ℝ) * CA * Q ^ (-1 : ℝ) ≤ mk.ε / 16 := by
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hQ0]
    calc (dimP β : ℝ) * CA = (16 * dimP β * CA / mk.ε) * (mk.ε / 16) := by field_simp
      _ ≤ Q * (mk.ε / 16) := mul_le_mul_of_nonneg_right hab2 (by positivity)
      _ = mk.ε / 16 * Q := by ring
  -- resonances (test (b))
  have hres : ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (∀ i, |k i| ≤ (K : ℤ)) → δr ≤ dZ (dotR k α) := by
    intro k hk hki
    refine htest k hk ?_
    refine (pi_norm_le_iff_of_nonneg (pow_nonneg hQ0.le _)).2 fun i => ?_
    rw [Int.norm_eq_abs, ← Int.cast_abs]
    have h1 : ((|k i| : ℤ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hki i
    refine h1.trans ?_
    rw [← hK, ← hQW]
    exact Nat.floor_le (pow_nonneg (pow_nonneg hβ0.le _) _)
  -- the grid relaxation
  have hgrid : ∀ δ : Fin (dimP β) → ℝ, (∀ i, |δ i| < 1 / Ng) →
      (∀ j i, |(Amul^[e j] δ) i| ≤ mk.ε / 4) ∧
        β ^ (u₀ + csampW β ε N) * |phys β δ| ≤ τ₂ - τ₁ := by
    intro δ hδ
    refine ⟨fun j i => ?_, ?_⟩
    · refine (hAb (e j) δ (1 / Ng) (fun k => (hδ k).le) i).trans ?_
      have h1 : (dimP β : ℝ) * (CA * β ^ e j) * (1 / Ng) ≤
          (dimP β : ℝ) * (CA * Q ^ (1 / 20 : ℝ)) * Q ^ (-5 : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hbe j) hCA.le) hd0.le)
          hNg5 (div_nonneg zero_le_one hNgr.le) (by positivity)
      have h2 : (dimP β : ℝ) * (CA * Q ^ (1 / 20 : ℝ)) * Q ^ (-5 : ℝ) =
          (dimP β : ℝ) * CA * Q ^ ((1 / 20 : ℝ) + -5) := by
        rw [← clowF_rpow_mul hQ0]; ring
      have h3 : (dimP β : ℝ) * CA * Q ^ ((1 / 20 : ℝ) + -5) ≤ (dimP β : ℝ) * CA * Q ^ (-1 : ℝ) :=
        mul_le_mul_of_nonneg_left (clowF_rpow_mono hQ1 (by norm_num)) (by positivity)
      linarith
    · rw [hτ₂, add_sub_cancel_left]
      refine mul_le_mul_of_nonneg_left ?_ hbuWp
      have := abs_phys_le hβ0 (fun k => (hδ k).le)
      rwa [hSβ] at this
  -- the draw difference and its ladder displacement
  have hδM : |((drawDifference x : ℤ) : ℝ)| ≤ ((clowFm β (csampW β ε N) + 1 : ℕ) : ℝ) :=
    clow_abs_drawDifference_le x
  have hσδ : |(σ : ℝ)| + |((drawDifference x : ℤ) : ℝ)| + 1 ≤ 2 * (csampT β ε N : ℝ) := by
    linarith
  obtain ⟨nz, hnz⟩ := hlad c₀ hc₀0.le hc₀1 hc₀2 J (clowFm β (csampW β ε N) + 1) α x
    (hJdef ▸ hx.1) (hJdef ▸ hx.2)
  obtain ⟨z, hz⟩ : ∃ z : Fin (dimP β) → ℝ,
      z = (((drawDifference x : ℤ) : ℝ) • α - fun k => (nz k : ℝ)) := ⟨_, rfl⟩
  have hzeq : ∀ m, ((drawDifference x : ℤ) : ℝ) * α m = z m + nz m := by
    intro m; rw [hz]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hzA : ∀ j ≤ J, ∀ m, |(Amul^[j] z) m| ≤ 2 * c₀ := fun j hj m => hz ▸ hnz j hj m
  have hzphys : |phys β z| ≤ 2 * c₀ * Sβ / β ^ J := by
    have := clow_ladder_phys hβ (hzA J le_rfl)
    rwa [hSβ] at this
  -- small displacements
  have hNsmall : (dimP β : ℝ) * CA * Q ^ (1 / 20 : ℝ) * N ^ (-5 : ℝ) ≤ mk.ε / 16 := by
    have h1 : (dimP β : ℝ) * CA * Q ^ (1 / 20 : ℝ) * N ^ (-5 : ℝ) ≤
        (dimP β : ℝ) * CA * Q ^ (1 / 20 : ℝ) * Q ^ (-(csampF2 β : ℝ)) :=
      mul_le_mul_of_nonneg_left hN5 (by positivity)
    have h2 : (dimP β : ℝ) * CA * Q ^ (1 / 20 : ℝ) * Q ^ (-(csampF2 β : ℝ)) =
        (dimP β : ℝ) * CA * Q ^ ((1 / 20 : ℝ) + -(csampF2 β : ℝ)) := by
      rw [mul_assoc _ (Q ^ (1 / 20 : ℝ)), clowF_rpow_mul hQ0]
    have h3 : (dimP β : ℝ) * CA * Q ^ ((1 / 20 : ℝ) + -(csampF2 β : ℝ)) ≤
        (dimP β : ℝ) * CA * Q ^ (-1 : ℝ) :=
      mul_le_mul_of_nonneg_left (clowF_rpow_mono hQ1 (by linarith)) (by positivity)
    linarith
  have hsmall : ∀ w : Fin (dimP β) → ℝ, w = 0 ∨ w = z → ∀ ν : Fin (dimP β) → ℝ,
      (∀ m, |ν m| ≤ N ^ (-5 : ℝ)) →
      (∀ j i, |(Amul^[e j] (w + ν)) i| < mk.ε / 4) ∧
        β ^ (u₀ + csampW β ε N) * |phys β (w + ν)| ≤ τ₁ := by
    intro w hw ν hν
    have hwA : ∀ j i, |(Amul^[e j] w) i| ≤ 2 * c₀ := by
      intro j i
      rcases hw with rfl | rfl
      · have : Amul^[e j] (0 : Fin (dimP β) → ℝ) = 0 := by
          have h0 := clow_Amul_iter_smul (β := β) (e j) 0 0
          simpa using h0
        rw [this, Pi.zero_apply, abs_zero]; linarith
      · exact hzA (e j) (heJ j) i
    have hwp : |phys β w| ≤ 2 * c₀ * Sβ / β ^ J := by
      rcases hw with rfl | rfl
      · have : phys β (0 : Fin (dimP β) → ℝ) = 0 := by unfold phys; simp
        rw [this, abs_zero]; exact div_nonneg hc₀S (pow_nonneg hβ0.le _)
      · exact hzphys
    refine ⟨fun j i => ?_, ?_⟩
    · rw [ctorTor_Amul_iter_add, Pi.add_apply]
      have h1 := hwA j i
      have h2 := hAb (e j) ν (N ^ (-5 : ℝ)) hν i
      have h3 : (dimP β : ℝ) * (CA * β ^ e j) * N ^ (-5 : ℝ) ≤
          (dimP β : ℝ) * (CA * Q ^ (1 / 20 : ℝ)) * N ^ (-5 : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hbe j) hCA.le) hd0.le) hN50
      have h4 : (dimP β : ℝ) * (CA * Q ^ (1 / 20 : ℝ)) * N ^ (-5 : ℝ) =
          (dimP β : ℝ) * CA * Q ^ (1 / 20 : ℝ) * N ^ (-5 : ℝ) := by ring
      calc |(Amul^[e j] w) i + (Amul^[e j] ν) i| ≤ |(Amul^[e j] w) i| + |(Amul^[e j] ν) i| :=
            abs_add_le _ _
        _ < mk.ε / 4 := by linarith
    · rw [phys_add, hτ₁]
      refine mul_le_mul_of_nonneg_left ?_ hbuWp
      have hν' := abs_phys_le hβ0 hν
      rw [hSβ] at hν'
      calc |phys β w + phys β ν| ≤ |phys β w| + |phys β ν| := abs_add_le _ _
        _ ≤ 2 * c₀ * Sβ / β ^ J + N ^ (-5 : ℝ) * Sβ := add_le_add hwp hν'
  rw [← hα] at hres hzeq
  have hstab := clow_ord_stable hP mk c hc haff hr hlev heJ0 hNg0 hδr0 hres hgrid σ
    (drawDifference x) hσδ z nz hzeq hsmall
  -- the measure of the points without a good trial
  have hvolR : (volume {q : CTorV β | ¬ clowGood mk (u₀ + csampW β ε N) e (mk.ε / 2) τ₂ q}).toReal
      ≤ Cb * ((β : ℝ) ^ u₀) ^ (-cb) + Cs * u₀ * τ₂ :=
    ENNReal.toReal_le_of_le_ofReal (add_nonneg
      (mul_nonneg hCb (Real.rpow_nonneg (pow_nonneg hβ0.le _) _))
      (mul_nonneg (mul_nonneg hCs (Nat.cast_nonneg _)) hτ₂0)) (hvolb τ₂ hτ₂0 _)
  have hgridc := hW₁ _ hWa (csampT β ε N) (clowF_T_bounds hβ ε N).1
  rw [hK, hNg, hQW] at hgridc
  -- numerics
  have hbu0 : 0 < Q ^ (1 / 20 : ℝ) := Real.rpow_pos_of_pos hQ0 _
  have hv1 : ((β : ℝ) ^ u₀) ^ (-cb) ≤ Q ^ (-(cb / 20)) := by
    calc ((β : ℝ) ^ u₀) ^ (-cb) ≤ (Q ^ (1 / 20 : ℝ)) ^ (-cb) :=
          Real.rpow_le_rpow_of_nonpos hbu0 hbu (by linarith)
      _ = Q ^ (-(cb / 20)) := by rw [← Real.rpow_mul hQ0.le]; ring_nf
  have hτb : τ₂ ≤ (2 * c₀ * Sβ + 2 * Sβ) * Q ^ (-(1 / 20) : ℝ) := by
    have hJsplit : (β : ℝ) ^ (u₀ + csampW β ε N) * (2 * c₀ * Sβ / β ^ J) =
        2 * c₀ * Sβ / β ^ u₀ := by
      rw [hJu, pow_add]
      have : (β : ℝ) ^ (u₀ + csampW β ε N) ≠ 0 := pow_ne_zero _ hβ0.ne'
      have : (β : ℝ) ^ u₀ ≠ 0 := pow_ne_zero _ hβ0.ne'
      field_simp
      ring
    have hA1 : 2 * c₀ * Sβ / β ^ u₀ ≤ 2 * c₀ * Sβ * Q ^ (-(1 / 20) : ℝ) := by
      rw [Real.rpow_neg hQ0.le, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hc₀S hbu0 hbu
    have hA2 : (β : ℝ) ^ (u₀ + csampW β ε N) * (N ^ (-5 : ℝ) * Sβ) ≤ Sβ * Q ^ (-(1 / 20) : ℝ) := by
      have h1 : (β : ℝ) ^ (u₀ + csampW β ε N) * (N ^ (-5 : ℝ) * Sβ) ≤
          Q ^ (11 / 10 : ℝ) * (Q ^ (-(csampF2 β : ℝ)) * Sβ) :=
        mul_le_mul hbuW (mul_le_mul_of_nonneg_right hN5 hSβ0.le)
          (mul_nonneg hN50 hSβ0.le) (Real.rpow_nonneg hQ0.le _)
      have h2 : Q ^ (11 / 10 : ℝ) * (Q ^ (-(csampF2 β : ℝ)) * Sβ) =
          Sβ * Q ^ ((11 / 10 : ℝ) + -(csampF2 β : ℝ)) := by rw [← clowF_rpow_mul hQ0]; ring
      have h3 : Sβ * Q ^ ((11 / 10 : ℝ) + -(csampF2 β : ℝ)) ≤ Sβ * Q ^ (-(1 / 20) : ℝ) :=
        mul_le_mul_of_nonneg_left (clowF_rpow_mono hQ1 (by linarith)) hSβ0.le
      linarith
    have hA3 : (β : ℝ) ^ (u₀ + csampW β ε N) * (1 / Ng * Sβ) ≤ Sβ * Q ^ (-(1 / 20) : ℝ) := by
      have h1 : (β : ℝ) ^ (u₀ + csampW β ε N) * (1 / Ng * Sβ) ≤
          Q ^ (11 / 10 : ℝ) * (Q ^ (-5 : ℝ) * Sβ) :=
        mul_le_mul hbuW (mul_le_mul_of_nonneg_right hNg5 hSβ0.le)
          (mul_nonneg (div_nonneg zero_le_one hNgr.le) hSβ0.le) (Real.rpow_nonneg hQ0.le _)
      have h2 : Q ^ (11 / 10 : ℝ) * (Q ^ (-5 : ℝ) * Sβ) = Sβ * Q ^ ((11 / 10 : ℝ) + -5) := by
        rw [← clowF_rpow_mul hQ0]; ring
      have h3 : Sβ * Q ^ ((11 / 10 : ℝ) + -5) ≤ Sβ * Q ^ (-(1 / 20) : ℝ) :=
        mul_le_mul_of_nonneg_left (clowF_rpow_mono hQ1 (by norm_num)) hSβ0.le
      linarith
    rw [hτ₂, hτ₁, mul_add, hJsplit]
    linarith
  have hW3 := hW₃ _ hWc
  rw [pow_one, hQW] at hW3
  have hv2 : Cs * u₀ * τ₂ ≤ Q ^ (-(1 / 40) : ℝ) := by
    have hu₀W' : (u₀ : ℝ) ≤ csampW β ε N := by
      linarith [show (0 : ℝ) ≤ csampW β ε N from Nat.cast_nonneg _]
    have h1 : Cs * u₀ * τ₂ ≤ Cs * csampW β ε N * ((2 * c₀ * Sβ + 2 * Sβ) * Q ^ (-(1 / 20) : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hu₀W' hCs) hτb hτ₂0
        (mul_nonneg hCs (Nat.cast_nonneg _))
    have h2 : Cs * csampW β ε N * ((2 * c₀ * Sβ + 2 * Sβ) * Q ^ (-(1 / 20) : ℝ)) =
        Cs * (2 * c₀ * Sβ + 2 * Sβ) * csampW β ε N * Q ^ (-(1 / 20) : ℝ) := by ring
    have h3 : Cs * (2 * c₀ * Sβ + 2 * Sβ) * csampW β ε N * Q ^ (-(1 / 20) : ℝ) ≤
        Q ^ (1 / 40 : ℝ) * Q ^ (-(1 / 20) : ℝ) :=
      mul_le_mul_of_nonneg_right hW3 (Real.rpow_nonneg hQ0.le _)
    have h4 : Q ^ (1 / 40 : ℝ) * Q ^ (-(1 / 20) : ℝ) = Q ^ (-(1 / 40) : ℝ) := by
      rw [clowF_rpow_mul hQ0]; norm_num
    linarith
  have hκ1 : Q ^ (-(cb / 20)) ≤ Q ^ (-min (cb / 20) (1 / 40)) :=
    clowF_rpow_mono hQ1 (neg_le_neg (min_le_left _ _))
  have hκ2 : Q ^ (-(1 / 40) : ℝ) ≤ Q ^ (-min (cb / 20) (1 / 40)) :=
    clowF_rpow_mono hQ1 (neg_le_neg (min_le_right _ _))
  have hκ3 : Q ^ (-1 : ℝ) ≤ Q ^ (-min (cb / 20) (1 / 40)) :=
    clowF_rpow_mono hQ1 (by
      have : min (cb / 20) (1 / 40 : ℝ) ≤ 1 / 40 := min_le_right _ _
      linarith)
  rw [hδr] at hgridc
  rw [inv_mul_eq_div]
  refine hstab.trans ?_
  have hb1 : Cb * ((β : ℝ) ^ u₀) ^ (-cb) ≤ Cb * Q ^ (-min (cb / 20) (1 / 40)) :=
    mul_le_mul_of_nonneg_left (hv1.trans hκ1) hCb
  calc _ ≤ (Cb * ((β : ℝ) ^ u₀) ^ (-cb) + Cs * u₀ * τ₂) + 2 * Q ^ (-1 : ℝ) :=
        add_le_add hvolR hgridc
    _ ≤ (Cb * Q ^ (-min (cb / 20) (1 / 40)) + Q ^ (-min (cb / 20) (1 / 40))) +
          2 * Q ^ (-min (cb / 20) (1 / 40)) :=
        add_le_add (add_le_add hb1 (hv2.trans hκ2)) (mul_le_mul_of_nonneg_left hκ3 zero_le_two)
    _ = (Cb + 3) * Q ^ (-min (cb / 20) (1 / 40)) := by ring
end GelfondSarnak.PisotNumeration
