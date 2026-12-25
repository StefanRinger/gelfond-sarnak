import GelfondSarnak.PisotNumeration.CXFnbForms

/-!
# The size of the mixed rows at negative heights

Paper, Lemma `c:pisot-separation`, case (B), last sentence: "All rows tested below have size at most
`N^{10A₁}`." For negative heights the tested rows are combinations of a central row
`N_β^{M₀−b₀}k'`, a row `k w_{−j}` with `j ≤ H_-W` and a row `ℓ w_b` with `b ≤ M₀`; all coefficients
are at most `Q^{F₁}`. This file bounds the whole combination (`cneg_mixed_entry`). The exponent
`2 + 1/ν` of the largest summand is much smaller than `10A₁`, which absorbs the constants.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Filter Matrix

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: c:pisot-separation, case (B). The mixed rows
`N_β^{M₀−b₀}k' + k w_{−j} + ℓ w_b`, `j ≤ H_-W`, `b ≤ M₀`, with coefficients at most `Q^{F₁}` have
size at most `N^{10A₁}`. -/
theorem cneg_mixed_entry (hP : IsPisot β) (hd : 2 ≤ dimP β) {ε : ℝ} (hε : 0 < ε)
    (hεF : ε * ((csampF1 β : ℝ) + 7) ≤ 1) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ j b : ℕ, j ≤ cnegHm β ε N * csampW β ε N →
      b ≤ csampM0 β ε N → ∀ (k' : Fin (dimP β - 1) → ℤ) (k ℓ : Fin (dimP β) → ℤ),
      (‖k'‖ : ℝ) ≤ csampQ β ε N ^ csampF1 β → (‖k‖ : ℝ) ≤ csampQ β ε N ^ csampF1 β →
      (‖ℓ‖ : ℝ) ≤ csampQ β ε N ^ csampF1 β →
        (‖((calgNβ β : ℤ) ^ (csampM0 β ε N - csampB0 β ε N)) • k' +
          k ᵥ* cnegW β (csampM0 β ε N) j + ℓ ᵥ* calgW (1 : Fld β) (csampM0 β ε N) b‖ : ℝ) ≤
          N ^ (10 * csampA1 β) := by
  have hβ1 : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  have hν := csep_nu_pos hP hd
  obtain ⟨C, hC1, hpowA⟩ := csep_vecMul_pow_le hP
  obtain ⟨CW, hCW, hWb⟩ := csmp3_calgW_bound hP hd (1 : Fld β)
  obtain ⟨N₁, hN₁1, hpow⟩ := csmp3_pow_facts hP hε 0
  obtain ⟨N₂, -, hHW⟩ := cnegT_beta_HmW hP hd hε
  obtain ⟨hνA, -⟩ := csep_A1_ge hP hd
  have hpq : 2 + 1 / csampNu β < ((10 * csampA1 β : ℕ) : ℝ) := by
    have hd' : (2 : ℝ) ≤ dimP β := by exact_mod_cast hd
    have h1 : (10 : ℝ) ^ 5 * ((dimP β : ℝ) + 1) ^ 2 ≥ 9 * 10 ^ 5 := by nlinarith
    have h2 : 9 * 10 ^ 5 ≤ csampNu β * csampA1 β := by linarith
    have hν1 := csep_nu_le_one hP hd
    have h3 : 1 / csampNu β ≤ csampA1 β / (9 * 10 ^ 5) := by
      rw [div_le_div_iff₀ hν (by norm_num)]; linarith
    have h4 : (3 : ℝ) ≤ csampA1 β := by nlinarith
    push_cast
    linarith
  set K : ℝ := (dimP β : ℝ) * CW with hK
  have hK0 : 0 ≤ K := by positivity
  have ev := (eventually_ge_atTop (max N₁ N₂)).and
    (csamp_ev_mul_le (1 + K * C + K) hpq)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ev
  refine ⟨N₀, fun N hN j b hjH hb k' k ℓ hk' hk hℓ => ?_⟩
  obtain ⟨hNm, e1⟩ := hN₀ N hN
  have hNN₁ : N₁ ≤ N := le_trans (le_max_left _ _) hNm
  have hNN₂ : N₂ ≤ N := le_trans (le_max_right _ _) hNm
  have hN1 : 1 ≤ N := le_trans hN₁1 hNN₁
  have hN0 : 0 < N := by linarith
  obtain ⟨-, -, -, -, -, hQ1, hQN, hM0⟩ := hpow N hNN₁
  set Q := csampQ β ε N with hQ
  set M₀ := csampM0 β ε N with hM₀
  have hQ0 : 0 < Q := by linarith
  have hent : ∀ b : ℕ, b ≤ M₀ → ∀ m n, |(calgW (1 : Fld β) M₀ b m n : ℝ)| ≤ CW * β ^ M₀ := by
    intro b hb m n
    refine le_trans ?_ (hWb M₀ b hb m)
    exact Finset.single_le_sum (f := fun n => |(calgW (1 : Fld β) M₀ b m n : ℝ)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ n)
  have hE0 : 0 ≤ CW * β ^ M₀ := by positivity
  have hQe : ∀ n : ℕ, Q ^ n ≤ N ^ ((n : ℝ) * ε) := fun n => by
    calc Q ^ n ≤ (N ^ ε) ^ n := pow_le_pow_left₀ hQ0.le hQN n
      _ = N ^ ((n : ℝ) * ε) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; ring_nf
  have hQ7 : Q ^ (csampF1 β + 7) ≤ N := by
    refine (hQe _).trans ?_
    calc N ^ (((csampF1 β + 7 : ℕ) : ℝ) * ε) ≤ N ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith)
      _ = N := Real.rpow_one N
  have hQ3 : Q ^ 3 * Q ^ csampF1 β ≤ N := by
    rw [← pow_add]
    exact (pow_le_pow_right₀ hQ1.le (by omega)).trans hQ7
  set P : ℝ := N ^ (1 / csampNu β) with hPdef
  have hP1 : 1 ≤ P := Real.one_le_rpow hN1 (by positivity)
  -- the three summands
  have b1 : ‖((calgNβ β : ℤ) ^ (M₀ - csampB0 β ε N)) • k'‖ ≤ N * N * P := by
    refine (csep_Nsmul_norm_le hP hd k' M₀ (csampB0 β ε N)).trans ?_
    calc β ^ M₀ * ‖k'‖ ≤ (N * Q ^ 3) * Q ^ csampF1 β :=
          mul_le_mul hM0 hk' (norm_nonneg _) (by positivity)
      _ = N * (Q ^ 3 * Q ^ csampF1 β) := by ring
      _ ≤ N * N := mul_le_mul_of_nonneg_left hQ3 hN0.le
      _ ≤ N * N * P := le_mul_of_one_le_right (by positivity) hP1
  have b2 : ‖k ᵥ* cnegW β M₀ j‖ ≤ K * C * (N * N * P) := by
    rw [cnegT_cnegW_eq, ← Matrix.vecMul_vecMul]
    have h1 := csep_norm_vecMul_le (k ᵥ* calgA β ^ j) (calgW (1 : Fld β) M₀ 0) hE0
      (hent 0 (Nat.zero_le _))
    have h2 := (hpowA j k).1
    have h3 : β ^ j ≤ P * Q ^ 4 := (pow_le_pow_right₀ hβ1.le hjH).trans (hHW N hNN₂)
    refine h1.trans ?_
    calc (dimP β : ℝ) * (CW * β ^ M₀) * ‖k ᵥ* calgA β ^ j‖
        ≤ (dimP β : ℝ) * (CW * (N * Q ^ 3)) * (C * (P * Q ^ 4) * Q ^ csampF1 β) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hM0 hCW.le) (Nat.cast_nonneg _)) (h2.trans ?_)
            (norm_nonneg _) (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left h3 (by linarith)) hk
            (norm_nonneg _) (by positivity)
      _ = K * C * (N * P * Q ^ (csampF1 β + 7)) := by rw [hK, pow_add]; ring
      _ ≤ K * C * (N * P * N) := by gcongr
      _ = K * C * (N * N * P) := by ring
  have b3 : ‖ℓ ᵥ* calgW (1 : Fld β) M₀ b‖ ≤ K * (N * N * P) := by
    refine (csep_norm_vecMul_le ℓ (calgW (1 : Fld β) M₀ b) hE0 (hent b hb)).trans ?_
    calc (dimP β : ℝ) * (CW * β ^ M₀) * ‖ℓ‖
        ≤ (dimP β : ℝ) * (CW * (N * Q ^ 3)) * Q ^ csampF1 β := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hM0 hCW.le) (Nat.cast_nonneg _)) hℓ
            (norm_nonneg _) (by positivity)
      _ = K * (N * (Q ^ 3 * Q ^ csampF1 β)) := by rw [hK]; ring
      _ ≤ K * (N * N) := by gcongr
      _ ≤ K * (N * N * P) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hP1) hK0
  have e2 : N ^ (2 + 1 / csampNu β) = N * N * P := by
    rw [Real.rpow_add hN0, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  rw [e2, Real.rpow_natCast] at e1
  calc _ ≤ ‖((calgNβ β : ℤ) ^ (M₀ - csampB0 β ε N)) • k'‖ + ‖k ᵥ* cnegW β M₀ j‖ +
        ‖ℓ ᵥ* calgW (1 : Fld β) M₀ b‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ N * N * P + K * C * (N * N * P) + K * (N * N * P) := by linarith
    _ = (1 + K * C + K) * (N * N * P) := by ring
    _ ≤ N ^ (10 * csampA1 β) := e1

end GelfondSarnak.PisotNumeration
