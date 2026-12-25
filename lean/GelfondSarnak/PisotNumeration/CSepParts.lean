import GelfondSarnak.PisotNumeration.CSepSize
import GelfondSarnak.PisotNumeration.CSepParams

/-!
# The parts of `c:pisot-separation` at a good scale

Each part of Lemma `c:pisot-separation` (case (P)) is derived from its core statement
(`csep_core_one`, `csep_core_two`, `csep_core_three`) and explicit scale facts: `T₀W ≤ K`,
`ρ^{T₀}β^{n₀} ≤ 1`, `ρ^{A_1}β^{2d+1} ≤ 1`, and `Q^{1/20} > C` for the constant `C` of the core
statement. The main theorem (`CSepMain.lean`) checks these facts for small `ε` and large `N`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Matrix

/-! ### Elementary inequalities -/

theorem csep_rho_pow_mul_le {ρ x : ℝ} {T n W : ℕ} (hρ0 : 0 ≤ ρ) (hx : 0 ≤ x)
    (h : ρ ^ T * x ^ n ≤ 1) : ρ ^ (T * W) * (x ^ W) ^ n ≤ 1 := by
  rw [pow_mul, ← pow_mul x W n, mul_comm W n, pow_mul x n W, ← mul_pow]
  exact pow_le_one₀ (by positivity) h

/-- `C Q^a P < 1` from `P Q^n ≤ 1`, `a + 1 ≤ n`, `C < Q`. -/
theorem csep_small_of_pow {C Q P : ℝ} {a n : ℕ} (hC : 0 ≤ C) (hQ1 : 1 ≤ Q) (hP : 0 ≤ P)
    (hPQ : P * Q ^ n ≤ 1) (han : a + 1 ≤ n) (hCQ : C < Q) : C * Q ^ a * P < 1 := by
  have hQ0 : 0 < Q := by linarith
  have h1 : Q ^ (a + 1) ≤ Q ^ n := pow_le_pow_right₀ hQ1 han
  have h2 : C * Q ^ a * P * Q ≤ C := by
    calc C * Q ^ a * P * Q = C * (P * Q ^ (a + 1)) := by ring
      _ ≤ C * (P * Q ^ n) := by gcongr
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left hPQ hC
      _ = C := mul_one C
  by_contra hcon
  push Not at hcon
  nlinarith

theorem csep_rpow_root_le {Q x : ℝ} {n : ℕ} (hn : n ≠ 0) (hQ : 0 ≤ Q) (hx : 0 ≤ x)
    (h : Q ≤ x ^ n) : Q ^ ((n : ℝ)⁻¹) ≤ x := by
  calc Q ^ ((n : ℝ)⁻¹) ≤ (x ^ n) ^ ((n : ℝ)⁻¹) :=
        Real.rpow_le_rpow hQ h (by positivity)
    _ = x := Real.pow_rpow_inv_natCast hx hn

/-! ### The heights -/

/-- The excluded window gives `R_* − b ≥ W/4` or `b − R_* ≥ 3W/2` for `b = rW + ⌊W/10⌋`,
`R_* = K + ⌊W/2⌋`, `K = mW`, `rW ≠ K + W`. -/
theorem csep_heights {W m r : ℕ} (hW : 4 ≤ W) (hr : r * W ≠ W * m + W) :
    (r * W + W / 10 < W * m + W / 2 ∧ W ≤ 4 * (W * m + W / 2 - (r * W + W / 10))) ∨
    (W * m + W / 2 < r * W + W / 10 ∧ 3 * W ≤ 2 * (r * W + W / 10 - (W * m + W / 2))) := by
  rcases le_or_gt r m with h | h
  · have : r * W ≤ W * m := by rw [mul_comm W]; exact Nat.mul_le_mul_right W h
    left; omega
  · have h2 : m + 2 ≤ r := by
      by_contra h3
      have : r = m + 1 := by omega
      apply hr; rw [this]; ring
    have : W * m + 2 * W ≤ r * W := by
      have := Nat.mul_le_mul_right W h2
      nlinarith
    right; omega

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-! ### Part 1 -/

/-- Paper: c:pisot-separation (1) at a good scale. -/
theorem csep_part_one (c : Fld β) (hP : IsPisot β) {C₁ : ℝ} (hC₁0 : 0 < C₁)
    (hC₁ : ∀ (k : Fin (dimP β) → ℤ) (M₀ b : ℕ), k ≠ 0 →
      C₁ * ‖k‖ ^ dimP β < β ^ b → k ᵥ* calgW c M₀ b ≠ 0)
    {ε N : ℝ} (hK : (200 * dimP β * dimP β + 1) * csampW β ε N ≤ csampK β ε N)
    (hA : 200 * dimP β * dimP β + 1 ≤ csampA1 β + 1) (hQ : C₁ < csampQ β ε N) :
    ∀ b : ℕ, CSepPartOneHeight β ε N b → ∀ k : Fin (dimP β) → ℤ, k ≠ 0 →
      (‖k‖ : ℝ) ≤ csampQ β ε N ^ (200 * dimP β) → k ᵥ* calgW c (csampM0 β ε N) b ≠ 0 := by
  intro b hb k hk hkQ
  have hβ1 : 1 ≤ β := hP.2.1.le
  have hbT : (200 * dimP β * dimP β + 1) * csampW β ε N ≤ b := by
    rcases hb with h | h | ⟨r, hr, -, h⟩
    · rw [h]; unfold csampR; omega
    · rw [h]; unfold csampRstar; omega
    · rw [h]
      have := Nat.mul_le_mul_right (csampW β ε N) (show 200 * dimP β * dimP β + 1 ≤ r by omega)
      omega
  refine hC₁ k _ b hk ?_
  have hQ1 : 1 ≤ csampQ β ε N := one_le_pow₀ hβ1
  calc C₁ * ‖k‖ ^ dimP β ≤ C₁ * (csampQ β ε N ^ (200 * dimP β)) ^ dimP β := by gcongr
    _ = C₁ * csampQ β ε N ^ (200 * dimP β * dimP β) := by rw [← pow_mul]
    _ < csampQ β ε N * csampQ β ε N ^ (200 * dimP β * dimP β) :=
        mul_lt_mul_of_pos_right hQ (by positivity)
    _ = β ^ ((200 * dimP β * dimP β + 1) * csampW β ε N) := by
        unfold csampQ; rw [← pow_mul, ← pow_add]; congr 1; ring
    _ ≤ β ^ b := pow_le_pow_right₀ hβ1 hbT

/-! ### Part 3 -/

/-- Paper: c:pisot-separation (3) at a good scale. -/
theorem csep_part_three (c : Fld β) (hP : IsPisot β) {C₃ : ℝ} (hC₃0 : 0 < C₃)
    (hC₃ : ∀ (k' : Fin (dimP β - 1) → ℤ) (ℓ : Fin (dimP β) → ℤ) (M₀ b₀ b : ℕ)
      (σ : Emb β), ℓ ≠ 0 → b₀ ≤ b → b ≤ M₀ →
      C₃ * ‖ℓ‖ ^ (dimP β - 1) * (‖ℓ‖ + ‖k'‖) * ‖σ (gen β)‖ ^ b < 1 →
      ((calgNβ β : ℤ) ^ (M₀ - b₀)) • k' + ℓ ᵥ* calgW c M₀ b ≠ 0)
    {σ₀ : Emb β} (hσ₀ : ‖σ₀ (gen β)‖ = csampRho β) (hρ0 : 0 ≤ csampRho β)
    (hρ1 : csampRho β ≤ 1) {T₀ n₀ : ℕ} (hρT : csampRho β ^ T₀ * β ^ n₀ ≤ 1)
    (hn₀ : dimP β + csampF1 β ≤ n₀) {ε N : ℝ} (hKT : T₀ * csampW β ε N ≤ csampK β ε N)
    (hb₀ : csampB0 β ε N ≤ csampRstar β ε N) (hRM : csampRstar β ε N ≤ csampM0 β ε N)
    (hη0 : 0 ≤ csampEtaStar β) (hη1 : csampEtaStar β ≤ 1) (hF1 : 1 ≤ csampF1 β)
    (hQ : 2 * C₃ < csampQ β ε N) :
    ∀ k : Fin (dimP β - 1) → ℤ, (‖k‖ : ℝ) ≤ csampQ β ε N ^ csampF1 β →
      ∀ ℓ : Fin (dimP β) → ℤ, ℓ ≠ 0 → (‖ℓ‖ : ℝ) ≤ csampQ β ε N ^ csampEtaStar β →
        ((calgNβ β : ℤ) ^ (csampM0 β ε N - csampB0 β ε N)) • k +
          ℓ ᵥ* calgW c (csampM0 β ε N) (csampRstar β ε N) ≠ 0 := by
  intro k hk ℓ hℓ hℓQ
  have hβ1 : 1 ≤ β := hP.2.1.le
  set Q := csampQ β ε N with hQdef
  have hQ1 : 1 ≤ Q := one_le_pow₀ hβ1
  refine hC₃ k ℓ _ _ _ σ₀ hℓ hb₀ hRM ?_
  rw [hσ₀]
  have hlQ : ‖ℓ‖ ≤ Q := hℓQ.trans (by
    calc Q ^ csampEtaStar β ≤ Q ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ1 hη1
      _ = Q := Real.rpow_one Q)
  have hQF : Q ≤ Q ^ csampF1 β := by
    calc Q = Q ^ 1 := (pow_one Q).symm
      _ ≤ Q ^ csampF1 β := pow_le_pow_right₀ hQ1 hF1
  set P := csampRho β ^ (T₀ * csampW β ε N)
  have hP0 : 0 ≤ P := by positivity
  have hPQ : P * Q ^ n₀ ≤ 1 := csep_rho_pow_mul_le hρ0 (by positivity) hρT
  have hRP : csampRho β ^ csampRstar β ε N ≤ P :=
    pow_le_pow_of_le_one hρ0 hρ1 (by unfold csampRstar; omega)
  have hsum : ‖ℓ‖ + ‖k‖ ≤ 2 * Q ^ csampF1 β := by linarith
  have hd1 : 1 ≤ dimP β := calg_dimP_pos
  calc C₃ * ‖ℓ‖ ^ (dimP β - 1) * (‖ℓ‖ + ‖k‖) * csampRho β ^ csampRstar β ε N
      ≤ C₃ * Q ^ (dimP β - 1) * (2 * Q ^ csampF1 β) * P := by gcongr
    _ = (2 * C₃) * Q ^ (dimP β - 1 + csampF1 β) * P := by rw [pow_add]; ring
    _ < 1 := csep_small_of_pow (by positivity) hQ1 hP0 hPQ (by omega) hQ

/-! ### The anisotropic range -/

/-- The anisotropic range of part 2 has size at most `Q^2`. -/
theorem csep_part_size {D : ℝ}
    (hD : ∀ (k : Fin (dimP β) → ℤ) (U : ℝ), 0 ≤ U →
      (∀ ψ : Emb β, ‖ψ (calgXi β k)‖ ≤ U) → ‖k‖ ≤ D * U)
    (hP : IsPisot β) {ε N : ℝ} (hDQ : D ≤ csampQ β ε N ^ ((3 : ℝ) / 5))
    (hη : 2 * csampEtaStar β ≤ 7 / 5) :
    ∀ k : Fin (dimP β) → ℤ, CSampSepRange ε N k → (‖k‖ : ℝ) ≤ csampQ β ε N ^ 2 := by
  intro k ⟨_, hr, hn⟩
  have hβ1 : 1 ≤ β := hP.2.1.le
  set Q := csampQ β ε N with hQdef
  have hQ1 : 1 ≤ Q := one_le_pow₀ hβ1
  have hQ0 : 0 < Q := by linarith
  have hU : ∀ ψ : Emb β, ‖ψ (calgXi β k)‖ ≤ Q ^ ((7 : ℝ) / 5) := by
    intro ψ
    by_cases hψ : ψ = realEmb β
    · subst hψ
      rw [realEmb_apply, Complex.norm_real, Real.norm_eq_abs]
      exact hr
    · exact (hn ψ hψ).trans (Real.rpow_le_rpow_of_exponent_le hQ1 hη)
  have h1 := hD k _ (by positivity) hU
  calc ‖k‖ ≤ D * Q ^ ((7 : ℝ) / 5) := h1
    _ ≤ Q ^ ((3 : ℝ) / 5) * Q ^ ((7 : ℝ) / 5) := by gcongr
    _ = Q ^ 2 := by
        rw [← Real.rpow_add hQ0, show (3 : ℝ) / 5 + 7 / 5 = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]

/-! ### The sizes of all rows -/

/-- All tested rows have size at most `N^{10A_1}`. -/
theorem csep_part_rows (c : Fld β) (hP : IsPisot β) (hd : 2 ≤ dimP β) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ (k : Fin (dimP β) → ℤ) (M₀ b : ℕ), b ≤ M₀ →
      ‖k ᵥ* calgW c M₀ b‖ ≤ D * β ^ M₀ * ‖k‖)
    {T₀ : ℕ} (hT : csampF1 β + 3 ≤ T₀) {ε N : ℝ}
    (hM : β ^ csampM0 β ε N ≤ N * csampQ β ε N ^ 3)
    (hTN : β ^ (T₀ * csampW β ε N) ≤ N) (hN : 1 + 2 * D ≤ N) (hA : 1 ≤ csampA1 β) :
    ∀ b b' : ℕ, b ≤ csampM0 β ε N → b' ≤ csampM0 β ε N →
      ∀ (k' : Fin (dimP β - 1) → ℤ) (k ℓ : Fin (dimP β) → ℤ),
      (‖k'‖ : ℝ) ≤ csampQ β ε N ^ csampF1 β → (‖k‖ : ℝ) ≤ csampQ β ε N ^ csampF1 β →
      (‖ℓ‖ : ℝ) ≤ csampQ β ε N ^ csampF1 β →
        (‖((calgNβ β : ℤ) ^ (csampM0 β ε N - csampB0 β ε N)) • k' +
          k ᵥ* calgW c (csampM0 β ε N) b + ℓ ᵥ* calgW c (csampM0 β ε N) b'‖ : ℝ) ≤
          N ^ (10 * csampA1 β) := by
  intro b b' hb hb' k' k ℓ hk' hk hℓ
  have hβ1 : 1 ≤ β := hP.2.1.le
  set Q := csampQ β ε N with hQdef
  set M₀ := csampM0 β ε N
  have hQ1 : 1 ≤ Q := one_le_pow₀ hβ1
  have hN1 : 1 ≤ N := by linarith
  have h1 := csep_Nsmul_norm_le hP hd k' M₀ (csampB0 β ε N)
  have h2 := hD k M₀ b hb
  have h3 := hD ℓ M₀ b' hb'
  have hBM : 0 ≤ β ^ M₀ := by positivity
  have hQF : Q ^ csampF1 β * Q ^ 3 ≤ N := by
    rw [← pow_add]
    calc Q ^ (csampF1 β + 3) ≤ Q ^ T₀ := pow_le_pow_right₀ hQ1 hT
      _ = β ^ (T₀ * csampW β ε N) := by rw [hQdef, csampQ, ← pow_mul, mul_comm]
      _ ≤ N := hTN
  have hsum : ‖((calgNβ β : ℤ) ^ (M₀ - csampB0 β ε N)) • k' + k ᵥ* calgW c M₀ b +
      ℓ ᵥ* calgW c M₀ b'‖ ≤ (1 + 2 * D) * (β ^ M₀ * Q ^ csampF1 β) := by
    have n1 := norm_add_le (((calgNβ β : ℤ) ^ (M₀ - csampB0 β ε N)) • k' +
      k ᵥ* calgW c M₀ b) (ℓ ᵥ* calgW c M₀ b')
    have n2 := norm_add_le (((calgNβ β : ℤ) ^ (M₀ - csampB0 β ε N)) • k') (k ᵥ* calgW c M₀ b)
    have e1 : β ^ M₀ * ‖k'‖ ≤ β ^ M₀ * Q ^ csampF1 β := mul_le_mul_of_nonneg_left hk' hBM
    have e2 : D * β ^ M₀ * ‖k‖ ≤ D * β ^ M₀ * Q ^ csampF1 β :=
      mul_le_mul_of_nonneg_left hk (by positivity)
    have e3 : D * β ^ M₀ * ‖ℓ‖ ≤ D * β ^ M₀ * Q ^ csampF1 β :=
      mul_le_mul_of_nonneg_left hℓ (by positivity)
    nlinarith
  refine hsum.trans ?_
  have hA3 : 3 ≤ 10 * csampA1 β := by omega
  calc (1 + 2 * D) * (β ^ M₀ * Q ^ csampF1 β)
      ≤ N * (N * Q ^ 3 * Q ^ csampF1 β) := by gcongr
    _ = N * N * (Q ^ csampF1 β * Q ^ 3) := by ring
    _ ≤ N * N * N := by gcongr
    _ = N ^ 3 := by ring
    _ ≤ N ^ (10 * csampA1 β) := pow_le_pow_right₀ hN1 hA3

end GelfondSarnak.PisotNumeration
