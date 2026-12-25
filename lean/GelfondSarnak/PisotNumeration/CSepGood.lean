import GelfondSarnak.PisotNumeration.CSepPartTwo

/-!
# `c:pisot-separation` at a good scale (case (P))

* `csep_exponents`: the fixed exponents `n₀ = A_1 d + F_1 + 3d + 2` and
  `T₀ = ⌈n₀/ν⌉ + 200d² + A_1 + F_1 + 3`, with `ρ^{A_1}β^{2d+1} ≤ 1` and `ρ^{T₀}β^{n₀} ≤ 1`;
* `csep_at_good_scale`: `CSepAtScale β c ε N` from the core constants, `T₀W ≤ K ≤ HW`,
  `β^{M₀} ≤ NQ^3`, `β^{T₀W} ≤ N`, `N ≥ 1 + 2D` and `Q^{1/20}` above the constants.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Matrix

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- `ρ^T β^n ≤ 1` when `n ≤ νT`. -/
theorem csep_rho_beta_le_one (hP : IsPisot β) (hd : 2 ≤ dimP β) {T n : ℕ}
    (h : (n : ℝ) ≤ csampNu β * T) : csampRho β ^ T * β ^ n ≤ 1 := by
  have hβ : 0 < β := by linarith [hP.2.1]
  rw [csep_rho_pow hP hd, ← Real.rpow_natCast β n, ← Real.rpow_add hβ]
  exact Real.rpow_le_one_of_one_le_of_nonpos hP.2.1.le (by linarith)

/-- The fixed exponents: `n₀ = A_1 d + F_1 + 3d + 2`, `T₀ = ⌈n₀/ν⌉ + 200d² + A_1 + F_1 + 3`. -/
theorem csep_exponents (hP : IsPisot β) (hd : 2 ≤ dimP β) :
    ∃ T₀ n₀ : ℕ, csampRho β ^ csampA1 β * β ^ (2 * dimP β + 1) ≤ 1 ∧
      csampRho β ^ T₀ * β ^ n₀ ≤ 1 ∧
      csampA1 β * (dimP β - 1) + 2 * dimP β + 1 ≤ n₀ ∧ dimP β + csampF1 β ≤ n₀ ∧
      200 * dimP β * dimP β + 1 ≤ T₀ ∧ csampA1 β + 1 ≤ T₀ ∧ csampF1 β + 3 ≤ T₀ ∧
      200 * dimP β * dimP β ≤ csampA1 β ∧ 1 ≤ csampF1 β := by
  obtain ⟨hνA, hA⟩ := csep_A1_ge hP hd
  have hν := csep_nu_pos hP hd
  have hdr : (2 : ℝ) ≤ dimP β := by exact_mod_cast hd
  have hA1n : 200 * dimP β * dimP β ≤ csampA1 β := by
    have : ((200 * dimP β * dimP β : ℕ) : ℝ) ≤ csampA1 β := by
      push_cast
      have : (200 : ℝ) * dimP β * dimP β ≤ 10 ^ 5 * ((dimP β : ℝ) + 1) ^ 2 := by nlinarith
      linarith
    exact_mod_cast this
  have hdd : 4 ≤ dimP β * dimP β := Nat.mul_le_mul hd hd
  have hA1pos : 1 ≤ csampA1 β := by
    have : 200 * dimP β * dimP β = 200 * (dimP β * dimP β) := by ring
    omega
  have hF1 : 1 ≤ csampF1 β := by
    unfold csampF1 csampB1
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega))
      (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) hA1pos)
  set n₀ : ℕ := csampA1 β * dimP β + csampF1 β + 3 * dimP β + 2 with hn₀
  set T₀ : ℕ := ⌈(n₀ : ℝ) / csampNu β⌉₊ + 200 * dimP β * dimP β + csampA1 β + csampF1 β + 3
    with hT₀
  refine ⟨T₀, n₀, ?_, ?_, ?_, by omega, by omega, by omega, by omega, hA1n, hF1⟩
  · refine csep_rho_beta_le_one hP hd ?_
    push_cast
    have : (2 : ℝ) * dimP β + 1 ≤ 10 ^ 5 * ((dimP β : ℝ) + 1) ^ 2 := by nlinarith
    linarith
  · refine csep_rho_beta_le_one hP hd ?_
    have h1 := Nat.le_ceil ((n₀ : ℝ) / csampNu β)
    rw [div_le_iff₀ hν] at h1
    have h2 : ((⌈(n₀ : ℝ) / csampNu β⌉₊ : ℕ) : ℝ) ≤ T₀ := by exact_mod_cast (by omega)
    have h3 := mul_le_mul_of_nonneg_left h2 hν.le
    linarith
  · have : csampA1 β * (dimP β - 1) ≤ csampA1 β * dimP β :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    omega

/-- `c:pisot-separation` at one good scale. -/
theorem csep_at_good_scale (hP : IsPisot β) (hd : 2 ≤ dimP β) (c : Fld β)
    {C₁ C₂ C₃ Dk Dr : ℝ} (hC₁0 : 0 < C₁) (hC₂0 : 0 < C₂) (hC₃0 : 0 < C₃) (hDr0 : 0 ≤ Dr)
    (hC₁ : ∀ (k : Fin (dimP β) → ℤ) (M₀ b : ℕ), k ≠ 0 →
      C₁ * ‖k‖ ^ dimP β < β ^ b → k ᵥ* calgW c M₀ b ≠ 0)
    (hC₂ : ∀ (k ℓ : Fin (dimP β) → ℤ) (M₀ b b' G : ℕ) (σ : Emb β) (U₁ U₂ : ℝ),
      σ ≠ realEmb β → k ≠ 0 → ℓ ≠ 0 → b ≤ M₀ → b' ≤ M₀ → b ≠ b' →
      |xiF β k| ≤ U₁ → (∀ τ : Emb β, τ ≠ realEmb β → ‖τ (calgXi β k)‖ ≤ U₂) →
      C₂ * (‖k‖ + ‖ℓ‖) ^ dimP β * ‖σ (gen β)‖ ^ G < 1 →
      C₂ * β ^ (G * (dimP β - 1)) * (‖k‖ + ‖ℓ‖) ^ dimP β * ‖σ (gen β)‖ ^ b' < 1 →
      (b < b' → C₂ * ‖ℓ‖ * (U₂ + ‖ℓ‖) ^ (dimP β - 1) < β ^ (b' - b)) →
      (b' < b → C₂ * U₁ * ‖ℓ‖ ^ (dimP β - 1) < β ^ (b - b')) →
      k ᵥ* calgW c M₀ b + ℓ ᵥ* calgW c M₀ b' ≠ 0)
    (hC₃ : ∀ (k' : Fin (dimP β - 1) → ℤ) (ℓ : Fin (dimP β) → ℤ) (M₀ b₀ b : ℕ)
      (σ : Emb β), ℓ ≠ 0 → b₀ ≤ b → b ≤ M₀ →
      C₃ * ‖ℓ‖ ^ (dimP β - 1) * (‖ℓ‖ + ‖k'‖) * ‖σ (gen β)‖ ^ b < 1 →
      ((calgNβ β : ℤ) ^ (M₀ - b₀)) • k' + ℓ ᵥ* calgW c M₀ b ≠ 0)
    (hDk : ∀ (k : Fin (dimP β) → ℤ) (U : ℝ), 0 ≤ U →
      (∀ ψ : Emb β, ‖ψ (calgXi β k)‖ ≤ U) → ‖k‖ ≤ Dk * U)
    (hDr : ∀ (k : Fin (dimP β) → ℤ) (M₀ b : ℕ), b ≤ M₀ →
      ‖k ᵥ* calgW c M₀ b‖ ≤ Dr * β ^ M₀ * ‖k‖)
    {σ₀ : Emb β} (hσ₀ne : σ₀ ≠ realEmb β) (hσ₀ : ‖σ₀ (gen β)‖ = csampRho β)
    {T₀ n₀ : ℕ} (hρA : csampRho β ^ csampA1 β * β ^ (2 * dimP β + 1) ≤ 1)
    (hρT : csampRho β ^ T₀ * β ^ n₀ ≤ 1)
    (hn₁ : csampA1 β * (dimP β - 1) + 2 * dimP β + 1 ≤ n₀) (hn₂ : dimP β + csampF1 β ≤ n₀)
    (hT₁ : 200 * dimP β * dimP β + 1 ≤ T₀) (hT₂ : csampA1 β + 1 ≤ T₀)
    (hT₃ : csampF1 β + 3 ≤ T₀) (hA1n : 200 * dimP β * dimP β ≤ csampA1 β)
    (hF1 : 1 ≤ csampF1 β)
    {ε N : ℝ} (hW4 : 4 ≤ csampW β ε N) (hKT : T₀ * csampW β ε N ≤ csampK β ε N)
    (hKH : csampK β ε N ≤ csampH β ε N * csampW β ε N)
    (hM : β ^ csampM0 β ε N ≤ N * csampQ β ε N ^ 3)
    (hTN : β ^ (T₀ * csampW β ε N) ≤ N) (hNr : 1 + 2 * Dr ≤ N)
    (hq₁ : C₁ < csampQ β ε N ^ ((1 : ℝ) / 20))
    (hq₂ : C₂ * 2 ^ dimP β < csampQ β ε N ^ ((1 : ℝ) / 20))
    (hq₃ : 2 * C₃ < csampQ β ε N ^ ((1 : ℝ) / 20))
    (hqD : Dk < csampQ β ε N ^ ((1 : ℝ) / 20)) :
    CSepAtScale β c ε N := by
  have hβ1 : 1 < β := hP.2.1
  have hρ0 := (csep_rho_pos hP hd).le
  have hρ1 := (csep_rho_lt_one hP hd).le
  have hη0 := (csep_etaStar_pos hP hd).le
  have hdη := csep_d_etaStar_le hP hd
  have hdr : (2 : ℝ) ≤ dimP β := by exact_mod_cast hd
  have hη1 : csampEtaStar β ≤ 1 / 100 := by nlinarith
  have hQ1 : 1 ≤ csampQ β ε N := one_le_pow₀ hβ1.le
  have hQ20le : csampQ β ε N ^ ((1 : ℝ) / 20) ≤ csampQ β ε N := by
    calc csampQ β ε N ^ ((1 : ℝ) / 20) ≤ csampQ β ε N ^ (1 : ℝ) :=
          csep_rpow_mono hQ1 (by norm_num)
      _ = csampQ β ε N := Real.rpow_one _
  have hsize : ∀ k : Fin (dimP β) → ℤ, CSampSepRange ε N k →
      (‖k‖ : ℝ) ≤ csampQ β ε N ^ 2 :=
    csep_part_size hDk hP (hqD.le.trans (csep_rpow_mono hQ1 (by norm_num))) (by linarith)
  have hRsK : csampK β ε N ≤ csampRstar β ε N := by unfold csampRstar; omega
  have hRM : csampRstar β ε N ≤ csampM0 β ε N := by
    unfold csampRstar csampM0
    have : csampW β ε N / 2 ≤ 2 * csampW β ε N := by omega
    nlinarith
  have hb₀ : csampB0 β ε N ≤ csampRstar β ε N := by
    unfold csampB0
    have : (csampA1 β + 1) * csampW β ε N ≤ T₀ * csampW β ε N :=
      Nat.mul_le_mul_right _ hT₂
    omega
  have hK1 : (200 * dimP β * dimP β + 1) * csampW β ε N ≤ csampK β ε N := by
    have : (200 * dimP β * dimP β + 1) * csampW β ε N ≤ T₀ * csampW β ε N :=
      Nat.mul_le_mul_right _ hT₁
    omega
  unfold CSepAtScale
  refine ⟨?_, ?_, ?_, hsize, ?_⟩
  · exact csep_part_one c hP hC₁0 hC₁ hK1 (by omega) (hq₁.trans_le hQ20le)
  · exact csep_part_two c hP hC₂0 hC₂ hσ₀ne hσ₀ hρ0 hρ1 hρA hρT hn₁ hW4 hKT hKH hsize hη0
      hdη hq₂
  · exact csep_part_three c hP hC₃0 hC₃ hσ₀ hρ0 hρ1 hρT hn₂ hKT hb₀ hRM hη0 (by linarith)
      hF1 (hq₃.trans_le hQ20le)
  · have hdd : 4 ≤ dimP β * dimP β := Nat.mul_le_mul hd hd
    have e : 200 * dimP β * dimP β = 200 * (dimP β * dimP β) := by ring
    exact csep_part_rows c hP hd hDr0 hDr hT₃ hM hTN hNr (by omega)

end GelfondSarnak.PisotNumeration
