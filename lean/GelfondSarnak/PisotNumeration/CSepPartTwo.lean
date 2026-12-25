import GelfondSarnak.PisotNumeration.CSepParts

/-!
# Part 2 of `c:pisot-separation` at a good scale (case (P))

The size conditions of `csep_core_two` at the parameters `b = rW + u_0`, `b' = R_*`,
`G = A_1W`, `σ = σ₀` with `|σ₀(β)| = ρ`, `U₁ = Q^{7/5}`, `U₂ = Q^{2η_*}`:

* far heights: `C(|k| + |ℓ|)^d ρ^{A_1W} < 1` ("the larger height dominates");
* near heights, `t ≠ 0`: `C β^{A_1W(d−1)} (|k| + |ℓ|)^d ρ^{R_*} < 1` ("`ρ^{−h'} ≫ N^{.19ν} ≫
  Q^{2d(A_1+3)}`");
* `t = 0`, `b < R_*`: `R_* − b ≥ W/4` and `C|ℓ|(Q^{2η_*} + |ℓ|)^{d−1} < β^{R_*−b}`
  (the paper's `R_* − b ≥ .39W`);
* `t = 0`, `b > R_*`: `b − R_* ≥ 3W/2` and `C Q^{7/5}|ℓ|^{d−1} < β^{b−R_*}` (the paper's
  `b − R_* ≥ 1.59W`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Matrix

/-- `C Q^e (x + y)^d P < 1` from `x, y ≤ Q^2`, `P Q^n ≤ 1`, `e + 2d + 1 ≤ n`, `C 2^d < Q`. -/
theorem csep_cond_pow {C Q P x y : ℝ} {d e n : ℕ} (hC : 0 ≤ C) (hQ1 : 1 ≤ Q) (hP0 : 0 ≤ P)
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx : x ≤ Q ^ 2) (hy : y ≤ Q ^ 2) (hPQ : P * Q ^ n ≤ 1)
    (hn : e + 2 * d + 1 ≤ n) (hCQ : C * 2 ^ d < Q) : C * Q ^ e * (x + y) ^ d * P < 1 := by
  have h1 : (x + y) ^ d ≤ 2 ^ d * Q ^ (2 * d) := by
    calc (x + y) ^ d ≤ (2 * Q ^ 2) ^ d := by gcongr; linarith
      _ = 2 ^ d * Q ^ (2 * d) := by rw [mul_pow, ← pow_mul]
  calc C * Q ^ e * (x + y) ^ d * P ≤ C * Q ^ e * (2 ^ d * Q ^ (2 * d)) * P := by gcongr
    _ = (C * 2 ^ d) * Q ^ (e + 2 * d) * P := by rw [pow_add]; ring
    _ < 1 := csep_small_of_pow (by positivity) hQ1 hP0 hPQ (by omega) hCQ

theorem csep_rpow_mono {Q a b : ℝ} (hQ1 : 1 ≤ Q) (h : a ≤ b) : Q ^ a ≤ Q ^ b :=
  Real.rpow_le_rpow_of_exponent_le hQ1 h

/-- The condition for `t = 0`, `b < R_*`. -/
theorem csep_cond_zero_lt {C Q l η x : ℝ} {d : ℕ} (hQ1 : 1 ≤ Q) (hl0 : 0 ≤ l)
    (hl : l ≤ Q ^ η) (hη0 : 0 ≤ η) (hd : 1 ≤ d) (hdη : (d : ℝ) * η ≤ 1 / 100) (hC : 0 ≤ C)
    (hCQ : C * 2 ^ d < Q ^ ((1 : ℝ) / 20)) (hx : Q ^ ((1 : ℝ) / 4) ≤ x) :
    C * l * (Q ^ (2 * η) + l) ^ (d - 1) < x := by
  have hQ0 : 0 < Q := by linarith
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hη1 : η ≤ 1 / 100 := by nlinarith
  have hl1 : l ≤ Q ^ ((1 : ℝ) / 100) := hl.trans (csep_rpow_mono hQ1 hη1)
  have hl2 : l ≤ Q ^ (2 * η) := hl.trans (csep_rpow_mono hQ1 (by linarith))
  have hQη : 1 ≤ Q ^ (2 * η) := Real.one_le_rpow hQ1 (by positivity)
  have h2 : (Q ^ (2 * η) + l) ^ (d - 1) ≤ 2 ^ d * Q ^ ((1 : ℝ) / 50) := by
    calc (Q ^ (2 * η) + l) ^ (d - 1) ≤ (2 * Q ^ (2 * η)) ^ (d - 1) := by gcongr; linarith
      _ ≤ (2 * Q ^ (2 * η)) ^ d := pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _)
      _ = 2 ^ d * Q ^ (2 * η * d) := by
          rw [mul_pow, ← Real.rpow_natCast (Q ^ (2 * η)), ← Real.rpow_mul hQ0.le]
      _ ≤ 2 ^ d * Q ^ ((1 : ℝ) / 50) :=
          mul_le_mul_of_nonneg_left (csep_rpow_mono hQ1 (by nlinarith)) (by positivity)
  calc C * l * (Q ^ (2 * η) + l) ^ (d - 1)
      ≤ C * Q ^ ((1 : ℝ) / 100) * (2 ^ d * Q ^ ((1 : ℝ) / 50)) := by gcongr
    _ = (C * 2 ^ d) * Q ^ ((3 : ℝ) / 100) := by
        rw [show (3 : ℝ) / 100 = 1 / 100 + 1 / 50 by norm_num, Real.rpow_add hQ0]; ring
    _ < Q ^ ((1 : ℝ) / 20) * Q ^ ((3 : ℝ) / 100) :=
        mul_lt_mul_of_pos_right hCQ (by positivity)
    _ = Q ^ ((2 : ℝ) / 25) := by rw [← Real.rpow_add hQ0]; norm_num
    _ ≤ Q ^ ((1 : ℝ) / 4) := csep_rpow_mono hQ1 (by norm_num)
    _ ≤ x := hx

/-- The condition for `t = 0`, `b > R_*`. -/
theorem csep_cond_zero_gt {C Q l η x : ℝ} {d : ℕ} (hQ1 : 1 ≤ Q) (hl1 : 1 ≤ l)
    (hl : l ≤ Q ^ η) (hη0 : 0 ≤ η) (hdη : (d : ℝ) * η ≤ 1 / 100) (hC : 0 ≤ C)
    (hCQ : C < Q ^ ((1 : ℝ) / 20)) (hx : Q ^ ((3 : ℝ) / 2) ≤ x) :
    C * Q ^ ((7 : ℝ) / 5) * l ^ (d - 1) < x := by
  have hQ0 : 0 < Q := by linarith
  have h1 : l ^ (d - 1) ≤ Q ^ ((1 : ℝ) / 100) := by
    calc l ^ (d - 1) ≤ l ^ d := pow_le_pow_right₀ hl1 (Nat.sub_le _ _)
      _ ≤ (Q ^ η) ^ d := by gcongr
      _ = Q ^ (η * d) := by rw [← Real.rpow_natCast (Q ^ η), ← Real.rpow_mul hQ0.le]
      _ ≤ Q ^ ((1 : ℝ) / 100) := csep_rpow_mono hQ1 (by linarith)
  calc C * Q ^ ((7 : ℝ) / 5) * l ^ (d - 1) ≤ C * Q ^ ((7 : ℝ) / 5) * Q ^ ((1 : ℝ) / 100) := by
        gcongr
    _ < Q ^ ((1 : ℝ) / 20) * Q ^ ((7 : ℝ) / 5) * Q ^ ((1 : ℝ) / 100) := by
        gcongr
    _ = Q ^ ((73 : ℝ) / 50) := by rw [← Real.rpow_add hQ0, ← Real.rpow_add hQ0]; norm_num
    _ ≤ Q ^ ((3 : ℝ) / 2) := csep_rpow_mono hQ1 (by norm_num)
    _ ≤ x := hx

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: c:pisot-separation (2) at a good scale (positive heights `b = h + u_0`). -/
theorem csep_part_two (c : Fld β) (hP : IsPisot β) {C₂ : ℝ} (hC₂0 : 0 < C₂)
    (hC₂ : ∀ (k ℓ : Fin (dimP β) → ℤ) (M₀ b b' G : ℕ) (σ : Emb β) (U₁ U₂ : ℝ),
      σ ≠ realEmb β → k ≠ 0 → ℓ ≠ 0 → b ≤ M₀ → b' ≤ M₀ → b ≠ b' →
      |xiF β k| ≤ U₁ → (∀ τ : Emb β, τ ≠ realEmb β → ‖τ (calgXi β k)‖ ≤ U₂) →
      C₂ * (‖k‖ + ‖ℓ‖) ^ dimP β * ‖σ (gen β)‖ ^ G < 1 →
      C₂ * β ^ (G * (dimP β - 1)) * (‖k‖ + ‖ℓ‖) ^ dimP β * ‖σ (gen β)‖ ^ b' < 1 →
      (b < b' → C₂ * ‖ℓ‖ * (U₂ + ‖ℓ‖) ^ (dimP β - 1) < β ^ (b' - b)) →
      (b' < b → C₂ * U₁ * ‖ℓ‖ ^ (dimP β - 1) < β ^ (b - b')) →
      k ᵥ* calgW c M₀ b + ℓ ᵥ* calgW c M₀ b' ≠ 0)
    {σ₀ : Emb β} (hσ₀ne : σ₀ ≠ realEmb β) (hσ₀ : ‖σ₀ (gen β)‖ = csampRho β)
    (hρ0 : 0 ≤ csampRho β) (hρ1 : csampRho β ≤ 1)
    (hρA : csampRho β ^ csampA1 β * β ^ (2 * dimP β + 1) ≤ 1)
    {T₀ n₀ : ℕ} (hρT : csampRho β ^ T₀ * β ^ n₀ ≤ 1)
    (hn₀ : csampA1 β * (dimP β - 1) + 2 * dimP β + 1 ≤ n₀)
    {ε N : ℝ} (hW4 : 4 ≤ csampW β ε N) (hKT : T₀ * csampW β ε N ≤ csampK β ε N)
    (hKH : csampK β ε N ≤ csampH β ε N * csampW β ε N)
    (hsize : ∀ k : Fin (dimP β) → ℤ, CSampSepRange ε N k → (‖k‖ : ℝ) ≤ csampQ β ε N ^ 2)
    (hη0 : 0 ≤ csampEtaStar β) (hdη : (dimP β : ℝ) * csampEtaStar β ≤ 1 / 100)
    (hQ : C₂ * 2 ^ dimP β < csampQ β ε N ^ ((1 : ℝ) / 20)) :
    ∀ r : ℕ, csampA1 β < r → r ≤ csampH β ε N → r * csampW β ε N ≠ csampK β ε N + csampW β ε N →
      ∀ k : Fin (dimP β) → ℤ, CSampSepRange ε N k →
      ∀ ℓ : Fin (dimP β) → ℤ, ℓ ≠ 0 → (‖ℓ‖ : ℝ) ≤ csampQ β ε N ^ csampEtaStar β →
        k ᵥ* calgW c (csampM0 β ε N) (r * csampW β ε N + csampU0 β ε N) +
          ℓ ᵥ* calgW c (csampM0 β ε N) (csampRstar β ε N) ≠ 0 := by
  intro r hr hrH hrK k hk ℓ hℓ hℓQ
  have hβ1 : 1 ≤ β := hP.2.1.le
  have hβ0 : 0 ≤ β := by linarith
  have hd1 : 1 ≤ dimP β := calg_dimP_pos
  set Q := csampQ β ε N with hQdef
  have hQ1 : 1 ≤ Q := one_le_pow₀ hβ1
  have hQ0 : 0 < Q := by linarith
  have hQ20 : Q ^ ((1 : ℝ) / 20) ≤ Q := by
    calc Q ^ ((1 : ℝ) / 20) ≤ Q ^ (1 : ℝ) := csep_rpow_mono hQ1 (by norm_num)
      _ = Q := Real.rpow_one Q
  have h2d : (1 : ℝ) ≤ 2 ^ dimP β := one_le_pow₀ (by norm_num)
  have hCQ : C₂ * 2 ^ dimP β < Q := lt_of_lt_of_le hQ hQ20
  have hCQ' : C₂ < Q ^ ((1 : ℝ) / 20) := lt_of_le_of_lt (le_mul_of_one_le_right hC₂0.le h2d) hQ
  -- the heights
  set W := csampW β ε N with hWdef
  set m := ⌈Real.logb Q N / 5⌉₊ with hm
  have hK : csampK β ε N = W * m := rfl
  have hRs : csampRstar β ε N = W * m + W / 2 := by unfold csampRstar; rw [hK]
  have hu : csampU0 β ε N = W / 10 := rfl
  have hM : csampM0 β ε N = csampH β ε N * W + 2 * W := by unfold csampM0; ring
  rw [hK] at hKT hKH hrK
  have hrW : r * W ≤ csampH β ε N * W := Nat.mul_le_mul_right W hrH
  have hheights := csep_heights (m := m) hW4 hrK
  have hbM : r * W + csampU0 β ε N ≤ csampM0 β ε N := by rw [hu, hM]; omega
  have hRM : csampRstar β ε N ≤ csampM0 β ε N := by rw [hRs, hM]; omega
  have hne : r * W + csampU0 β ε N ≠ csampRstar β ε N := by rw [hu, hRs]; omega
  -- the sizes
  obtain ⟨hk0, hkr, hkn⟩ := hk
  have hkQ := hsize k ⟨hk0, hkr, hkn⟩
  have hl1 := calg_one_le_norm hℓ
  have hlQ : ‖ℓ‖ ≤ Q ^ 2 := by
    refine hℓQ.trans ?_
    calc Q ^ csampEtaStar β ≤ Q ^ ((2 : ℕ) : ℝ) := csep_rpow_mono hQ1 (by
          have : csampEtaStar β ≤ 1 / 100 := by
            have : (1 : ℝ) ≤ dimP β := by exact_mod_cast hd1
            nlinarith
          push_cast; linarith)
      _ = Q ^ 2 := Real.rpow_natCast Q 2
  have hP1 : csampRho β ^ (csampA1 β * W) * Q ^ (2 * dimP β + 1) ≤ 1 :=
    csep_rho_pow_mul_le hρ0 hβ0 hρA
  have hP2 : csampRho β ^ (T₀ * W) * Q ^ n₀ ≤ 1 := csep_rho_pow_mul_le hρ0 hβ0 hρT
  refine hC₂ k ℓ (csampM0 β ε N) _ _ (csampA1 β * W) σ₀ (Q ^ ((7 : ℝ) / 5))
    (Q ^ (2 * csampEtaStar β)) hσ₀ne hk0 hℓ hbM hRM hne ?_ hkn ?_ ?_ ?_ ?_
  · rw [← coe_calgXi]; exact hkr
  · -- far heights
    rw [hσ₀]
    have := csep_cond_pow (e := 0) hC₂0.le hQ1 (by positivity) (norm_nonneg k) (norm_nonneg ℓ)
      hkQ hlQ hP1 (by omega) hCQ
    simpa using this
  · -- near heights, `t ≠ 0`
    rw [hσ₀]
    have hRP : csampRho β ^ csampRstar β ε N ≤ csampRho β ^ (T₀ * W) :=
      pow_le_pow_of_le_one hρ0 hρ1 (by rw [hRs]; omega)
    have hB : β ^ (csampA1 β * W * (dimP β - 1)) = Q ^ (csampA1 β * (dimP β - 1)) := by
      rw [hQdef, csampQ, ← pow_mul]; congr 1; ring
    have := csep_cond_pow (e := csampA1 β * (dimP β - 1)) hC₂0.le hQ1 (by positivity)
      (norm_nonneg k) (norm_nonneg ℓ) hkQ hlQ hP2 (by omega) hCQ
    rw [hB]
    calc C₂ * Q ^ (csampA1 β * (dimP β - 1)) * (‖k‖ + ‖ℓ‖) ^ dimP β *
          csampRho β ^ csampRstar β ε N
        ≤ C₂ * Q ^ (csampA1 β * (dimP β - 1)) * (‖k‖ + ‖ℓ‖) ^ dimP β *
          csampRho β ^ (T₀ * W) := by gcongr
      _ < 1 := this
  · -- `t = 0`, `b < R_*`
    intro hlt
    have hx : Q ^ ((1 : ℝ) / 4) ≤ β ^ (csampRstar β ε N - (r * W + csampU0 β ε N)) := by
      have h4 : W ≤ 4 * (csampRstar β ε N - (r * W + csampU0 β ε N)) := by
        rw [hu, hRs]; omega
      have := csep_rpow_root_le (n := 4) (by norm_num) hQ0.le (by positivity)
        (show Q ≤ (β ^ (csampRstar β ε N - (r * W + csampU0 β ε N))) ^ 4 by
          rw [← pow_mul, hQdef, csampQ, mul_comm]; exact pow_le_pow_right₀ hβ1 h4)
      convert this using 2; norm_num
    exact csep_cond_zero_lt hQ1 (norm_nonneg ℓ) hℓQ hη0 hd1 hdη hC₂0.le hQ hx
  · -- `t = 0`, `b > R_*`
    intro hgt
    have hx : Q ^ ((3 : ℝ) / 2) ≤ β ^ (r * W + csampU0 β ε N - csampRstar β ε N) := by
      have h3 : 3 * W ≤ 2 * (r * W + csampU0 β ε N - csampRstar β ε N) := by
        rw [hu, hRs]; omega
      have := csep_rpow_root_le (n := 2) (by norm_num) (by positivity) (by positivity)
        (show Q ^ 3 ≤ (β ^ (r * W + csampU0 β ε N - csampRstar β ε N)) ^ 2 by
          rw [← pow_mul, hQdef, csampQ, ← pow_mul]
          exact pow_le_pow_right₀ hβ1 (by omega))
      calc Q ^ ((3 : ℝ) / 2) = (Q ^ 3) ^ (((2 : ℕ) : ℝ)⁻¹) := by
            rw [← Real.rpow_natCast Q 3, ← Real.rpow_mul hQ0.le]; norm_num
        _ ≤ _ := this
    exact csep_cond_zero_gt hQ1 hl1 hℓQ hη0 hdη hC₂0.le hCQ' hx

end GelfondSarnak.PisotNumeration
