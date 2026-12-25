import GelfondSarnak.PisotNumeration.COstLConcB

/-!
# Ostrowski local estimate: the error terms of the lower bound are `O(σ)`

The explicit error of `costl_unit_bound` is at most `K₀ σ` when `Δ = σ/Q`, `q_{h_1} Δ ≪ σ`,
the grid mesh is `≍ Δ`, `N^{-4} ≤ Δ/2`, the discrepancy is `≤ σ Δ` and `P ≤ 2σT`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset GelfondSarnak

/-- The constant of the error terms. -/
def costlK₀ (A J nC : ℕ) (C₀ : ℝ) : ℝ :=
  8 * (2 : ℝ) ^ J * (nC : ℝ) * (J : ℝ) * ((A : ℝ) + 1) + 1 +
    10 * (2 : ℝ) ^ J * (nC : ℝ) * ((A : ℝ) + 1) + 10 * (2 : ℝ) ^ J * (nC : ℝ) * ((A : ℝ) + 1) +
    2 * (J : ℝ) * (2 : ℝ) ^ J * (nC : ℝ) *
      (20 * ((A : ℝ) + 1) + 6 * C₀ * (88 * ((A : ℝ) + 7) + 1) * ((A : ℝ) + 1)) +
    12 * (2 : ℝ) ^ J

lemma costl_err_le {A J nC r n P T : ℕ} {σ Δ ν D C₀ ρq q₁ K : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hΔ0 : 0 < Δ) (hC₀ : 0 ≤ C₀) (hKd : K = C₀ * Δ ^ 2) (hrn : r ≤ nC) (hq₁0 : 0 ≤ q₁)
    (hq₁ : q₁ * Δ ≤ (A + 1) * σ) (hρq0 : 0 ≤ ρq) (hρq : ρq * Δ ≤ (A + 1) * σ) (hn : 0 < n)
    (hn1 : 1 / (n : ℝ) ≤ 2 * Δ) (hn2 : (n : ℝ) * Δ ≤ 1) (hν0 : 0 ≤ ν) (hν : ν ≤ Δ / 2)
    (hD0 : 0 ≤ D) (hD : D ≤ σ * Δ) (hT : 0 < T) (hPT : (P : ℝ) ≤ 2 * σ * T) :
    2 * (2 ^ J * r * (2 * q₁) * (J * (1 / n))) +
        (n * D + 2 ^ J * r * (2 * q₁) * (2 / n + D)) +
        2 * (2 ^ J * (r * (2 * q₁ * (3 * ν + D)))) +
        2 * (J * (2 ^ J * (nC * (2 * q₁ * (9 * Δ + D) +
          K * (88 * (A + 7) + 1) * ρq * (4 * Δ + 2 * Δ) / Δ ^ 2)))) +
        vdError J P T ≤ costlK₀ A J nC C₀ * σ := by
  have hrn' : (r : ℝ) ≤ nC := by exact_mod_cast hrn
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have h2J : (0 : ℝ) ≤ 2 ^ J := by positivity
  have hA : (0 : ℝ) ≤ (A : ℝ) + 1 := by positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  -- elementary products
  have e1 : q₁ * (1 / n) ≤ 2 * (A + 1) * σ := by
    calc q₁ * (1 / n) ≤ q₁ * (2 * Δ) := mul_le_mul_of_nonneg_left hn1 hq₁0
      _ = 2 * (q₁ * Δ) := by ring
      _ ≤ 2 * ((A + 1) * σ) := by linarith
      _ = 2 * (A + 1) * σ := by ring
  have e2 : (n : ℝ) * D ≤ σ := by
    calc (n : ℝ) * D ≤ n * (σ * Δ) := mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg n)
      _ = σ * (n * Δ) := by ring
      _ ≤ σ * 1 := mul_le_mul_of_nonneg_left hn2 hσ0.le
      _ = σ := mul_one σ
  have e3 : q₁ * (2 / n + D) ≤ 5 * (A + 1) * σ := by
    have h1 : q₁ * (2 / n) ≤ 4 * (A + 1) * σ := by
      have : q₁ * (2 / n) = 2 * (q₁ * (1 / n)) := by ring
      linarith
    have h2 : q₁ * D ≤ (A + 1) * σ := by
      calc q₁ * D ≤ q₁ * (σ * Δ) := mul_le_mul_of_nonneg_left hD hq₁0
        _ = σ * (q₁ * Δ) := by ring
        _ ≤ 1 * (q₁ * Δ) := mul_le_mul_of_nonneg_right hσ1 (by positivity)
        _ ≤ (A + 1) * σ := by linarith
    rw [mul_add]
    linarith
  have e4 : q₁ * (3 * ν + D) ≤ (5 / 2) * (A + 1) * σ := by
    have h1 : q₁ * ν ≤ q₁ * (Δ / 2) := mul_le_mul_of_nonneg_left hν hq₁0
    have h2 : q₁ * D ≤ q₁ * (σ * Δ) := mul_le_mul_of_nonneg_left hD hq₁0
    have h3 : q₁ * (σ * Δ) ≤ q₁ * Δ := by
      have : q₁ * (σ * Δ) = σ * (q₁ * Δ) := by ring
      rw [this]
      exact mul_le_of_le_one_left (by positivity) hσ1
    rw [mul_add, show q₁ * (3 * ν) = 3 * (q₁ * ν) by ring]
    have : q₁ * (Δ / 2) = (q₁ * Δ) / 2 := by ring
    linarith
  have e5 : q₁ * (9 * Δ + D) ≤ 10 * (A + 1) * σ := by
    have h2 : q₁ * D ≤ q₁ * (σ * Δ) := mul_le_mul_of_nonneg_left hD hq₁0
    have h3 : q₁ * (σ * Δ) ≤ q₁ * Δ := by
      have : q₁ * (σ * Δ) = σ * (q₁ * Δ) := by ring
      rw [this]
      exact mul_le_of_le_one_left (by positivity) hσ1
    rw [mul_add, show q₁ * (9 * Δ) = 9 * (q₁ * Δ) by ring]
    linarith
  have e6 : K * (88 * (A + 7) + 1) * ρq * (4 * Δ + 2 * Δ) / Δ ^ 2 ≤
      6 * C₀ * (88 * (A + 7) + 1) * (A + 1) * σ := by
    rw [hKd]
    have : C₀ * Δ ^ 2 * (88 * (A + 7) + 1) * ρq * (4 * Δ + 2 * Δ) / Δ ^ 2 =
        6 * C₀ * (88 * (A + 7) + 1) * (ρq * Δ) := by field_simp; ring
    rw [this]
    have hc : 0 ≤ 6 * C₀ * (88 * ((A : ℝ) + 7) + 1) := by positivity
    calc 6 * C₀ * (88 * ((A : ℝ) + 7) + 1) * (ρq * Δ) ≤
        6 * C₀ * (88 * ((A : ℝ) + 7) + 1) * ((A + 1) * σ) := mul_le_mul_of_nonneg_left hρq hc
      _ = _ := by ring
  have e7 : vdError J P T ≤ 12 * 2 ^ J * σ := by
    unfold vdError
    have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
    rw [div_le_iff₀ hT0]
    have h1 : (2 : ℝ) ^ J - 1 ≤ 2 ^ J := by linarith
    have h2 : 0 ≤ (2 : ℝ) ^ J - 1 := by
      have : (1 : ℝ) ≤ 2 ^ J := one_le_pow₀ (by norm_num)
      linarith
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg P
    calc 6 * ((2 : ℝ) ^ J - 1) * P ≤ 6 * 2 ^ J * (2 * σ * T) := by gcongr
      _ = 12 * 2 ^ J * σ * T := by ring
  -- the five terms
  have t2 : 2 * (2 ^ J * r * (2 * q₁) * (J * (1 / n))) ≤ 8 * 2 ^ J * nC * J * (A + 1) * σ := by
    calc 2 * (2 ^ J * r * (2 * q₁) * (J * (1 / n))) = 4 * 2 ^ J * r * J * (q₁ * (1 / n)) := by
          ring
      _ ≤ 4 * 2 ^ J * nC * J * (2 * (A + 1) * σ) := by gcongr
      _ = _ := by ring
  have t3 : (n * D + 2 ^ J * r * (2 * q₁) * (2 / n + D)) ≤
      σ + 10 * 2 ^ J * nC * (A + 1) * σ := by
    have : 2 ^ J * r * (2 * q₁) * (2 / n + D) = 2 * 2 ^ J * r * (q₁ * (2 / n + D)) := by ring
    rw [this]
    have h : 2 * 2 ^ J * r * (q₁ * (2 / n + D)) ≤ 2 * 2 ^ J * nC * (5 * (A + 1) * σ) := by
      gcongr
    have : 2 * 2 ^ J * (nC : ℝ) * (5 * (A + 1) * σ) = 10 * 2 ^ J * nC * (A + 1) * σ := by ring
    linarith
  have t4 : 2 * (2 ^ J * (r * (2 * q₁ * (3 * ν + D)))) ≤ 10 * 2 ^ J * nC * (A + 1) * σ := by
    calc 2 * (2 ^ J * (r * (2 * q₁ * (3 * ν + D)))) = 4 * 2 ^ J * r * (q₁ * (3 * ν + D)) := by
          ring
      _ ≤ 4 * 2 ^ J * nC * ((5 / 2) * (A + 1) * σ) := by gcongr
      _ = _ := by ring
  have t5 : 2 * (J * (2 ^ J * (nC * (2 * q₁ * (9 * Δ + D) +
          K * (88 * (A + 7) + 1) * ρq * (4 * Δ + 2 * Δ) / Δ ^ 2)))) ≤
      2 * J * 2 ^ J * nC * (20 * (A + 1) + 6 * C₀ * (88 * (A + 7) + 1) * (A + 1)) * σ := by
    have h : 2 * q₁ * (9 * Δ + D) +
        K * (88 * (A + 7) + 1) * ρq * (4 * Δ + 2 * Δ) / Δ ^ 2 ≤
          (20 * (A + 1) + 6 * C₀ * (88 * (A + 7) + 1) * (A + 1)) * σ := by
      have : 2 * q₁ * (9 * Δ + D) = 2 * (q₁ * (9 * Δ + D)) := by ring
      have h' : (20 * ((A : ℝ) + 1) + 6 * C₀ * (88 * (A + 7) + 1) * (A + 1)) * σ =
          2 * (10 * (A + 1) * σ) + 6 * C₀ * (88 * (A + 7) + 1) * (A + 1) * σ := by ring
      linarith
    calc 2 * (J * (2 ^ J * (nC * (2 * q₁ * (9 * Δ + D) +
          K * (88 * (A + 7) + 1) * ρq * (4 * Δ + 2 * Δ) / Δ ^ 2)))) ≤
        2 * (J * (2 ^ J * (nC * ((20 * (A + 1) + 6 * C₀ * (88 * (A + 7) + 1) * (A + 1)) *
          σ)))) := by gcongr
      _ = _ := by ring
  have hK : costlK₀ A J nC C₀ * σ = 8 * 2 ^ J * nC * J * (A + 1) * σ + σ +
      10 * 2 ^ J * nC * (A + 1) * σ + 10 * 2 ^ J * nC * (A + 1) * σ +
      2 * J * 2 ^ J * nC * (20 * (A + 1) + 6 * C₀ * (88 * (A + 7) + 1) * (A + 1)) * σ +
      12 * 2 ^ J * σ := by
    unfold costlK₀; ring
  rw [hK]
  linarith

end GelfondSarnak.PisotNumeration.COst
