import GelfondSarnak.PisotNumeration.CUpStatement
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Numerical lemmas for the final assembly of c:upper-tree

Paper: c:upper-tree. Elementary power bounds used when the parameters `ε₀`, `C`, `c`, `N₀`
and `A_max` are chosen: with `Q ≤ K_q N^ε`, a power `Q^n` is at most `N^{b + nε}` once
`K_q^n ≤ N^b`, and every fixed constant is eventually below a positive power of `N`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open Filter

/-- A power of `Q ≤ K_q N^ε` is at most `N^c` once `K_q^n ≤ N^b` and `n ε + b ≤ c`. -/
theorem cupU_pow_le {Kq N Q ε b c : ℝ} (n : ℕ) (hN : 1 ≤ N) (hQ0 : 0 ≤ Q)
    (hQ : Q ≤ Kq * N ^ ε) (hK : Kq ^ n ≤ N ^ b) (hc : (n : ℝ) * ε + b ≤ c) :
    Q ^ n ≤ N ^ c := by
  have hNpos : 0 < N := by linarith
  have h1 : Q ^ n ≤ (Kq * N ^ ε) ^ n := pow_le_pow_left₀ hQ0 hQ n
  have h2 : (Kq * N ^ ε) ^ n = Kq ^ n * N ^ ((n : ℝ) * ε) := by
    rw [mul_pow, ← Real.rpow_natCast (N ^ ε), ← Real.rpow_mul hNpos.le, mul_comm ε]
  have h3 : Kq ^ n * N ^ ((n : ℝ) * ε) ≤ N ^ b * N ^ ((n : ℝ) * ε) :=
    mul_le_mul_of_nonneg_right hK (by positivity)
  have h4 : N ^ b * N ^ ((n : ℝ) * ε) = N ^ ((n : ℝ) * ε + b) := by
    rw [Real.rpow_add hNpos, mul_comm]
  have h5 : N ^ ((n : ℝ) * ε + b) ≤ N ^ c := Real.rpow_le_rpow_of_exponent_le hN hc
  calc Q ^ n ≤ _ := h1
    _ = _ := h2
    _ ≤ _ := h3
    _ = _ := h4
    _ ≤ _ := h5

/-- Every constant is eventually below a fixed positive power of `N`. -/
theorem cupU_eventually_le_rpow {b : ℝ} (hb : 0 < b) (M : ℝ) :
    ∀ᶠ N : ℝ in atTop, M ≤ N ^ b :=
  (tendsto_rpow_atTop hb).eventually_ge_atTop M

/-- Splitting a power of `N`. -/
theorem cupU_rpow_split {N : ℝ} (hN : 0 < N) (a b : ℝ) : N ^ (a + b) = N ^ a * N ^ b :=
  Real.rpow_add hN a b

/-- `N^{1.76} · N^{0.24} = N²`. -/
theorem cupU_rpow_176_24 {N : ℝ} (hN : 0 < N) :
    N ^ (176 / 100 : ℝ) * N ^ (24 / 100 : ℝ) = N ^ 2 := by
  rw [← Real.rpow_add hN, ← Real.rpow_natCast]; norm_num

/-- `N^{0.76} · N = N^{1.76}`. -/
theorem cupU_rpow_76_one {N : ℝ} (hN : 0 < N) :
    N ^ (76 / 100 : ℝ) * N = N ^ (176 / 100 : ℝ) := by
  have h : N ^ (76 / 100 : ℝ) * N ^ (1 : ℝ) = N ^ (176 / 100 : ℝ) := by
    rw [← Real.rpow_add hN]; norm_num
  rwa [Real.rpow_one] at h

/-- `N^{0.12} · N^{0.12} · N^{1.76} = N²`. -/
theorem cupU_rpow_12_12_176 {N : ℝ} (hN : 0 < N) :
    N ^ (12 / 100 : ℝ) * N ^ (12 / 100 : ℝ) * N ^ (176 / 100 : ℝ) = N ^ 2 := by
  rw [← Real.rpow_add hN, ← Real.rpow_add hN, ← Real.rpow_natCast]; norm_num

end GelfondSarnak.PisotNumeration
