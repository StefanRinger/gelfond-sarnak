import GelfondSarnak.PisotNumeration.CLocStatement
import GelfondSarnak.PisotNumeration.CSepParams

/-!
# The scale `W = ⌊ε log_β N⌋`, `Q = β^W` for large `N`

Elementary facts used in the proof of the paper, c:pisot-local: `Q ≍ N^ε` (with the factor
`β`), `log_Q N ≍ 1/ε`, `Q` large.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The scale facts of the local theorem for large `N`. -/
theorem cloc_scale (hP : IsPisot β) {ε : ℝ} (hε : 0 < ε) (X₀ : ℝ) (hX₀ : 1 ≤ X₀) :
    ∃ N₀ : ℝ, 1 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      1 ≤ N ∧ 1 ≤ csampW β ε N ∧ (csampW β ε N : ℝ) ≤ ε * Real.logb β N ∧
      ε * Real.logb β N / 2 ≤ csampW β ε N ∧
      X₀ ≤ csampQ β ε N ∧ csampQ β ε N ≤ N ^ ε ∧ N ^ ε ≤ β * csampQ β ε N ∧
      1 / ε ≤ Real.logb (csampQ β ε N) N ∧ Real.logb (csampQ β ε N) N ≤ 2 / ε := by
  have hβ1 : 1 < β := hP.2.1
  have hβ : 0 < β := by linarith
  have hlX : 0 ≤ Real.logb β X₀ := Real.logb_nonneg hβ1 hX₀
  refine ⟨max 1 (β ^ ((2 + 2 * Real.logb β X₀) / ε)), le_max_left _ _, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN0 : 0 < N := by linarith
  set L := Real.logb β N with hL
  have hNL : N = β ^ L := (Real.rpow_logb hβ hβ1.ne' hN0).symm
  have hLlow : (2 + 2 * Real.logb β X₀) / ε ≤ L := by
    have h1 : β ^ ((2 + 2 * Real.logb β X₀) / ε) ≤ N := le_trans (le_max_right _ _) hN
    have := Real.logb_le_logb_of_le (b := β) hβ1 (by positivity) h1
    rwa [Real.logb_rpow hβ hβ1.ne'] at this
  have hεL : 2 + 2 * Real.logb β X₀ ≤ ε * L := by
    rw [div_le_iff₀ hε] at hLlow; linarith
  have hL0 : 0 < L := by
    have : 0 < (2 + 2 * Real.logb β X₀) / ε := by positivity
    linarith
  set W := csampW β ε N with hWdef
  have hWfl : W = ⌊ε * L⌋₊ := rfl
  have hWr : (W : ℝ) ≤ ε * L := by rw [hWfl]; exact Nat.floor_le (by positivity)
  have hWl : ε * L < W + 1 := by rw [hWfl]; exact Nat.lt_floor_add_one _
  have hW2 : ε * L / 2 ≤ W := by linarith
  have hW1 : 1 ≤ W := by
    have : (1 : ℝ) ≤ W := by linarith
    exact_mod_cast this
  have hW0 : (0 : ℝ) < W := by exact_mod_cast hW1
  have hQ : csampQ β ε N = β ^ (W : ℝ) := by rw [csampQ, Real.rpow_natCast]
  have hNe : N ^ ε = β ^ (ε * L) := by
    rw [hNL, ← Real.rpow_mul hβ.le]; ring_nf
  have hlogQ := csep_logb_Q hP (ε := ε) (N := N) hW1
  refine ⟨hN1, hW1, hWr, hW2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hQ]
    calc X₀ = β ^ Real.logb β X₀ := (Real.rpow_logb hβ hβ1.ne' (by linarith)).symm
      _ ≤ β ^ (W : ℝ) := Real.rpow_le_rpow_of_exponent_le hβ1.le (by linarith)
  · rw [hQ, hNe]; exact Real.rpow_le_rpow_of_exponent_le hβ1.le hWr
  · rw [hQ, hNe]
    calc β ^ (ε * L) ≤ β ^ ((W : ℝ) + 1) := Real.rpow_le_rpow_of_exponent_le hβ1.le hWl.le
      _ = β * β ^ (W : ℝ) := by rw [Real.rpow_add hβ, Real.rpow_one]; ring
  · rw [hlogQ, ← hL, le_div_iff₀ hW0, one_div, inv_mul_le_iff₀ hε]; exact hWr
  · rw [hlogQ, ← hL, div_le_iff₀ hW0]
    calc L = 2 / ε * (ε * L / 2) := by field_simp
      _ ≤ 2 / ε * W := mul_le_mul_of_nonneg_left hW2 (by positivity)

end GelfondSarnak.PisotNumeration
