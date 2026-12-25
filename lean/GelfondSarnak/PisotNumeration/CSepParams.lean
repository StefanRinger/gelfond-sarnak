import GelfondSarnak.PisotNumeration.CSepRho

/-!
# The scale parameters of Section `c:pisot-lower` for large `N`

For `W = ⌊ε log_β N⌋`, `Q = β^W`, `H = ⌈log_Q N⌉`, `M_0 = (H+2)W`, `K = W⌈(log_Q N)/5⌉`
(`csampW`, …): with `ε (5T_0) ≤ 1` and `N` large,

* `W ≥ W_min`, `T_0 W ≤ K ≤ HW` ("`N^{.19} ≤ β^K`" in the form `K ≥ L/5 ≥ W/(5ε)`),
* `β^{M_0} ≤ N Q^3` and `β^{T_0W} ≤ N`.

Also the elementary facts about the fixed exponents: `ν A_1 ≥ 10^5 (d+1)^2`,
`A_1 ≥ 10^5 (d+1)^2`, `0 < η_*`, `d η_* ≤ 1/100`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem csep_logb_Q (hP : IsPisot β) {ε N : ℝ} (hW : 1 ≤ csampW β ε N) :
    Real.logb (csampQ β ε N) N = Real.logb β N / csampW β ε N := by
  have hβ : 0 < β := by linarith [hP.2.1]
  have hl : Real.log β ≠ 0 := (Real.log_pos hP.2.1).ne'
  have hW0 : (csampW β ε N : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ csampW β ε N := by exact_mod_cast hW
                                          linarith
  unfold csampQ
  rw [Real.logb, Real.logb, Real.log_pow]
  field_simp

/-- The scale facts for large `N`. -/
theorem csep_scale (hP : IsPisot β) {ε : ℝ} (hε : 0 < ε) {T₀ : ℕ} (hT₀ : 1 ≤ T₀)
    (hεT : ε * (5 * T₀) ≤ 1) (Wmin : ℕ) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      Wmin ≤ csampW β ε N ∧ 1 ≤ csampW β ε N ∧ T₀ * csampW β ε N ≤ csampK β ε N ∧
      csampK β ε N ≤ csampH β ε N * csampW β ε N ∧
      β ^ csampM0 β ε N ≤ N * csampQ β ε N ^ 3 ∧ β ^ (T₀ * csampW β ε N) ≤ N ∧ 1 ≤ N := by
  have hβ1 : 1 < β := hP.2.1
  have hβ : 0 < β := by linarith
  refine ⟨max 1 (β ^ (((Wmin : ℝ) + 1) / ε)), fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN0 : 0 < N := by linarith
  set L := Real.logb β N with hL
  have hNL : N = β ^ L := (Real.rpow_logb hβ hβ1.ne' hN0).symm
  have hLlow : ((Wmin : ℝ) + 1) / ε ≤ L := by
    have h1 : β ^ (((Wmin : ℝ) + 1) / ε) ≤ N := le_trans (le_max_right _ _) hN
    have := Real.logb_le_logb_of_le (b := β) hβ1 (by positivity) h1
    rwa [Real.logb_rpow hβ hβ1.ne'] at this
  have hεL : (Wmin : ℝ) + 1 ≤ ε * L := by
    rw [div_le_iff₀ hε] at hLlow; linarith
  have hL0 : 0 ≤ L := by
    have : 0 ≤ ((Wmin : ℝ) + 1) / ε := by positivity
    linarith
  set W := csampW β ε N with hWdef
  have hWfl : W = ⌊ε * L⌋₊ := rfl
  have hWmin : Wmin + 1 ≤ W := by
    rw [hWfl]; exact Nat.le_floor (by push_cast; exact hεL)
  have hW1 : 1 ≤ W := by omega
  have hWr : (W : ℝ) ≤ ε * L := by rw [hWfl]; exact Nat.floor_le (by positivity)
  have hW0 : (0 : ℝ) < W := by exact_mod_cast hW1
  have hT : (T₀ : ℝ) * W ≤ L / 5 := by
    have h5 : (T₀ : ℝ) * W ≤ T₀ * (ε * L) := mul_le_mul_of_nonneg_left hWr (by positivity)
    have : (T₀ : ℝ) * (ε * L) ≤ L / 5 := by nlinarith
    linarith
  have hT1 : (1 : ℝ) ≤ T₀ := by exact_mod_cast hT₀
  have hWL5 : (W : ℝ) ≤ L / 5 := by nlinarith
  have hlogQ := csep_logb_Q hP (ε := ε) (N := N) hW1
  -- `K`
  have hKdef : csampK β ε N = W * ⌈Real.logb (csampQ β ε N) N / 5⌉₊ := rfl
  have hKlow : L / 5 ≤ (csampK β ε N : ℝ) := by
    rw [hKdef, hlogQ]; push_cast
    have := Nat.le_ceil (L / W / 5)
    calc L / 5 = W * (L / W / 5) := by field_simp
      _ ≤ W * (⌈L / W / 5⌉₊ : ℝ) := mul_le_mul_of_nonneg_left this hW0.le
  have hKup : (csampK β ε N : ℝ) < L / 5 + W := by
    rw [hKdef, hlogQ]; push_cast
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ L / W / 5)
    calc (W : ℝ) * (⌈L / W / 5⌉₊ : ℝ) < W * (L / W / 5 + 1) := mul_lt_mul_of_pos_left this hW0
      _ = L / 5 + W := by field_simp
  -- `H`
  have hHdef : csampH β ε N = ⌈Real.logb (csampQ β ε N) N⌉₊ := rfl
  have hHlow : L ≤ (csampH β ε N : ℝ) * W := by
    rw [hHdef, hlogQ]
    have := Nat.le_ceil (L / W)
    calc L = L / W * W := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right this hW0.le
  have hHup : (csampH β ε N : ℝ) * W < L + W := by
    rw [hHdef, hlogQ]
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ L / W)
    calc (⌈L / W⌉₊ : ℝ) * W < (L / W + 1) * W := mul_lt_mul_of_pos_right this hW0
      _ = L + W := by field_simp
  refine ⟨by omega, hW1, ?_, ?_, ?_, ?_, hN1⟩
  · have : ((T₀ * W : ℕ) : ℝ) ≤ csampK β ε N := by push_cast; linarith
    exact_mod_cast this
  · have : (csampK β ε N : ℝ) ≤ ((csampH β ε N * W : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have hM : (csampM0 β ε N : ℝ) ≤ L + 3 * W := by
      unfold csampM0; push_cast
      rw [← hWdef]
      linarith
    calc β ^ csampM0 β ε N = β ^ ((csampM0 β ε N : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ β ^ (L + ((W * 3 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hβ1.le (by push_cast; linarith)
      _ = N * csampQ β ε N ^ 3 := by
          rw [Real.rpow_add hβ, ← hNL, Real.rpow_natCast, csampQ, ← hWdef, ← pow_mul]
  · calc β ^ (T₀ * W) = β ^ ((T₀ * W : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ β ^ L := Real.rpow_le_rpow_of_exponent_le hβ1.le (by push_cast; linarith)
      _ = N := hNL.symm

/-! ### The fixed exponents -/

theorem csep_A1_ge (hP : IsPisot β) (hd : 2 ≤ dimP β) :
    (10 : ℝ) ^ 5 * ((dimP β : ℝ) + 1) ^ 2 ≤ csampNu β * csampA1 β ∧
      (10 : ℝ) ^ 5 * ((dimP β : ℝ) + 1) ^ 2 ≤ csampA1 β := by
  have hν := csep_nu_pos hP hd
  have hν1 := csep_nu_le_one hP hd
  have h := Nat.le_ceil ((10 : ℝ) ^ 5 * ((dimP β : ℝ) + 1) ^ 2 / csampNu β)
  rw [div_le_iff₀' hν] at h
  have hA : 0 ≤ (csampA1 β : ℝ) := Nat.cast_nonneg _
  refine ⟨h, ?_⟩
  unfold csampA1 at hA ⊢
  nlinarith

theorem csep_etaStar_pos (hP : IsPisot β) (hd : 2 ≤ dimP β) : 0 < csampEtaStar β := by
  unfold csampEtaStar
  have := csep_nu_pos hP hd
  have : (0 : ℝ) < dimP β := by exact_mod_cast (by omega : 0 < dimP β)
  positivity

theorem csep_d_etaStar_le (hP : IsPisot β) (hd : 2 ≤ dimP β) :
    (dimP β : ℝ) * csampEtaStar β ≤ 1 / 100 := by
  unfold csampEtaStar
  have := csep_nu_le_one hP hd
  have h0 : (0 : ℝ) < dimP β := by exact_mod_cast (by omega : 0 < dimP β)
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

end GelfondSarnak.PisotNumeration
