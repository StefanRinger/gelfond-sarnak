import GelfondSarnak.PisotNumeration.CSampLocalHyp

/-!
# The scale parameters of Section `c:pisot-lower` for large `N`

Paper, Section `c:pisot-lower` (parameter block before Lemma `c:pisot-separation`): "Notice
`N^{.19} ≤ β^K ≤ β^{R_*} ≤ N^{.21}` for small fixed `ε`."

For `0 < ε ≤ 1/100` and large `N`, with `L = log_β N` (`csmp3_scale`):
`1 ≤ W ≤ εL`, `L ≤ HW < L + W`, `L/5 ≤ K < L/5 + W`. Consequences (`csmp3_pow_facts`):
`N ≤ β^{HW}`, `N^{1/5} ≤ β^{R_*} ≤ N^{1/5 + 2ε}`, `1 < Q ≤ N^ε`, `β^{M_0} ≤ N Q^3`,
`T ≤ 2 N^{εF_2}`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem csmp3_logb_Q (hP : IsPisot β) {ε N : ℝ} (hW : 1 ≤ csampW β ε N) :
    Real.logb (csampQ β ε N) N = Real.logb β N / csampW β ε N := by
  have hβ : 0 < β := by linarith [hP.2.1]
  have hl : Real.log β ≠ 0 := (Real.log_pos hP.2.1).ne'
  have hW0 : (csampW β ε N : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ csampW β ε N := by exact_mod_cast hW
    linarith
  unfold csampQ
  rw [Real.logb, Real.logb, Real.log_pow]
  field_simp

/-- The scale parameters for large `N` (in terms of `L = log_β N`). -/
theorem csmp3_scale (hP : IsPisot β) {ε : ℝ} (hε : 0 < ε) (Wmin : ℕ) :
    ∃ N₀ : ℝ, 1 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      Wmin ≤ csampW β ε N ∧ 1 ≤ csampW β ε N ∧
      (csampW β ε N : ℝ) ≤ ε * Real.logb β N ∧
      ε * Real.logb β N < csampW β ε N + 1 ∧
      Real.logb β N ≤ (csampH β ε N : ℝ) * csampW β ε N ∧
      (csampH β ε N : ℝ) * csampW β ε N < Real.logb β N + csampW β ε N ∧
      Real.logb β N / 5 ≤ (csampK β ε N : ℝ) ∧
      (csampK β ε N : ℝ) < Real.logb β N / 5 + csampW β ε N := by
  have hβ1 : 1 < β := hP.2.1
  have hβ : 0 < β := by linarith
  refine ⟨max 1 (β ^ (((Wmin : ℝ) + 1) / ε)), le_max_left _ _, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN0 : 0 < N := by linarith
  set L := Real.logb β N with hL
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
  have hWl : ε * L < (W : ℝ) + 1 := by rw [hWfl]; exact Nat.lt_floor_add_one _
  have hW0 : (0 : ℝ) < W := by exact_mod_cast hW1
  have hlogQ := csmp3_logb_Q hP (ε := ε) (N := N) hW1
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
  exact ⟨by omega, hW1, hWr, hWl, hHlow, hHup, hKlow, hKup⟩

/-- `β^x = N^{x / log_β N}` in the form `β^{a L} = N^a`. -/
theorem csmp3_beta_rpow (hP : IsPisot β) {N : ℝ} (hN : 0 < N) (a : ℝ) :
    β ^ (a * Real.logb β N) = N ^ a := by
  have hβ : 0 < β := by linarith [hP.2.1]
  rw [mul_comm, Real.rpow_mul hβ.le, Real.rpow_logb hβ hP.2.1.ne' hN]

/-- Power consequences of `csmp3_scale`. -/
theorem csmp3_pow_facts (hP : IsPisot β) {ε : ℝ} (hε : 0 < ε) (Wmin : ℕ) :
    ∃ N₀ : ℝ, 1 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      Wmin ≤ csampW β ε N ∧ 1 ≤ csampW β ε N ∧
      N ≤ β ^ (csampH β ε N * csampW β ε N) ∧
      N ^ (1 / 5 : ℝ) ≤ β ^ csampRstar β ε N ∧
      β ^ csampRstar β ε N ≤ N ^ (1 / 5 + 2 * ε) ∧
      1 < csampQ β ε N ∧ csampQ β ε N ≤ N ^ ε ∧
      β ^ csampM0 β ε N ≤ N * csampQ β ε N ^ 3 := by
  obtain ⟨N₀, hN₀1, h⟩ := csmp3_scale hP hε Wmin
  refine ⟨N₀, hN₀1, fun N hN => ?_⟩
  obtain ⟨hWm, hW1, hWr, -, hHl, hHu, hKl, hKu⟩ := h N hN
  have hN0 : 0 < N := by linarith
  have hβ1 : 1 < β := hP.2.1
  have hβ : 0 < β := by linarith
  set L := Real.logb β N with hL
  set W := csampW β ε N with hWdef
  have hNL : N = β ^ L := (Real.rpow_logb hβ hβ1.ne' hN0).symm
  have hcast : ∀ n : ℕ, β ^ n = β ^ (n : ℝ) := fun n => (Real.rpow_natCast _ _).symm
  have hRs : (csampRstar β ε N : ℝ) = csampK β ε N + (W / 2 : ℕ) := by
    unfold csampRstar; push_cast; rfl
  have hW2 : ((W / 2 : ℕ) : ℝ) ≤ W / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast Nat.div_mul_le_self W 2
  have hW2' : (0 : ℝ) ≤ ((W / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  refine ⟨hWm, hW1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcast]; push_cast
    calc N = β ^ L := hNL
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hβ1.le hHl
  · rw [hcast, ← csmp3_beta_rpow hP hN0]
    exact Real.rpow_le_rpow_of_exponent_le hβ1.le (by rw [hRs]; linarith)
  · rw [hcast, ← csmp3_beta_rpow hP hN0]
    exact Real.rpow_le_rpow_of_exponent_le hβ1.le (by rw [hRs]; nlinarith)
  · unfold csampQ; rw [← hWdef]; exact one_lt_pow₀ hβ1 (by omega)
  · unfold csampQ; rw [← hWdef, hcast, ← csmp3_beta_rpow hP hN0]
    exact Real.rpow_le_rpow_of_exponent_le hβ1.le (by linarith)
  · have hM : (csampM0 β ε N : ℝ) ≤ L + 3 * W := by
      unfold csampM0; push_cast
      rw [← hWdef]
      linarith
    calc β ^ csampM0 β ε N = β ^ ((csampM0 β ε N : ℕ) : ℝ) := hcast _
      _ ≤ β ^ (L + ((W * 3 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hβ1.le (by push_cast; linarith)
      _ = N * csampQ β ε N ^ 3 := by
          rw [Real.rpow_add hβ, ← hNL, Real.rpow_natCast, csampQ, ← hWdef, ← pow_mul]

/-- `T = ⌈Q^{F_2}⌉ ≤ 2 N^{ε F_2}` once `Q > 1` and `Q ≤ N^ε`. -/
theorem csmp3_T_le {ε N : ℝ} (hN : 0 < N) (hQ1 : 1 < csampQ β ε N)
    (hQ : csampQ β ε N ≤ N ^ ε) :
    (csampT β ε N : ℝ) ≤ 2 * N ^ (ε * csampF2 β) := by
  unfold csampT
  have h1 : 1 ≤ csampQ β ε N ^ csampF2 β := one_le_pow₀ hQ1.le
  have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ csampQ β ε N ^ csampF2 β)
  have hp : csampQ β ε N ^ csampF2 β ≤ N ^ (ε * csampF2 β) := by
    rw [Real.rpow_mul hN.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ (by linarith) hQ _
  linarith

end GelfondSarnak.PisotNumeration
