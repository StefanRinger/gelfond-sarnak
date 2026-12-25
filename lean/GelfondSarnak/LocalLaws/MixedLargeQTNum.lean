import GelfondSarnak.LocalLaws.MixedLargeQTCore

/-!
# Mixed character bounds, case Q: the numerical budget of the slope tests

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-tests`, paragraph "Slope and
original-offset tests in case Q": "For `λ = 1/20` we obtain `O_s(N^{-1/(10^4(s+1)^4)})` in both
dimensions. We impose `ε < 1/(10^8(s+1)^4)` additionally."

We work with powers of `Q` instead: the denominator threshold is `Θ = Q^{E}`,
`E = 41 (s(s+1) + 1)^2 ≤ 41 (s+1)^4`, the window lengths are `ℓ = Q^{41}` and
`ℓ₂ = Q^{41((s−1)s + 1)}`, and `ε < 1/(2000 (s+1)^4)`. `qt_good` collects all size conditions
for large `N`:

* the scale (`MixedQScaleOK`), `Q ≥ 16(s+1)`;
* `Q^E ≤ N²` (so that `Y, M ≥ N²` are longer than the windows);
* `N^{-20} ≤ Q^{-40}`;
* `τ = N^{1/8}`: `1 ≤ τ`, `τ² ≤ R`;
* `2 Q^{78} s L c_m Q^E < N^{1/8}` for `c_m ≤ N^{1/1000}` (the hypothesis of `qt_coef_den`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration

/-- The exponent `E = 41 (s(s+1) + 1)^2` of the denominator threshold `Θ = Q^E`. -/
def qtE0 (s : ℕ) : ℕ := 41 * (s * (s + 1) + 1) ^ 2

theorem qtE0_ge (s : ℕ) :
    41 * ((s - 1) * (s - 1 + 1)) + 41 * ((s - 1) * (s - 1 + 1) + 1) * (s * (s + 1)) ≤ qtE0 s := by
  have h1 : (s - 1) * (s - 1 + 1) ≤ s * (s + 1) := Nat.mul_le_mul (Nat.sub_le _ _) (by omega)
  unfold qtE0
  set t := s * (s + 1)
  set u := (s - 1) * (s - 1 + 1)
  have : 41 * u + 41 * (u + 1) * t ≤ 41 * t + 41 * (t + 1) * t := by
    have := Nat.mul_le_mul_right t (Nat.add_le_add_right h1 1)
    nlinarith
  nlinarith

theorem qtE0_le (s : ℕ) : (qtE0 s : ℝ) ≤ 41 * ((s : ℝ) + 1) ^ 4 := by
  unfold qtE0
  push_cast
  have h0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have : (s : ℝ) * (s + 1) + 1 ≤ ((s : ℝ) + 1) ^ 2 := by nlinarith
  have h2 : ((s : ℝ) * (s + 1) + 1) ^ 2 ≤ (((s : ℝ) + 1) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) this 2
  nlinarith

/-- `Q^n ≤ N^{εn}`. -/
theorem qt_radix_pow_le {q : ℕ} (hq : 2 ≤ q) {ε N : ℝ} (hε : 0 < ε) (hN : 1 ≤ N) (n : ℕ) :
    (mixedQRadix q ε N : ℝ) ^ n ≤ N ^ (ε * n) := by
  have h := mixedQ_radix_le hq hε hN
  rw [Real.rpow_mul (by linarith), Real.rpow_natCast]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) h n

/-- Paper: `cllt:mixed-tests`, case Q: the size conditions of the slope tests for large `N`. -/
theorem qt_good {s : ℕ} (hs : 1 ≤ s) {q : ℕ} (hq : 2 ≤ q) {L : ℝ} (hL : 0 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1 / (2000 * ((s : ℝ) + 1) ^ 4)) :
    ∃ N₀ : ℝ, ∀ N, N₀ ≤ N →
      MixedQScaleOK q ε N ∧ 16 * (s + 1) ≤ mixedQRadix q ε N ∧
      (mixedQRadix q ε N : ℝ) ^ qtE0 s ≤ N ^ 2 ∧
      N ^ (-20 : ℝ) ≤ ((mixedQRadix q ε N : ℝ) ^ 40)⁻¹ ∧
      1 ≤ N ^ (1 / 8 : ℝ) ∧
      (N ^ (1 / 8 : ℝ)) ^ 2 ≤ (mixedQRadix q ε N : ℝ) ^ mixedQExp q ε N (1 / 4) ∧
      ∀ cm : ℝ, 0 ≤ cm → cm ≤ N ^ (1 / 1000 : ℝ) →
        2 * (mixedQRadix q ε N : ℝ) ^ 78 * s * L * cm * (mixedQRadix q ε N : ℝ) ^ qtE0 s <
          N ^ (1 / 8 : ℝ) := by
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hS4 : (1 : ℝ) ≤ ((s : ℝ) + 1) ^ 4 := one_le_pow₀ (by linarith)
  have hE := qtE0_le s
  have hεE : ε * (qtE0 s : ℝ) ≤ 41 / 2000 := by
    have h1 : ε * (qtE0 s : ℝ) ≤ ε * (41 * ((s : ℝ) + 1) ^ 4) :=
      mul_le_mul_of_nonneg_left hE hε.le
    have h2 : ε * (2000 * ((s : ℝ) + 1) ^ 4) < 1 := by
      rw [lt_div_iff₀ (by positivity)] at hε1; linarith
    nlinarith
  have hε2 : ε < 1 / 2000 := by
    calc ε < 1 / (2000 * ((s : ℝ) + 1) ^ 4) := hε1
      _ ≤ 1 / 2000 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  obtain ⟨Ns, hNs⟩ := mixedQ_scale hq hε (16 * ((s : ℝ) + 1)) (by linarith)
  set K : ℝ := 2 * s * L + 1 with hK
  have hK1 : 1 ≤ K := by rw [hK]; have : 0 ≤ 2 * (s : ℝ) * L := by positivity
                         linarith
  refine ⟨max Ns (max 2 (K ^ (20 : ℝ))), fun N hN => ?_⟩
  have hN1 := le_trans (le_max_left _ _) hN
  have hN2 : 2 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNK : K ^ (20 : ℝ) ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  obtain ⟨hNgt, hQX, hqN⟩ := hNs N hN1
  have hN1' : (1 : ℝ) ≤ N := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  set Q : ℝ := (mixedQRadix q ε N : ℝ) with hQ
  have hQ1 : 1 < Q := by linarith
  have hsc := mixedQ_scaleOK hq hε hNgt hQ1 hqN
  refine ⟨hsc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : ((16 * (s + 1) : ℕ) : ℝ) ≤ (mixedQRadix q ε N : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · calc Q ^ qtE0 s ≤ N ^ (ε * qtE0 s) := qt_radix_pow_le hq hε hN1' _
      _ ≤ N ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1' (by linarith)
      _ = N ^ 2 := by norm_num
  · have h1 : Q ^ 40 ≤ N ^ (20 : ℝ) :=
      calc Q ^ 40 ≤ N ^ (ε * (40 : ℕ)) := qt_radix_pow_le hq hε hN1' 40
        _ ≤ N ^ (20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1' (by push_cast; linarith)
    rw [Real.rpow_neg hN0.le]
    exact inv_anti₀ (by positivity) h1
  · exact Real.one_le_rpow hN1' (by norm_num)
  · have h := qt_R_ge hsc
    rw [← hQ] at h
    calc (N ^ (1 / 8 : ℝ)) ^ 2 = N ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
      _ ≤ _ := h
  · intro cm hcm0 hcm
    have hQE : Q ^ 78 * Q ^ qtE0 s ≤ N ^ (1 / 16 : ℝ) := by
      rw [← pow_add]
      calc Q ^ (78 + qtE0 s) ≤ N ^ (ε * ((78 + qtE0 s : ℕ) : ℝ)) := qt_radix_pow_le hq hε hN1' _
        _ ≤ N ^ (1 / 16 : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le hN1' ?_
          push_cast
          nlinarith
    have hKN : 2 * s * L < N ^ (1 / 20 : ℝ) := by
      have : K ≤ N ^ (1 / 20 : ℝ) := by
        calc K = (K ^ (20 : ℝ)) ^ (1 / 20 : ℝ) := by
              rw [← Real.rpow_mul (by linarith)]; norm_num
          _ ≤ N ^ (1 / 20 : ℝ) := Real.rpow_le_rpow (by positivity) hNK (by norm_num)
      linarith
    have hpos : 0 < N ^ (1 / 1000 : ℝ) * N ^ (1 / 16 : ℝ) := by positivity
    have hQ0 : 0 ≤ Q := by linarith
    calc 2 * Q ^ 78 * s * L * cm * Q ^ qtE0 s = (2 * s * L) * (cm * (Q ^ 78 * Q ^ qtE0 s)) := by
          ring
      _ ≤ (2 * s * L) * (N ^ (1 / 1000 : ℝ) * N ^ (1 / 16 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul hcm hQE (by positivity) (by positivity)
      _ < N ^ (1 / 20 : ℝ) * (N ^ (1 / 1000 : ℝ) * N ^ (1 / 16 : ℝ)) :=
          mul_lt_mul_of_pos_right hKN hpos
      _ = N ^ (1 / 20 + 1 / 1000 + 1 / 16 : ℝ) := by
          rw [Real.rpow_add hN0, Real.rpow_add hN0]; ring
      _ ≤ N ^ (1 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1' (by norm_num)

end GelfondSarnak.LocalLaws
