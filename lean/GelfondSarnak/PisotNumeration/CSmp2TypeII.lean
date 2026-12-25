import GelfondSarnak.PisotNumeration.CSmp2IndepII
import GelfondSarnak.PisotNumeration.CSampTypeI

/-!
# The Type II row step

Paper, proof of Proposition `c:arithmetic-sampling`, Type II boxes: `c:row-independence`
(`csmp2_row_independence_typeII_pisot`) supplies, for all but `M² N^{−10K}` multiplier pairs,
the exceptional set of `c:weighted-translation` (`csamp_weighted_translation`).

* `csmp2_translation_of_count`: the weighted translation for any row family whose
  row-independence failures in `[A₀, A₀ + L)` number at most `L N^{−10K}`;
* `csmp2_typeII_translation`: the Type II statement for the Pisot row `α = (β, …, β^{d−1})`
  and multipliers `m_i = B_m + n_i`, `(n₁, n₂) ∈ [0, M)²`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Transfer GelfondSarnak.Pisot

open Classical in
/-- Paper: c:weighted-translation from a row-independence count: if at most `L N^{−10K}` of
the `y ∈ [A₀, A₀ + L)` fail `c:row-independence`, then the weighted translation holds with
the failures as exceptional set. -/
theorem csmp2_translation_of_count (r A B K s : ℕ) (hA : 20 ≤ A) (hs : 1 ≤ s)
    (hK : 10 ^ 6 * (r + 1) * (A + B + s + 1) * (s + 1) ^ 3 * 4 ^ s ≤ K) {Ct : ℝ}
    (hCt : 0 ≤ Ct) :
    ∃ C N₀ : ℝ, 0 ≤ C ∧ 1 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      ∀ (g : ℕ), g ≤ 2 → ∀ (lset : Finset ℕ) (α : Fin r → ℝ) (mm : Fin g → ℤ)
        (Y : ℝ) (A₀ : ℤ) (L : ℕ), (L : ℝ) ≤ Y →
        (((Finset.range L).filter (fun n : ℕ =>
          ¬ CSampRowIndep g r s lset α mm N K ((A₀ + n : ℤ) : ℝ))).card : ℝ) ≤
            L * N ^ (-(10 * (K : ℝ))) →
      ∀ U T D : ℕ, N ^ ((K : ℝ) ^ 11) ≤ U → 1 ≤ T → 1 ≤ D → (D : ℝ) ≤ N ^ 2 → (T : ℝ) ≤ N →
        N ^ (K : ℝ) * (N ^ 2 + D * U * T) ≤ Ct * N ^ (-2 : ℝ) * Y →
      ∃ bad : Finset ℤ,
        (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ bad)).card : ℝ) ≤
          Y * N ^ (-(10 * (K : ℝ))) ∧
        (∀ n < L, A₀ + n ∉ bad → CSampRowIndep g r s lset α mm N K ((A₀ + n : ℤ) : ℝ)) ∧
        ∀ F : ℤ → ℂ, (∀ z, ‖F z‖ ≤ 1) →
          ‖(Y : ℂ)⁻¹ * intervalSum A₀ L F - (Y : ℂ)⁻¹ *
              ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad),
                csampLocalMean U ⌊N ^ 2⌋₊ T D
                  (fun u => csampRowWeight g r s lset 1 N A α mm ((A₀ + n : ℤ) : ℝ) u) F
                  (A₀ + n)‖ ≤ C * N ^ (-2 : ℝ) ∧
          Y⁻¹ * ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad),
            cupRealMean U (fun u => csampRowWeight g r s lset 1 N A α mm
              ((A₀ + n : ℤ) : ℝ) u) ≤ 2 := by
  obtain ⟨C, N₁, hC, hwt⟩ :=
    csamp_weighted_translation r A B K s hA hs hK (Cb := 1) zero_le_one hCt
  refine ⟨C, max N₁ 1, hC, le_max_right _ _, fun N hN' g hg lset α mm Y A₀ L hLY hcount U T D
    hU hT hD hDN hTN hbud => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := le_of_max_le_right hN'
  set badn := (Finset.range L).filter (fun n : ℕ =>
    ¬ CSampRowIndep g r s lset α mm N K ((A₀ + n : ℤ) : ℝ)) with hbadn
  have hfil : (Finset.range L).filter (fun n : ℕ =>
      A₀ + (n : ℤ) ∈ badn.image (fun n : ℕ => A₀ + (n : ℤ))) = badn := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hn, m, hm, hmn⟩
      have : m = n := by exact_mod_cast add_left_cancel hmn
      subst this
      exact hm
    · intro hn
      exact ⟨(Finset.mem_range.mp (Finset.mem_filter.mp hn).1), n, hn, rfl⟩
  have hcnt : (((Finset.range L).filter (fun n : ℕ =>
      A₀ + (n : ℤ) ∈ badn.image (fun n : ℕ => A₀ + (n : ℤ)))).card : ℝ) ≤
      Y * N ^ (-(10 * (K : ℝ))) := by
    rw [hfil]
    refine hcount.trans ?_
    exact mul_le_mul_of_nonneg_right hLY (Real.rpow_nonneg (by linarith) _)
  have hindep : ∀ n < L, A₀ + n ∉ badn.image (fun n : ℕ => A₀ + (n : ℤ)) →
      CSampRowIndep g r s lset α mm N K ((A₀ + n : ℤ) : ℝ) := by
    intro n hnL hn
    by_contra h
    exact hn (Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnL, h⟩, rfl⟩)
  refine ⟨badn.image (fun n : ℕ => A₀ + (n : ℤ)), hcnt, hindep, fun F hF => ?_⟩
  exact hwt N (le_of_max_le_left hN') g hg lset α mm Y A₀ L
    hLY U T D hU hT hD hDN hTN hbud _ (by rw [one_mul]; exact hcnt) hindep F hF

open Classical in
/-- Paper: c:row-independence and c:weighted-translation combined, Type II, Pisot row: for
`M ≥ N^{K^{11}}` all but `M² N^{−10K}` of the pairs `(n₁, n₂) ∈ [0, M)²` (multipliers
`m_i = B_m + n_i`) are good, and at a good pair every interval `[A₀, A₀ + L)` with
`N^{K^{11}} ≤ L ≤ Y` has an exceptional set of at most `Y N^{−10K}` integers off which the rows
`ℬ_2` are independent and the weighted translation holds. -/
theorem csmp2_typeII_translation (β : ℝ) [Fact (IsIntegral ℤ β)] (A B K s : ℕ) (hA : 20 ≤ A)
    (hs : 1 ≤ s) (hK : 10 ^ 6 * (dimP β - 1 + 1) * (A + B + s + 1) * (s + 1) ^ 3 * 4 ^ s ≤ K)
    {Ct : ℝ} (hCt : 0 ≤ Ct) :
    ∃ C N₀ : ℝ, 0 ≤ C ∧ ∀ N : ℝ, N₀ ≤ N → ∀ M : ℕ, N ^ ((K : ℝ) ^ 11) ≤ M → ∀ Bm : ℤ,
      ∃ good : Finset (ℕ × ℕ), good ⊆ Finset.range M ×ˢ Finset.range M ∧
        (((Finset.range M ×ˢ Finset.range M) \ good).card : ℝ) ≤
          (M : ℝ) ^ 2 * N ^ (-(10 * (K : ℝ))) ∧
      ∀ n ∈ good, ∀ (Y : ℝ) (A₀ : ℤ) (L : ℕ), N ^ ((K : ℝ) ^ 11) ≤ L → (L : ℝ) ≤ Y →
      ∀ U T D : ℕ, N ^ ((K : ℝ) ^ 11) ≤ U → 1 ≤ T → 1 ≤ D → (D : ℝ) ≤ N ^ 2 → (T : ℝ) ≤ N →
        N ^ (K : ℝ) * (N ^ 2 + D * U * T) ≤ Ct * N ^ (-2 : ℝ) * Y →
      ∃ bad : Finset ℤ,
        (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ bad)).card : ℝ) ≤
          Y * N ^ (-(10 * (K : ℝ))) ∧
        (∀ n' < L, A₀ + n' ∉ bad →
          CSampRowIndep 2 (dimP β - 1) s (Finset.Icc 1 s) (csampAlpha β) (csmp2Mult Bm n) N K
            ((A₀ + n' : ℤ) : ℝ)) ∧
        ∀ F : ℤ → ℂ, (∀ z, ‖F z‖ ≤ 1) →
          ‖(Y : ℂ)⁻¹ * intervalSum A₀ L F - (Y : ℂ)⁻¹ *
              ∑ n' ∈ (Finset.range L).filter (fun n' : ℕ => A₀ + (n' : ℤ) ∉ bad),
                csampLocalMean U ⌊N ^ 2⌋₊ T D
                  (fun u => csampRowWeight 2 (dimP β - 1) s (Finset.Icc 1 s) 1 N A (csampAlpha β)
                    (csmp2Mult Bm n) ((A₀ + n' : ℤ) : ℝ) u) F (A₀ + n')‖ ≤ C * N ^ (-2 : ℝ) ∧
          Y⁻¹ * ∑ n' ∈ (Finset.range L).filter (fun n' : ℕ => A₀ + (n' : ℤ) ∉ bad),
            cupRealMean U (fun u => csampRowWeight 2 (dimP β - 1) s (Finset.Icc 1 s) 1 N A
              (csampAlpha β) (csmp2Mult Bm n) ((A₀ + n' : ℤ) : ℝ) u) ≤ 2 := by
  obtain ⟨C, N₁, hC, -, htr⟩ := csmp2_translation_of_count (dimP β - 1) A B K s hA hs hK hCt
  have hK' : 10 ^ 6 * (dimP β - 1 + 1) * (s + 1) ^ 3 * 4 ^ s ≤ K := by
    refine le_trans ?_ hK
    calc 10 ^ 6 * (dimP β - 1 + 1) * (s + 1) ^ 3 * 4 ^ s =
        10 ^ 6 * (dimP β - 1 + 1) * 1 * (s + 1) ^ 3 * 4 ^ s := by ring
      _ ≤ 10 ^ 6 * (dimP β - 1 + 1) * (A + B + s + 1) * (s + 1) ^ 3 * 4 ^ s := by
          gcongr; omega
  obtain ⟨N₂, hind⟩ := csmp2_row_independence_typeII_pisot β s K hs hK'
  refine ⟨C, max N₁ N₂, hC, fun N hN M hM Bm => ?_⟩
  set sq := Finset.range M ×ˢ Finset.range M
  refine ⟨sq.filter (fun n => ∀ L : ℕ, N ^ ((K : ℝ) ^ 11) ≤ L → ∀ A₀ : ℤ,
      (((Finset.range L).filter (fun n' : ℕ =>
        ¬ CSampRowIndep 2 (dimP β - 1) s (Finset.Icc 1 s) (fun c => β ^ ((c : ℕ) + 1))
          (csmp2Mult Bm n) N K ((A₀ + n' : ℤ) : ℝ))).card : ℝ) ≤
        L * N ^ (-(10 * (K : ℝ)))), Finset.filter_subset _ _, ?_, ?_⟩
  · rw [← Finset.filter_not]
    exact hind N (le_of_max_le_right hN) M hM Bm
  · intro n hn Y A₀ L hLN hLY U T D hU hT hD hDN hTN hbud
    have hcount := (Finset.mem_filter.mp hn).2 L hLN A₀
    exact htr N (le_of_max_le_left hN) 2 le_rfl (Finset.Icc 1 s) (csampAlpha β)
      (csmp2Mult Bm n) Y A₀ L hLY hcount U T D hU hT hD hDN hTN hbud

end GelfondSarnak.PisotNumeration
