import GelfondSarnak.PisotNumeration.CSampIndepI
import GelfondSarnak.PisotNumeration.CSampTranslate

/-!
# The Type I row step

Paper, proof of Proposition `c:arithmetic-sampling`, Type I boxes: `c:row-independence`
(`csamp_row_independence_typeI_pisot`) supplies the exceptional set of
`c:weighted-translation` (`csamp_weighted_translation`). For the Pisot row
`α = (β, …, β^{d−1})`, the Type I rows `{α y^ρ : ρ < s}`, and an interval
`[A₀, A₀ + L)` with `N^{K^{11}} ≤ L ≤ Y`, there is a set of at most `Y N^{−10K}` exceptional
integers off which the rows are independent, and the interval average of any `1`-bounded
function is, up to `O(N^{−2})`, the average over non-exceptional `y` of the weighted local means
`𝔼_u 𝒲(y,u) 𝔼_{x,t} F(y + x + D u t)`, whose total mass is at most `2`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Transfer GelfondSarnak.Pisot

/-- The Pisot row vector `α = (β, …, β^{d−1})`. -/
def csampAlpha (β : ℝ) [Fact (IsIntegral ℤ β)] : Fin (dimP β - 1) → ℝ :=
  fun c => β ^ ((c : ℕ) + 1)

open Classical in
/-- Paper: c:row-independence and c:weighted-translation combined, Type I, Pisot row. -/
theorem csamp_typeI_translation (β : ℝ) [Fact (IsIntegral ℤ β)] (A B K s : ℕ) (hA : 20 ≤ A)
    (hs : 1 ≤ s) (hK : 10 ^ 6 * (dimP β - 1 + 1) * (A + B + s + 1) * (s + 1) ^ 3 * 4 ^ s ≤ K)
    {Ct : ℝ} (hCt : 0 ≤ Ct) :
    ∃ C N₀ : ℝ, 0 ≤ C ∧ ∀ N : ℝ, N₀ ≤ N → ∀ (Y : ℝ) (A₀ : ℤ) (L : ℕ),
      N ^ ((K : ℝ) ^ 11) ≤ L → (L : ℝ) ≤ Y →
      ∀ U T D : ℕ, N ^ ((K : ℝ) ^ 11) ≤ U → 1 ≤ T → 1 ≤ D → (D : ℝ) ≤ N ^ 2 → (T : ℝ) ≤ N →
        N ^ (K : ℝ) * (N ^ 2 + D * U * T) ≤ Ct * N ^ (-2 : ℝ) * Y →
      ∃ bad : Finset ℤ,
        (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ bad)).card : ℝ) ≤
          Y * N ^ (-(10 * (K : ℝ))) ∧
        (∀ n < L, A₀ + n ∉ bad →
          CSampRowIndep 1 (dimP β - 1) s {s} (csampAlpha β) (fun _ => (1 : ℤ)) N K
            ((A₀ + n : ℤ) : ℝ)) ∧
        ∀ F : ℤ → ℂ, (∀ z, ‖F z‖ ≤ 1) →
          ‖(Y : ℂ)⁻¹ * intervalSum A₀ L F - (Y : ℂ)⁻¹ *
              ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad),
                csampLocalMean U ⌊N ^ 2⌋₊ T D
                  (fun u => csampRowWeight 1 (dimP β - 1) s {s} 1 N A (csampAlpha β)
                    (fun _ => (1 : ℤ)) ((A₀ + n : ℤ) : ℝ) u) F (A₀ + n)‖ ≤ C * N ^ (-2 : ℝ) ∧
          Y⁻¹ * ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad),
            cupRealMean U (fun u => csampRowWeight 1 (dimP β - 1) s {s} 1 N A (csampAlpha β)
              (fun _ => (1 : ℤ)) ((A₀ + n : ℤ) : ℝ) u) ≤ 2 := by
  obtain ⟨C, N₁, hC, hwt⟩ :=
    csamp_weighted_translation (dimP β - 1) A B K s hA hs hK (Cb := 1) zero_le_one hCt
  have hK' : 10 ^ 6 * (dimP β - 1 + 1) * (s + 1) ^ 3 * 4 ^ s ≤ K := by
    refine le_trans ?_ hK
    calc 10 ^ 6 * (dimP β - 1 + 1) * (s + 1) ^ 3 * 4 ^ s =
        10 ^ 6 * (dimP β - 1 + 1) * 1 * (s + 1) ^ 3 * 4 ^ s := by ring
      _ ≤ 10 ^ 6 * (dimP β - 1 + 1) * (A + B + s + 1) * (s + 1) ^ 3 * 4 ^ s := by
          gcongr; omega
  obtain ⟨N₂, hind⟩ := csamp_row_independence_typeI_pisot β s K hs hK'
  refine ⟨C, max (max N₁ N₂) 1, hC, fun N hN' Y A₀ L hLN hLY U T D hU hT hD hDN hTN hbud => ?_⟩
  have hN : max N₁ N₂ ≤ N := le_of_max_le_left hN'
  have hN1 : (1 : ℝ) ≤ N := le_of_max_le_right hN'
  set badn := (Finset.range L).filter (fun n : ℕ =>
    ¬ CSampRowIndep 1 (dimP β - 1) s {s} (csampAlpha β) (fun _ => (1 : ℤ)) N K
      ((A₀ + n : ℤ) : ℝ)) with hbadn
  have hcount := hind N (le_of_max_le_right hN) L hLN A₀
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
      CSampRowIndep 1 (dimP β - 1) s {s} (csampAlpha β) (fun _ => (1 : ℤ)) N K
        ((A₀ + n : ℤ) : ℝ) := by
    intro n hnL hn
    by_contra h
    exact hn (Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnL, h⟩, rfl⟩)
  refine ⟨badn.image (fun n : ℕ => A₀ + (n : ℤ)), hcnt, hindep, fun F hF => ?_⟩
  exact hwt N (le_of_max_le_left hN) 1 (by norm_num) {s} (csampAlpha β) (fun _ => (1 : ℤ)) Y A₀ L
    hLY U T D hU hT hD hDN hTN hbud _ (by rw [one_mul]; exact hcnt) hindep F hF

end GelfondSarnak.PisotNumeration
