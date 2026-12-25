import GelfondSarnak.Transfer.RationalAffineLocal

/-!
# Upper, near-marginal, and mixed lower test union bound for Corollary `b:rational-affine`

Combines `RationalAffineCounts` and `PowerTransfer.mixed_relation_l1_obstruction`
to show that for any sufficiently large scale `N`, the proportion of integers
`v ∈ [M, M + W)` (`W ≥ N^100`) failing any of the affine root, near-marginal,
or mixed lower tests is at most `Q⁻¹` (uniformly in `m_fixed ∈ [1, N^{1/10}]`,
`m_const`, `M`, and `W`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace GelfondSarnak.Transfer

open Classical Filter Polynomial Targets Local Parameters PowerTransfer
open scoped BigOperators

noncomputable section

/-- Combined test-failure predicate for an integer parameter `v` (playing the
role of `L` in Type I and `m₂` in Type II). -/
def rationalAffineBadParam {shape : LocalShape} (star : Fin shape.baseCount)
    (windowLen : ℝ) (hwin : 11 < windowLen) {epsilon N : ℝ}
    (grid : LocalGrid (rationalAffineLocalFixed shape star windowLen hwin) epsilon N)
    (A : ℤ) (B : ℕ) (mFixed : ℕ) (mConst : Fin shape.groups → ℕ) (v : ℕ) : Prop :=
  let fixed := rationalAffineLocalFixed shape star windowLen hwin
  let Q := localRadix fixed epsilon N
  let ref := fixed.reference
  let slope (g : Fin shape.groups) : ℝ :=
    (A : ℝ) / (B : ℝ) * (if g = ref.1 then (mFixed * v : ℝ) else (mConst g : ℝ))
  -- Upper root tests
  (∃ (g : Fin shape.groups) (a : Fin shape.baseCount) (h : ℕ),
    grid.lowerHeight a < h ∧ h ≤ localUpperHeight fixed epsilon N a ∧
    ∃ (k l : ℤ), |(k : ℝ)| ≤ (Q : ℝ) ^ 30 ∧ 1 ≤ |(l : ℝ)| ∧ |(l : ℝ)| ≤ (Q : ℝ) ^ 30 ∧
      circleNorm ((k : ℝ) * slope g / (localBaseRadix fixed epsilon N a : ℝ) ^ h +
        (l : ℝ) * slope ref.1 / (grid.targetModulus : ℝ)) < ((Q : ℝ) ^ 100)⁻¹) ∨
  -- Near marginal tests
  (∃ (h : ℕ), 1 ≤ h ∧ h ≤ grid.lowerHeight star ∧
    |(h : ℤ) - (grid.retainedHeight : ℤ)| ≤ 8 ∧
    ∃ (k : ℤ), 1 ≤ |(k : ℝ)| ∧ |(k : ℝ)| ≤ (Q : ℝ) ^ 30 ∧
      circleNorm ((k : ℝ) * slope ref.1 /
        (localBaseRadix fixed epsilon N star : ℝ) ^ h) < ((Q : ℝ) ^ 40)⁻¹) ∨
  -- Mixed lower tests
  (∃ (g : Fin shape.groups) (a : Fin shape.baseCount) (h : ℕ),
    1 ≤ h ∧ h ≤ grid.lowerHeight a ∧
    ¬ (g = ref.1 ∧ a = star ∧ |(h : ℤ) - (grid.retainedHeight : ℤ)| ≤ 8) ∧
    ∃ (k l : ℤ), 1 ≤ |(k : ℝ)| ∧ |(k : ℝ)| ≤ (Q : ℝ) ^ 8 ∧
      1 ≤ |(l : ℝ)| ∧ |(l : ℝ)| ≤ (Q : ℝ) ^ 8 ∧
      circleNorm ((k : ℝ) * slope g / (localBaseRadix fixed epsilon N a : ℝ) ^ h +
        (l : ℝ) * slope ref.1 / (grid.targetModulus : ℝ)) < ((Q : ℝ) ^ 50)⁻¹)

/-- Auxiliary lemma: cardinality of integers `k : ℤ` with `|k| ≤ K`. -/
private theorem card_int_abs_le (K : ℝ) (hK : 0 ≤ K) :
    ((Finset.Icc (-⌊K⌋) ⌊K⌋).card : ℝ) ≤ 2 * K + 1 := by
  rw [Int.card_Icc]
  have hfl : 0 ≤ ⌊K⌋ := Int.floor_nonneg.mpr hK
  have hnn : 0 ≤ ⌊K⌋ + 1 - (-⌊K⌋) := by omega
  have hcast : (((⌊K⌋ + 1 - (-⌊K⌋)).toNat : ℕ) : ℝ) = 2 * (⌊K⌋ : ℝ) + 1 := by
    have hR : (((⌊K⌋ + 1 - (-⌊K⌋)).toNat : ℤ) : ℝ) = ((⌊K⌋ + 1 - (-⌊K⌋) : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnn
    push_cast at hR ⊢; linarith
  rw [hcast]
  linarith [Int.floor_le K]

private theorem mem_Icc_floor_of_abs_le {k : ℤ} {K : ℝ} (h : |(k : ℝ)| ≤ K) :
    k ∈ Finset.Icc (-⌊K⌋) ⌊K⌋ := by
  rw [abs_le] at h
  refine Finset.mem_Icc.mpr ⟨?_, Int.le_floor.mpr h.2⟩
  have : -k ≤ ⌊K⌋ := Int.le_floor.mpr (by push_cast; linarith)
  omega

private theorem rationalAffine_aff_helper {N : ℝ} {Q M W : ℕ}
    (hN16 : 16 ≤ N) (hQ2 : 2 ≤ Q) (hW1 : 1 ≤ W) (hWlb : N ^ (100 : ℝ) ≤ (W : ℝ))
    (u c' : ℝ) (eLo eHi : ℝ) (k : ℕ) (hk : 1 ≤ k)
    (hlo : N ^ (-eLo) ≤ |u|) (hhi : |u| ≤ N ^ (-eHi))
    (heLo_nn : 0 ≤ eLo) (heLo : eLo ≤ 90) (heHi_le : eHi ≤ 9)
    (hQ_hi : (Q : ℝ) ^ k ≤ N ^ eHi) :
    (((Finset.Ico M (M + W)).filter (fun v : ℕ =>
        circleNorm (u * (v : ℝ) + c') < ((Q : ℝ) ^ k)⁻¹)).card : ℝ) / (W : ℝ) ≤
      4 * ((Q : ℝ) ^ k)⁻¹ := by
  have hNpos : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hQR : (2 : ℝ) ≤ Q := by exact_mod_cast hQ2
  have hk_half : ((Q : ℝ) ^ k)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; apply inv_anti₀ (by norm_num)
    exact hQR.trans (le_self_pow₀ (by linarith) (by omega))
  have hsub : (Finset.Ico M (M + W)).filter (fun v : ℕ =>
        circleNorm (u * (v : ℝ) + c') < ((Q : ℝ) ^ k)⁻¹) ⊆
      (Finset.Ico M (M + W)).filter (fun v : ℕ =>
        circleNorm (u * (v : ℝ) + c') ≤ ((Q : ℝ) ^ k)⁻¹) := fun _ hv => by
    simp only [Finset.mem_filter] at hv ⊢; exact ⟨hv.1, hv.2.le⟩
  have hcard : (((Finset.Ico M (M + W)).filter (fun v : ℕ =>
        circleNorm (u * (v : ℝ) + c') < ((Q : ℝ) ^ k)⁻¹)).card : ℝ) / (W : ℝ) ≤
      2 * ((Q : ℝ) ^ k)⁻¹ + |u| + (2 + 2 / |u|) / (W : ℝ) :=
    (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)).trans
      (affine_near_int_proportion_le M W hW1
        (abs_pos.mp (lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hlo))
        (by positivity) hk_half)
  have hu_term : |u| ≤ ((Q : ℝ) ^ k)⁻¹ :=
    hhi.trans (by rw [Real.rpow_neg hNpos.le]; exact inv_anti₀ (by positivity) hQ_hi)
  have hW_term : (2 + 2 / |u|) / (W : ℝ) ≤ ((Q : ℝ) ^ k)⁻¹ := by
    have hinv : 1 / |u| ≤ N ^ eLo := by
      rw [one_div]; have := inv_anti₀ (Real.rpow_pos_of_pos hNpos _) hlo
      rwa [← Real.rpow_neg hNpos.le, neg_neg] at this
    have h1 : 2 + 2 / |u| ≤ 4 * N ^ eLo := by
      have hge1 : 1 ≤ N ^ eLo := Real.one_le_rpow hN1 heLo_nn
      have h2inv : 2 / |u| ≤ 2 * N ^ eLo := by
        rw [show (2 : ℝ) / |u| = 2 * (1 / |u|) by ring]
        exact mul_le_mul_of_nonneg_left hinv (by norm_num)
      linarith
    have h2 : (4 * N ^ eLo) / (W : ℝ) ≤ 4 * N ^ (eLo - 100) := by
      calc (4 * N ^ eLo) / (W : ℝ)
          ≤ (4 * N ^ eLo) / N ^ (100 : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hNpos 100) hWlb
        _ = 4 * (N ^ eLo / N ^ (100 : ℝ)) := by ring
        _ = 4 * N ^ (eLo - 100) := by rw [← Real.rpow_sub hNpos]
    have h3 : 4 * N ^ (eLo - 100) ≤ N ^ (-eHi) := by
      have hdiff : eLo - 100 ≤ -eHi - 1 := by linarith
      calc 4 * N ^ (eLo - 100)
          ≤ N ^ (1 : ℝ) * N ^ (-eHi - 1) :=
            mul_le_mul (by rw [Real.rpow_one]; linarith)
              (Real.rpow_le_rpow_of_exponent_le hN1 hdiff) (Real.rpow_pos_of_pos hNpos _).le
              (Real.rpow_nonneg hNpos.le 1)
        _ = N ^ (-eHi) := by rw [← Real.rpow_add hNpos]; congr 1; ring
    exact ((div_le_div_of_nonneg_right h1 (by positivity)).trans (h2.trans h3)).trans
      (by rw [Real.rpow_neg hNpos.le]; exact inv_anti₀ (by positivity) hQ_hi)
  linarith

private theorem rationalAffine_up_prop {shape : LocalShape}
    (star : Fin shape.baseCount) (windowLen : ℝ) (hwin : 11 < windowLen)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (heps200 : epsilon ≤ 1 / 200)
    {A : ℤ} (hA : 0 < A) {B : ℕ} (hB : 1 ≤ B)
    {N : ℝ} (hN16 : 16 ≤ N)
    (hBA : (B : ℝ) / (A : ℝ) ≤ N ^ (1 / 20 : ℝ))
    (hAB : (A : ℝ) / (B : ℝ) ≤ N ^ (1 / 10 : ℝ))
    (h2A : 2 * (A : ℝ) ≤ N ^ (1 / 2 : ℝ))
    (hB_le : (B : ℝ) ≤ N ^ (1 / 2 : ℝ))
    (h16_N : (16 : ℝ) ≤ N ^ (1 / 4 : ℝ))
    (grid : LocalGrid (rationalAffineLocalFixed shape star windowLen hwin) epsilon N)
    (hlow : ∀ a, N ^ (10 : ℝ) ≤ (localBaseRadix (rationalAffineLocalFixed shape star windowLen hwin) epsilon N a : ℝ) ^ grid.lowerHeight a ∧
      (localBaseRadix (rationalAffineLocalFixed shape star windowLen hwin) epsilon N a : ℝ) ^ grid.lowerHeight a <
        (localRadix (rationalAffineLocalFixed shape star windowLen hwin) epsilon N : ℝ) * N ^ (10 : ℝ))
    (hTlb : N ^ (5 : ℝ) ≤ (grid.targetModulus : ℝ))
    (hTub : (grid.targetModulus : ℝ) < (localRadix (rationalAffineLocalFixed shape star windowLen hwin) epsilon N : ℝ) * N ^ (5 : ℝ))
    (hQub : (localRadix (rationalAffineLocalFixed shape star windowLen hwin) epsilon N : ℝ) ≤ N ^ epsilon)
    (hQlb : N ^ (epsilon / 2) ≤ (localRadix (rationalAffineLocalFixed shape star windowLen hwin) epsilon N : ℝ))
    (hQa2 : ∀ a, 2 ≤ localBaseRadix (rationalAffineLocalFixed shape star windowLen hwin) epsilon N a)
    (hup_le : ∀ a, (localUpperHeight (rationalAffineLocalFixed shape star windowLen hwin) epsilon N a : ℝ) ≤ 4 * windowLen / epsilon + 2)
    (mFixed : ℕ) (hmF1 : 1 ≤ mFixed) (hmFub : (mFixed : ℝ) ≤ N ^ (1 / 10 : ℝ))
    (mConst : Fin shape.groups → ℕ)
    (M W : ℕ) (hW1 : 1 ≤ W) (hWlb : N ^ (100 : ℝ) ≤ (W : ℝ)) :
    let fixed := rationalAffineLocalFixed shape star windowLen hwin
    let Q := localRadix fixed epsilon N
    let ref := fixed.reference
    let Hmax : ℝ := 4 * windowLen / epsilon + 2
    let Ch : ℝ := 2 * (shape.baseCount : ℝ) * Hmax + 20
    let slope (g : Fin shape.groups) (v : ℕ) : ℝ :=
      (A : ℝ) / (B : ℝ) * (if g = ref.1 then (mFixed * v : ℝ) else (mConst g : ℝ))
    (((Finset.Ico M (M + W)).filter fun v =>
      ∃ (g : Fin shape.groups) (a : Fin shape.baseCount) (h : ℕ),
        grid.lowerHeight a < h ∧ h ≤ localUpperHeight fixed epsilon N a ∧
        ∃ (k l : ℤ), |(k : ℝ)| ≤ (Q : ℝ) ^ 30 ∧ 1 ≤ |(l : ℝ)| ∧ |(l : ℝ)| ≤ (Q : ℝ) ^ 30 ∧
          circleNorm ((k : ℝ) * slope g v / (localBaseRadix fixed epsilon N a : ℝ) ^ h +
            (l : ℝ) * slope ref.1 v / (grid.targetModulus : ℝ)) < ((Q : ℝ) ^ 100)⁻¹).card : ℝ) / (W : ℝ) ≤
      36 * Ch * (Q : ℝ) ^ (-40 : ℝ) := by
  let fixed := rationalAffineLocalFixed shape star windowLen hwin
  let Hmax : ℝ := 4 * windowLen / epsilon + 2
  have hHmax_pos : 0 < Hmax := by dsimp [Hmax]; positivity
  let Ch : ℝ := 2 * (shape.baseCount : ℝ) * Hmax + 20
  have hAR : (0 : ℝ) < A := by exact_mod_cast hA
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  set Q : ℕ := localRadix fixed epsilon N
  set ref := fixed.reference
  have hNpos : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hlogN_pos : 0 < Real.log N := Real.log_pos (by linarith)
  have hQref : localBaseRadix fixed epsilon N star = Q :=
    Drawing.localBaseRadix_reference fixed epsilon N
  have hQ2 : 2 ≤ Q := by rw [← hQref]; exact hQa2 star
  have hQR : (2 : ℝ) ≤ Q := by exact_mod_cast hQ2
  have hQpos : (0 : ℝ) < Q := by linarith
  have hQ_pow_le (t : ℝ) (ht : 0 ≤ t) : (Q : ℝ) ^ t ≤ N ^ (t * epsilon) := by
    calc (Q : ℝ) ^ t ≤ (N ^ epsilon) ^ t := Real.rpow_le_rpow hQpos.le hQub ht
      _ = N ^ (t * epsilon) := by rw [← Real.rpow_mul hNpos.le, mul_comm]
  have hQ_pow_nat_le (k : ℕ) : (Q : ℝ) ^ k ≤ N ^ ((k : ℝ) * epsilon) := by
    rw [← Real.rpow_natCast]; exact hQ_pow_le k (Nat.cast_nonneg k)
  have hQ100_le : (Q : ℝ) ^ 100 ≤ N ^ (1 / 2 : ℝ) :=
    (hQ_pow_nat_le 100).trans (Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith))
  have hQ50_le : (Q : ℝ) ^ 50 ≤ N ^ (1 / 4 : ℝ) :=
    (hQ_pow_nat_le 50).trans (Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith))
  have hQ30_le : (Q : ℝ) ^ 30 ≤ N ^ (3 / 20 : ℝ) :=
    (hQ_pow_nat_le 30).trans (Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith))
  have hQ9_le : (Q : ℝ) ^ 9 ≤ N ^ (9 / 200 : ℝ) :=
    (hQ_pow_nat_le 9).trans (Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith))
  have hQ8_le : (Q : ℝ) ^ 8 ≤ N ^ (1 / 25 : ℝ) :=
    (hQ_pow_nat_le 8).trans (Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith))
  have hQ1_le : (Q : ℝ) ≤ N ^ (1 / 200 : ℝ) :=
    hQub.trans (Real.rpow_le_rpow_of_exponent_le hN1 heps200)
  have hTpos : (0 : ℝ) < grid.targetModulus := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos 5) hTlb
  have hT_ub' : (grid.targetModulus : ℝ) ≤ N ^ (6 : ℝ) := by
    calc (grid.targetModulus : ℝ) ≤ (Q : ℝ) * N ^ (5 : ℝ) := hTub.le
      _ ≤ N ^ (1 : ℝ) * N ^ (5 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (hQ1_le.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 / 200 : ℝ) ≤ 1)))
            (Real.rpow_nonneg hNpos.le 5)
      _ = N ^ (6 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
  have ha0_lb : N ^ (-(1 / 20 : ℝ)) ≤ (A : ℝ) / (B : ℝ) * (mFixed : ℝ) := by
    have hm1 : (1 : ℝ) ≤ mFixed := by exact_mod_cast hmF1
    have h1 : N ^ (-(1 / 20 : ℝ)) ≤ (A : ℝ) / (B : ℝ) := by
      rw [Real.rpow_neg hNpos.le]
      have := inv_anti₀ (div_pos hBR hAR) hBA
      simpa [inv_div] using this
    exact h1.trans (le_mul_of_one_le_right (by positivity) hm1)
  have ha0_ub : (A : ℝ) / (B : ℝ) * (mFixed : ℝ) ≤ N ^ (1 / 5 : ℝ) := by
    calc (A : ℝ) / (B : ℝ) * (mFixed : ℝ)
        ≤ N ^ (1 / 10 : ℝ) * N ^ (1 / 10 : ℝ) := mul_le_mul hAB hmFub (by positivity) (by positivity)
      _ = N ^ (1 / 5 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
  have hδ_le_half (e : ℕ) (he : 1 ≤ e) : ((Q : ℝ) ^ e)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; apply inv_anti₀ (by norm_num)
    exact hQR.trans (le_self_pow₀ (by linarith) (by omega))
  let a0 : ℝ := (A : ℝ) / (B : ℝ) * (mFixed : ℝ)
  let slope (g : Fin shape.groups) (v : ℕ) : ℝ :=
    (A : ℝ) / (B : ℝ) * (if g = ref.1 then (mFixed * v : ℝ) else (mConst g : ℝ))
  let S := Finset.Ico M (M + W)
  have hQ_grp : (Fintype.card (Fin shape.groups) : ℝ) ≤ 2 := by
    rw [Fintype.card_fin]; rcases shape.groups_one_or_two with h | h <;> norm_num [h]
  let upSet := S.filter fun v =>
    ∃ (g : Fin shape.groups) (a : Fin shape.baseCount) (h : ℕ),
      grid.lowerHeight a < h ∧ h ≤ localUpperHeight fixed epsilon N a ∧
      ∃ (k l : ℤ), |(k : ℝ)| ≤ (Q : ℝ) ^ 30 ∧ 1 ≤ |(l : ℝ)| ∧ |(l : ℝ)| ≤ (Q : ℝ) ^ 30 ∧
        circleNorm ((k : ℝ) * slope g v / (localBaseRadix fixed epsilon N a : ℝ) ^ h +
          (l : ℝ) * slope ref.1 v / (grid.targetModulus : ℝ)) < ((Q : ℝ) ^ 100)⁻¹
  let kr := Finset.Icc (-⌊(Q : ℝ) ^ 30⌋) ⌊(Q : ℝ) ^ 30⌋
  have hkr_card : (kr.card : ℝ) ≤ 3 * (Q : ℝ) ^ 30 := by
    have h1 := card_int_abs_le ((Q : ℝ) ^ 30) (by positivity)
    have h2 : (1 : ℝ) ≤ (Q : ℝ) ^ 30 := one_le_pow₀ (by linarith)
    linarith
  have hper_test (g : Fin shape.groups) (a : Fin shape.baseCount) (h : ℕ)
      (hh1 : grid.lowerHeight a < h) (k l : ℤ)
      (hk : |(k : ℝ)| ≤ (Q : ℝ) ^ 30) (hl1 : 1 ≤ |(l : ℝ)|) (hl2 : |(l : ℝ)| ≤ (Q : ℝ) ^ 30) :
      ((S.filter fun v =>
        circleNorm ((k : ℝ) * slope g v / (localBaseRadix fixed epsilon N a : ℝ) ^ h +
          (l : ℝ) * slope ref.1 v / (grid.targetModulus : ℝ)) < ((Q : ℝ) ^ 100)⁻¹).card : ℝ) / (W : ℝ) ≤
        4 * ((Q : ℝ) ^ 100)⁻¹ := by
    let U' : ℝ := (localBaseRadix fixed epsilon N a : ℝ) ^ h
    have hU'_lb : N ^ (10 : ℝ) ≤ U' := (hlow a).1.trans
      (pow_le_pow_right₀ (by exact_mod_cast Nat.le_trans (by decide : 1 ≤ 2) (hQa2 a)) hh1.le)
    let u : ℝ := a0 * ((l : ℝ) / (grid.targetModulus : ℝ) +
      if g = ref.1 then (k : ℝ) / U' else 0)
    let c' : ℝ := if g = ref.1 then 0 else (k : ℝ) * ((A : ℝ) / (B : ℝ) * (mConst g : ℝ)) / U'
    have hrew (v : ℕ) :
        (k : ℝ) * slope g v / (localBaseRadix fixed epsilon N a : ℝ) ^ h +
          (l : ℝ) * slope ref.1 v / (grid.targetModulus : ℝ) =
          u * (v : ℝ) + c' := by
      simp only [slope, a0, u, c', U', ite_true]; split_ifs <;> ring
    simp_rw [hrew]
    have hfrac_lb : N ^ (-(51 / 10 : ℝ)) ≤ |(l : ℝ) / (grid.targetModulus : ℝ) +
        if g = ref.1 then (k : ℝ) / U' else 0| := by
      have hlT_lb : 1 / (Q * N ^ (5 : ℝ)) ≤ |(l : ℝ) / (grid.targetModulus : ℝ)| := by
        rw [abs_div, abs_of_pos hTpos]
        exact div_le_div₀ (by norm_num) hl1 hTpos hTub.le
      have hkU_ub : |(k : ℝ) / U'| ≤ 1 / (2 * (Q * N ^ (5 : ℝ))) := by
        rw [abs_div, abs_of_pos (lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos 10) hU'_lb)]
        calc |(k : ℝ)| / U' ≤ (Q : ℝ) ^ 30 / N ^ (10 : ℝ) := by gcongr
          _ ≤ 1 / (2 * (Q * N ^ (5 : ℝ))) := by
              rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hNpos 10) (by positivity)]
              have h2Q31 : 2 * (Q : ℝ) ^ 31 ≤ N ^ (5 : ℝ) := by
                calc 2 * (Q : ℝ) ^ 31
                    ≤ N ^ (1 / 4 : ℝ) * N ^ (31 / 200 : ℝ) := by
                      apply mul_le_mul (by linarith)
                        ((hQ_pow_nat_le 31).trans (Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith)))
                        (by positivity) (by positivity)
                  _ = N ^ (81 / 200 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
                  _ ≤ N ^ (5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
              have hpow10 : N ^ (10 : ℝ) = N ^ (5 : ℝ) * N ^ (5 : ℝ) := by
                rw [← Real.rpow_add hNpos]; norm_num
              rw [hpow10]
              have hQ31 : (Q : ℝ) ^ 30 * (2 * (Q : ℝ)) = 2 * (Q : ℝ) ^ 31 := by ring
              nlinarith [Real.rpow_pos_of_pos hNpos 5]
      have hsum_lb : 1 / (2 * (Q * N ^ (5 : ℝ))) ≤
          |(l : ℝ) / (grid.targetModulus : ℝ) + if g = ref.1 then (k : ℝ) / U' else 0| := by
        have hhalf : 1 / (Q * N ^ (5 : ℝ)) - 1 / (2 * (Q * N ^ (5 : ℝ))) =
            1 / (2 * (Q * N ^ (5 : ℝ))) := by field_simp [hQpos.ne', hNpos.ne']; ring
        have hle_dbl : 1 / (2 * (Q * N ^ (5 : ℝ))) ≤ 1 / (Q * N ^ (5 : ℝ)) := by
          have : 0 ≤ 1 / (2 * (Q * N ^ (5 : ℝ))) := by positivity
          linarith
        split_ifs
        · have htri := abs_sub_abs_le_abs_sub ((l : ℝ) / (grid.targetModulus : ℝ)) (-(k : ℝ) / U')
          simp only [sub_neg_eq_add, neg_div, abs_neg] at htri
          linarith
        · rw [add_zero]; exact hle_dbl.trans hlT_lb
      refine le_trans ?_ hsum_lb
      rw [Real.rpow_neg hNpos.le, one_div]; apply inv_anti₀ (by positivity)
      calc 2 * ((Q : ℝ) * N ^ (5 : ℝ))
          ≤ (N ^ (1 / 16 : ℝ) * N ^ (1 / 200 : ℝ)) * N ^ (5 : ℝ) := by
            have h2_le : (2 : ℝ) ≤ N ^ (1 / 16 : ℝ) := by
              have h16_pow : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
                rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
                norm_num
              have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 16) h16_N (by norm_num : (0 : ℝ) ≤ 1 / 4)
              rw [h16_pow, ← Real.rpow_mul hNpos.le] at h
              rwa [show (1 / 4 : ℝ) * (1 / 4) = 1 / 16 by norm_num] at h
            have h2Q : 2 * (Q : ℝ) ≤ N ^ (1 / 16 : ℝ) * N ^ (1 / 200 : ℝ) :=
              mul_le_mul h2_le hQ1_le (by positivity) (by positivity)
            nlinarith [Real.rpow_pos_of_pos hNpos 5]
        _ = N ^ (27 / 400 : ℝ) * N ^ (5 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
        _ ≤ N ^ (1 / 10 : ℝ) * N ^ (5 : ℝ) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)) (Real.rpow_nonneg hNpos.le 5)
        _ = N ^ (51 / 10 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
    have hfrac_ub : |(l : ℝ) / (grid.targetModulus : ℝ) +
        if g = ref.1 then (k : ℝ) / U' else 0| ≤ N ^ (-(45 / 10 : ℝ)) := by
      have h1 : |(l : ℝ) / (grid.targetModulus : ℝ)| ≤ (Q : ℝ) ^ 30 / N ^ (5 : ℝ) := by
        rw [abs_div, abs_of_pos hTpos]
        exact div_le_div₀ (by positivity) hl2 (Real.rpow_pos_of_pos hNpos 5) hTlb
      have h2 : |(k : ℝ) / U'| ≤ (Q : ℝ) ^ 30 / N ^ (10 : ℝ) := by
        rw [abs_div, abs_of_pos (lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos 10) hU'_lb)]
        exact div_le_div₀ (by positivity) hk (Real.rpow_pos_of_pos hNpos 10) hU'_lb
      have htri : |(l : ℝ) / (grid.targetModulus : ℝ) + if g = ref.1 then (k : ℝ) / U' else 0| ≤
          2 * (Q : ℝ) ^ 30 / N ^ (5 : ℝ) := by
        have hpow : N ^ (5 : ℝ) ≤ N ^ (10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        split_ifs
        · calc _ ≤ |(l : ℝ) / (grid.targetModulus : ℝ)| + |(k : ℝ) / U'| := abs_add_le _ _
            _ ≤ (Q : ℝ) ^ 30 / N ^ (5 : ℝ) + (Q : ℝ) ^ 30 / N ^ (5 : ℝ) :=
                add_le_add h1 (h2.trans (div_le_div_of_nonneg_left (by positivity)
                  (Real.rpow_pos_of_pos hNpos 5) hpow))
            _ = 2 * (Q : ℝ) ^ 30 / N ^ (5 : ℝ) := by ring
        · rw [add_zero]; exact h1.trans (div_le_div_of_nonneg_right (by linarith [show 0 ≤ (Q : ℝ) ^ 30 by positivity]) (by positivity))
      refine htri.trans ?_
      calc 2 * (Q : ℝ) ^ 30 / N ^ (5 : ℝ)
          ≤ (N ^ (1 / 4 : ℝ) * N ^ (3 / 20 : ℝ)) / N ^ (5 : ℝ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul (by linarith) hQ30_le (by positivity) (by positivity)) (by positivity)
        _ = N ^ (2 / 5 : ℝ) / N ^ (5 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
        _ = N ^ (-(46 / 10 : ℝ)) := by rw [← Real.rpow_sub hNpos]; norm_num
        _ ≤ N ^ (-(45 / 10 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have hu_lb : N ^ (-6 : ℝ) ≤ |u| := by
      dsimp [u]; rw [abs_mul, abs_of_pos (show 0 < a0 by dsimp [a0]; positivity)]
      calc N ^ (-6 : ℝ) ≤ N ^ (-(103 / 20 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        _ = N ^ (-(1 / 20 : ℝ)) * N ^ (-(51 / 10 : ℝ)) := by rw [← Real.rpow_add hNpos]; norm_num
        _ ≤ _ := mul_le_mul ha0_lb hfrac_lb (by positivity) (by positivity)
    have hu_ub : |u| ≤ N ^ (-4 : ℝ) := by
      dsimp [u]; rw [abs_mul, abs_of_pos (show 0 < a0 by dsimp [a0]; positivity)]
      calc _ ≤ N ^ (1 / 5 : ℝ) * N ^ (-(45 / 10 : ℝ)) :=
            mul_le_mul ha0_ub hfrac_ub (abs_nonneg _) (by positivity)
        _ = N ^ (-(43 / 10 : ℝ)) := by rw [← Real.rpow_add hNpos]; norm_num
        _ ≤ N ^ (-4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    exact rationalAffine_aff_helper hN16 hQ2 hW1 hWlb u c' 6 4 100 (by omega) hu_lb hu_ub (by norm_num) (by norm_num) (by norm_num)
      (hQ100_le.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)))
  let idx := (Finset.univ : Finset (Fin shape.groups)).biUnion fun g =>
    (Finset.univ : Finset (Fin shape.baseCount)).biUnion fun a =>
    (Finset.Ioc (grid.lowerHeight a) (localUpperHeight fixed epsilon N a)).biUnion fun h =>
    kr.biUnion fun k =>
    (kr.filter fun l => l ≠ 0).image fun l => (g, a, h, k, l)
  have hcov : upSet ⊆ idx.biUnion fun t =>
      S.filter fun v =>
        circleNorm ((t.2.2.2.1 : ℝ) * slope t.1 v / (localBaseRadix fixed epsilon N t.2.1 : ℝ) ^ t.2.2.1 +
          (t.2.2.2.2 : ℝ) * slope ref.1 v / (grid.targetModulus : ℝ)) < ((Q : ℝ) ^ 100)⁻¹ := by
    intro v hv
    obtain ⟨hvS, g, a, h, hh1, hh2, k, l, hk, hl1, hl2, hcn⟩ := Finset.mem_filter.mp hv
    have hl0 : l ≠ 0 := by intro hz; rw [hz] at hl1; norm_num at hl1
    refine Finset.mem_biUnion.mpr ⟨(g, a, h, k, l), ?_, Finset.mem_filter.mpr ⟨hvS, hcn⟩⟩
    simp only [idx, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Ioc,
      Finset.mem_image, Finset.mem_filter]
    exact ⟨g, a, h, ⟨hh1, hh2⟩, k, mem_Icc_floor_of_abs_le hk, l,
      ⟨mem_Icc_floor_of_abs_le hl2, hl0⟩, rfl⟩
  have hidx_card : (idx.card : ℝ) ≤ Ch * (9 * (Q : ℝ) ^ 60) := by
    have hc1 (g : Fin shape.groups) (a : Fin shape.baseCount) (h : ℕ) (k : ℤ) :
        (((kr.filter fun l => l ≠ 0).image fun l => (g, a, h, k, l)).card : ℝ) ≤ 3 * (Q : ℝ) ^ 30 :=
      (Nat.cast_le.mpr (Finset.card_image_le.trans (Finset.card_filter_le _ _))).trans hkr_card
    have hc2 (g : Fin shape.groups) (a : Fin shape.baseCount) (h : ℕ) :
        ((kr.biUnion fun k => (kr.filter fun l => l ≠ 0).image fun l => (g, a, h, k, l)).card : ℝ) ≤
          9 * (Q : ℝ) ^ 60 := by
      calc _ ≤ ∑ k ∈ kr, (((kr.filter fun l => l ≠ 0).image fun l => (g, a, h, k, l)).card : ℝ) := by
              exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _k ∈ kr, (3 * (Q : ℝ) ^ 30) := Finset.sum_le_sum fun k _ => hc1 g a h k
        _ = (kr.card : ℝ) * (3 * (Q : ℝ) ^ 30) := by simp [nsmul_eq_mul]
        _ ≤ (3 * (Q : ℝ) ^ 30) * (3 * (Q : ℝ) ^ 30) :=
            mul_le_mul_of_nonneg_right hkr_card (by positivity)
        _ = 9 * (Q : ℝ) ^ 60 := by ring
    have hc3 : (idx.card : ℝ) ≤ (2 * (shape.baseCount : ℝ) * Hmax) * (9 * (Q : ℝ) ^ 60) := by
      calc (idx.card : ℝ)
          ≤ ∑ g : Fin shape.groups, ∑ a : Fin shape.baseCount,
              ∑ _h ∈ Finset.Ioc (grid.lowerHeight a) (localUpperHeight fixed epsilon N a),
                (9 * (Q : ℝ) ^ 60) := by
            have h1 : (idx.card : ℝ) ≤ ∑ g : Fin shape.groups,
                (((Finset.univ : Finset (Fin shape.baseCount)).biUnion fun a =>
                  (Finset.Ioc (grid.lowerHeight a) (localUpperHeight fixed epsilon N a)).biUnion fun h =>
                  kr.biUnion fun k =>
                  (kr.filter fun l => l ≠ 0).image fun l => (g, a, h, k, l)).card : ℝ) := by
              exact_mod_cast Finset.card_biUnion_le
            refine h1.trans (Finset.sum_le_sum fun g _ => ?_)
            have h2 : (((Finset.univ : Finset (Fin shape.baseCount)).biUnion fun a =>
                  (Finset.Ioc (grid.lowerHeight a) (localUpperHeight fixed epsilon N a)).biUnion fun h =>
                  kr.biUnion fun k =>
                  (kr.filter fun l => l ≠ 0).image fun l => (g, a, h, k, l)).card : ℝ) ≤
                ∑ a : Fin shape.baseCount,
                  (((Finset.Ioc (grid.lowerHeight a) (localUpperHeight fixed epsilon N a)).biUnion fun h =>
                    kr.biUnion fun k =>
                    (kr.filter fun l => l ≠ 0).image fun l => (g, a, h, k, l)).card : ℝ) := by
              exact_mod_cast Finset.card_biUnion_le
            refine h2.trans (Finset.sum_le_sum fun a _ => ?_)
            have h3 : (((Finset.Ioc (grid.lowerHeight a) (localUpperHeight fixed epsilon N a)).biUnion fun h =>
                  kr.biUnion fun k =>
                  (kr.filter fun l => l ≠ 0).image fun l => (g, a, h, k, l)).card : ℝ) ≤
                ∑ h ∈ Finset.Ioc (grid.lowerHeight a) (localUpperHeight fixed epsilon N a),
                  ((kr.biUnion fun k =>
                    (kr.filter fun l => l ≠ 0).image fun l => (g, a, h, k, l)).card : ℝ) := by
              exact_mod_cast Finset.card_biUnion_le
            exact h3.trans (Finset.sum_le_sum fun h _ => hc2 g a h)
        _ ≤ ∑ _g : Fin shape.groups, ∑ _a : Fin shape.baseCount, Hmax * (9 * (Q : ℝ) ^ 60) := by
            apply Finset.sum_le_sum; intro g _
            apply Finset.sum_le_sum; intro a _
            simp only [Finset.sum_const, nsmul_eq_mul]
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hcard_le : (Finset.Ioc (grid.lowerHeight a) (localUpperHeight fixed epsilon N a)).card ≤
                localUpperHeight fixed epsilon N a := by simp only [Nat.card_Ioc]; omega
            exact (by exact_mod_cast hcard_le : _ ≤ (localUpperHeight fixed epsilon N a : ℝ)).trans (hup_le a)
        _ = (Fintype.card (Fin shape.groups) : ℝ) * (shape.baseCount : ℝ) * Hmax * (9 * (Q : ℝ) ^ 60) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQ_grp (Nat.cast_nonneg _)) hHmax_pos.le
    exact hc3.trans (mul_le_mul_of_nonneg_right (by dsimp [Ch]; linarith) (by positivity))
  calc (upSet.card : ℝ) / (W : ℝ)
      ≤ (∑ t ∈ idx, ((S.filter fun v =>
          circleNorm ((t.2.2.2.1 : ℝ) * slope t.1 v / (localBaseRadix fixed epsilon N t.2.1 : ℝ) ^ t.2.2.1 +
            (t.2.2.2.2 : ℝ) * slope ref.1 v / (grid.targetModulus : ℝ)) < ((Q : ℝ) ^ 100)⁻¹).card : ℝ)) / (W : ℝ) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    _ = ∑ t ∈ idx, ((S.filter fun v =>
          circleNorm ((t.2.2.2.1 : ℝ) * slope t.1 v / (localBaseRadix fixed epsilon N t.2.1 : ℝ) ^ t.2.2.1 +
            (t.2.2.2.2 : ℝ) * slope ref.1 v / (grid.targetModulus : ℝ)) < ((Q : ℝ) ^ 100)⁻¹).card : ℝ) / (W : ℝ) :=
        Finset.sum_div _ _ _
    _ ≤ ∑ _t ∈ idx, (4 * ((Q : ℝ) ^ 100)⁻¹) := by
        apply Finset.sum_le_sum; intro t ht
        simp only [idx, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Ioc,
          Finset.mem_image, Finset.mem_filter] at ht
        obtain ⟨g, a, h, ⟨hh1, _⟩, k, hk, l, ⟨hl, hl0⟩, rfl⟩ := ht
        have hk' : |(k : ℝ)| ≤ (Q : ℝ) ^ 30 := by
          rw [abs_le]; have := Finset.mem_Icc.mp hk
          constructor <;> linarith [Int.floor_le ((Q : ℝ) ^ 30), show (-(⌊(Q : ℝ) ^ 30⌋) : ℝ) ≤ k by exact_mod_cast this.1,
            show (k : ℝ) ≤ (⌊(Q : ℝ) ^ 30⌋ : ℝ) by exact_mod_cast this.2]
        have hl2' : |(l : ℝ)| ≤ (Q : ℝ) ^ 30 := by
          rw [abs_le]; have := Finset.mem_Icc.mp hl
          constructor <;> linarith [Int.floor_le ((Q : ℝ) ^ 30), show (-(⌊(Q : ℝ) ^ 30⌋) : ℝ) ≤ l by exact_mod_cast this.1,
            show (l : ℝ) ≤ (⌊(Q : ℝ) ^ 30⌋ : ℝ) by exact_mod_cast this.2]
        have hl1' : 1 ≤ |(l : ℝ)| := by exact_mod_cast Int.one_le_abs hl0
        exact hper_test g a h hh1 k l hk' hl1' hl2'
    _ = (idx.card : ℝ) * (4 * ((Q : ℝ) ^ 100)⁻¹) := by simp [nsmul_eq_mul]
    _ ≤ (Ch * (9 * (Q : ℝ) ^ 60)) * (4 * ((Q : ℝ) ^ 100)⁻¹) :=
        mul_le_mul_of_nonneg_right hidx_card (by positivity)
    _ = 36 * Ch * (Q : ℝ) ^ (-40 : ℝ) := by
        rw [show (Q : ℝ) ^ (-40 : ℝ) = ((Q : ℝ) ^ 40)⁻¹ by
          rw [Real.rpow_neg hQpos.le, show (40 : ℝ) = ((40 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
        field_simp [hQpos.ne']; ring
-- Near marginal tests


private theorem rationalAffine_near_prop {shape : LocalShape}
    (star : Fin shape.baseCount) (windowLen : ℝ) (hwin : 11 < windowLen)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (heps200 : epsilon ≤ 1 / 200)
    {A : ℤ} (hA : 0 < A) {B : ℕ} (hB : 1 ≤ B)
    {N : ℝ} (hN16 : 16 ≤ N)
    (hBA : (B : ℝ) / (A : ℝ) ≤ N ^ (1 / 20 : ℝ))
    (hAB : (A : ℝ) / (B : ℝ) ≤ N ^ (1 / 10 : ℝ))
    (h2A : 2 * (A : ℝ) ≤ N ^ (1 / 2 : ℝ))
    (hB_le : (B : ℝ) ≤ N ^ (1 / 2 : ℝ))
    (h16_N : (16 : ℝ) ≤ N ^ (1 / 4 : ℝ))
    (grid : LocalGrid (rationalAffineLocalFixed shape star windowLen hwin) epsilon N)
    (hlow : ∀ a, N ^ (10 : ℝ) ≤ (localBaseRadix (rationalAffineLocalFixed shape star windowLen hwin) epsilon N a : ℝ) ^ grid.lowerHeight a ∧
      (localBaseRadix (rationalAffineLocalFixed shape star windowLen hwin) epsilon N a : ℝ) ^ grid.lowerHeight a <
        (localRadix (rationalAffineLocalFixed shape star windowLen hwin) epsilon N : ℝ) * N ^ (10 : ℝ))
    (hTlb : N ^ (5 : ℝ) ≤ (grid.targetModulus : ℝ))
    (hTub : (grid.targetModulus : ℝ) < (localRadix (rationalAffineLocalFixed shape star windowLen hwin) epsilon N : ℝ) * N ^ (5 : ℝ))
    (hQub : (localRadix (rationalAffineLocalFixed shape star windowLen hwin) epsilon N : ℝ) ≤ N ^ epsilon)
    (hQlb : N ^ (epsilon / 2) ≤ (localRadix (rationalAffineLocalFixed shape star windowLen hwin) epsilon N : ℝ))
    (hQa2 : ∀ a, 2 ≤ localBaseRadix (rationalAffineLocalFixed shape star windowLen hwin) epsilon N a)
    (hup_le : ∀ a, (localUpperHeight (rationalAffineLocalFixed shape star windowLen hwin) epsilon N a : ℝ) ≤ 4 * windowLen / epsilon + 2)
    (mFixed : ℕ) (hmF1 : 1 ≤ mFixed) (hmFub : (mFixed : ℝ) ≤ N ^ (1 / 10 : ℝ))
    (mConst : Fin shape.groups → ℕ)
    (M W : ℕ) (hW1 : 1 ≤ W) (hWlb : N ^ (100 : ℝ) ≤ (W : ℝ)) :
    let fixed := rationalAffineLocalFixed shape star windowLen hwin
    let Q := localRadix fixed epsilon N
    let ref := fixed.reference
    let slope (g : Fin shape.groups) (v : ℕ) : ℝ :=
      (A : ℝ) / (B : ℝ) * (if g = ref.1 then (mFixed * v : ℝ) else (mConst g : ℝ))
    (((Finset.Ico M (M + W)).filter fun v =>
      ∃ (h : ℕ), 1 ≤ h ∧ h ≤ grid.lowerHeight star ∧
        |(h : ℤ) - (grid.retainedHeight : ℤ)| ≤ 8 ∧
        ∃ (k : ℤ), 1 ≤ |(k : ℝ)| ∧ |(k : ℝ)| ≤ (Q : ℝ) ^ 30 ∧
          circleNorm ((k : ℝ) * slope ref.1 v /
            (localBaseRadix fixed epsilon N star : ℝ) ^ h) < ((Q : ℝ) ^ 40)⁻¹).card : ℝ) / (W : ℝ) ≤
      204 * (Q : ℝ) ^ (-10 : ℝ) := by
  let fixed := rationalAffineLocalFixed shape star windowLen hwin
  let Hmax : ℝ := 4 * windowLen / epsilon + 2
  have hHmax_pos : 0 < Hmax := by dsimp [Hmax]; positivity
  let Ch : ℝ := 2 * (shape.baseCount : ℝ) * Hmax + 20
  have hAR : (0 : ℝ) < A := by exact_mod_cast hA
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  set Q : ℕ := localRadix fixed epsilon N
  set ref := fixed.reference
  have hNpos : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hlogN_pos : 0 < Real.log N := Real.log_pos (by linarith)
  have hQref : localBaseRadix fixed epsilon N star = Q :=
    Drawing.localBaseRadix_reference fixed epsilon N
  have hQ2 : 2 ≤ Q := by rw [← hQref]; exact hQa2 star
  have hQR : (2 : ℝ) ≤ Q := by exact_mod_cast hQ2
  have hQpos : (0 : ℝ) < Q := by linarith
  have hQ_pow_le (t : ℝ) (ht : 0 ≤ t) : (Q : ℝ) ^ t ≤ N ^ (t * epsilon) := by
    calc (Q : ℝ) ^ t ≤ (N ^ epsilon) ^ t := Real.rpow_le_rpow hQpos.le hQub ht
      _ = N ^ (t * epsilon) := by rw [← Real.rpow_mul hNpos.le, mul_comm]
  have hQ_pow_nat_le (k : ℕ) : (Q : ℝ) ^ k ≤ N ^ ((k : ℝ) * epsilon) := by
    rw [← Real.rpow_natCast]; exact hQ_pow_le k (Nat.cast_nonneg k)
  have hQ100_le : (Q : ℝ) ^ 100 ≤ N ^ (1 / 2 : ℝ) :=
    (hQ_pow_nat_le 100).trans (Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith))
  have hQ50_le : (Q : ℝ) ^ 50 ≤ N ^ (1 / 4 : ℝ) :=
    (hQ_pow_nat_le 50).trans (Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith))
  have hQ30_le : (Q : ℝ) ^ 30 ≤ N ^ (3 / 20 : ℝ) :=
    (hQ_pow_nat_le 30).trans (Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith))
  have hQ9_le : (Q : ℝ) ^ 9 ≤ N ^ (9 / 200 : ℝ) :=
    (hQ_pow_nat_le 9).trans (Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith))
  have hQ8_le : (Q : ℝ) ^ 8 ≤ N ^ (1 / 25 : ℝ) :=
    (hQ_pow_nat_le 8).trans (Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith))
  have hQ1_le : (Q : ℝ) ≤ N ^ (1 / 200 : ℝ) :=
    hQub.trans (Real.rpow_le_rpow_of_exponent_le hN1 heps200)
  have hTpos : (0 : ℝ) < grid.targetModulus := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos 5) hTlb
  have hT_ub' : (grid.targetModulus : ℝ) ≤ N ^ (6 : ℝ) := by
    calc (grid.targetModulus : ℝ) ≤ (Q : ℝ) * N ^ (5 : ℝ) := hTub.le
      _ ≤ N ^ (1 : ℝ) * N ^ (5 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (hQ1_le.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 / 200 : ℝ) ≤ 1)))
            (Real.rpow_nonneg hNpos.le 5)
      _ = N ^ (6 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
  have ha0_lb : N ^ (-(1 / 20 : ℝ)) ≤ (A : ℝ) / (B : ℝ) * (mFixed : ℝ) := by
    have hm1 : (1 : ℝ) ≤ mFixed := by exact_mod_cast hmF1
    have h1 : N ^ (-(1 / 20 : ℝ)) ≤ (A : ℝ) / (B : ℝ) := by
      rw [Real.rpow_neg hNpos.le]
      have := inv_anti₀ (div_pos hBR hAR) hBA
      simpa [inv_div] using this
    exact h1.trans (le_mul_of_one_le_right (by positivity) hm1)
  have ha0_ub : (A : ℝ) / (B : ℝ) * (mFixed : ℝ) ≤ N ^ (1 / 5 : ℝ) := by
    calc (A : ℝ) / (B : ℝ) * (mFixed : ℝ)
        ≤ N ^ (1 / 10 : ℝ) * N ^ (1 / 10 : ℝ) := mul_le_mul hAB hmFub (by positivity) (by positivity)
      _ = N ^ (1 / 5 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
  have hδ_le_half (e : ℕ) (he : 1 ≤ e) : ((Q : ℝ) ^ e)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; apply inv_anti₀ (by norm_num)
    exact hQR.trans (le_self_pow₀ (by linarith) (by omega))
  let a0 : ℝ := (A : ℝ) / (B : ℝ) * (mFixed : ℝ)
  let slope (g : Fin shape.groups) (v : ℕ) : ℝ :=
    (A : ℝ) / (B : ℝ) * (if g = ref.1 then (mFixed * v : ℝ) else (mConst g : ℝ))
  let S := Finset.Ico M (M + W)
  have hQ_grp : (Fintype.card (Fin shape.groups) : ℝ) ≤ 2 := by
    rw [Fintype.card_fin]; rcases shape.groups_one_or_two with h | h <;> norm_num [h]
  let nearSet := S.filter fun v =>
    ∃ (h : ℕ), 1 ≤ h ∧ h ≤ grid.lowerHeight star ∧
      |(h : ℤ) - (grid.retainedHeight : ℤ)| ≤ 8 ∧
      ∃ (k : ℤ), 1 ≤ |(k : ℝ)| ∧ |(k : ℝ)| ≤ (Q : ℝ) ^ 30 ∧
        circleNorm ((k : ℝ) * slope ref.1 v /
          (localBaseRadix fixed epsilon N star : ℝ) ^ h) < ((Q : ℝ) ^ 40)⁻¹
  let kr := (Finset.Icc (-⌊(Q : ℝ) ^ 30⌋) ⌊(Q : ℝ) ^ 30⌋).filter fun k => k ≠ 0
  have hkr_card : (kr.card : ℝ) ≤ 3 * (Q : ℝ) ^ 30 := by
    have h1 := card_int_abs_le ((Q : ℝ) ^ 30) (by positivity)
    have h2 : (1 : ℝ) ≤ (Q : ℝ) ^ 30 := one_le_pow₀ (by linarith)
    have hle : (kr.card : ℝ) ≤ ((Finset.Icc (-⌊(Q : ℝ) ^ 30⌋) ⌊(Q : ℝ) ^ 30⌋).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_filter_le _ _)
    linarith
  let hr : Finset ℕ := (Finset.Icc 1 (grid.lowerHeight star)).filter
    fun h : ℕ => |(h : ℤ) - (grid.retainedHeight : ℤ)| ≤ 8
  have hhr_card : (hr.card : ℝ) ≤ 17 := by
    have hsub : hr.image (fun h : ℕ => (h : ℤ)) ⊆
        Finset.Icc ((grid.retainedHeight : ℤ) - 8) ((grid.retainedHeight : ℤ) + 8) := by
      intro z hz; obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hz
      have := abs_le.mp (Finset.mem_filter.mp hh).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hc : hr.card ≤ 17 := by
      rw [← Finset.card_image_of_injective hr (Nat.cast_injective (R := ℤ))]
      exact (Finset.card_le_card hsub).trans_eq (by rw [Int.card_Icc]; omega)
    exact_mod_cast hc
  have hper (h : ℕ) (hh : h ∈ hr) (k : ℤ) (hk : k ∈ kr) :
      ((S.filter fun v =>
        circleNorm ((k : ℝ) * slope ref.1 v /
          (localBaseRadix fixed epsilon N star : ℝ) ^ h) < ((Q : ℝ) ^ 40)⁻¹).card : ℝ) / (W : ℝ) ≤
        4 * ((Q : ℝ) ^ 40)⁻¹ := by
    have hhdist := abs_le.mp (Finset.mem_filter.mp hh).2
    have hk_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
    have hk0 : k ≠ 0 := (Finset.mem_filter.mp hk).2
    have hk1 : 1 ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    have hk2 : |(k : ℝ)| ≤ (Q : ℝ) ^ 30 := by
      rw [abs_le]
      constructor <;> linarith [Int.floor_le ((Q : ℝ) ^ 30),
        show (-(⌊(Q : ℝ) ^ 30⌋) : ℝ) ≤ k by exact_mod_cast hk_mem.1,
        show (k : ℝ) ≤ (⌊(Q : ℝ) ^ 30⌋ : ℝ) by exact_mod_cast hk_mem.2]
    let u : ℝ := a0 * ((k : ℝ) / (Q : ℝ) ^ h)
    have hrew (v : ℕ) : (k : ℝ) * slope ref.1 v / (localBaseRadix fixed epsilon N star : ℝ) ^ h =
        u * (v : ℝ) + 0 := by
      rw [hQref]; dsimp [slope, a0, u]; simp only [ite_true]; ring
    simp_rw [hrew]
    have hQh_bounds : (grid.targetModulus : ℝ) / (Q : ℝ) ^ 8 ≤ (Q : ℝ) ^ h ∧
        (Q : ℝ) ^ h ≤ (grid.targetModulus : ℝ) * (Q : ℝ) ^ 8 := by
      rw [LocalGrid.targetModulus, Nat.cast_pow]
      constructor
      · rw [div_le_iff₀ (by positivity), ← pow_add]
        exact pow_le_pow_right₀ (by linarith) (by omega)
      · rw [← pow_add]
        exact pow_le_pow_right₀ (by linarith) (by omega)
    have hu_lb : N ^ (-6 : ℝ) ≤ |u| := by
      dsimp [u]; rw [abs_mul, abs_of_pos (show 0 < a0 by dsimp [a0]; positivity), abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < (Q : ℝ) ^ h)]
      have hfrac : N ^ (-(11 / 2 : ℝ)) ≤ |(k : ℝ)| / (Q : ℝ) ^ h := by
        calc N ^ (-(11 / 2 : ℝ))
            ≤ 1 / ((Q : ℝ) ^ 9 * N ^ (5 : ℝ)) := by
              rw [Real.rpow_neg hNpos.le, one_div]; apply inv_anti₀ (by positivity)
              calc (Q : ℝ) ^ 9 * N ^ (5 : ℝ)
                  ≤ N ^ (1 / 2 : ℝ) * N ^ (5 : ℝ) := by
                    gcongr; exact hQ9_le.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
                _ = N ^ (11 / 2 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
          _ ≤ |(k : ℝ)| / ((grid.targetModulus : ℝ) * (Q : ℝ) ^ 8) := by
              apply div_le_div₀ (by norm_num) hk1 (by positivity)
              have := mul_le_mul_of_nonneg_right hTub.le (by positivity : 0 ≤ (Q : ℝ) ^ 8)
              linarith [show (Q : ℝ) * N ^ (5 : ℝ) * (Q : ℝ) ^ 8 = (Q : ℝ) ^ 9 * N ^ (5 : ℝ) by ring]
          _ ≤ |(k : ℝ)| / (Q : ℝ) ^ h := by gcongr; exact hQh_bounds.2
      calc N ^ (-6 : ℝ) ≤ N ^ (-(111 / 20 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        _ = N ^ (-(1 / 20 : ℝ)) * N ^ (-(11 / 2 : ℝ)) := by rw [← Real.rpow_add hNpos]; norm_num
        _ ≤ _ := mul_le_mul ha0_lb hfrac (by positivity) (by positivity)
    have hu_ub : |u| ≤ N ^ (-4 : ℝ) := by
      dsimp [u]; rw [abs_mul, abs_of_pos (show 0 < a0 by dsimp [a0]; positivity), abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < (Q : ℝ) ^ h)]
      have hfrac : |(k : ℝ)| / (Q : ℝ) ^ h ≤ N ^ (-(9 / 2 : ℝ)) := by
        calc |(k : ℝ)| / (Q : ℝ) ^ h
            ≤ (Q : ℝ) ^ 30 / (N ^ (5 : ℝ) / (Q : ℝ) ^ 8) := by
              apply div_le_div₀ (by positivity) hk2 (by positivity)
              exact (div_le_div_of_nonneg_right hTlb (by positivity)).trans hQh_bounds.1
          _ = (Q : ℝ) ^ 38 / N ^ (5 : ℝ) := by field_simp [hQpos.ne']
          _ ≤ N ^ (1 / 2 : ℝ) / N ^ (5 : ℝ) := by
              gcongr; exact (hQ_pow_nat_le 38).trans (Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith))
          _ = N ^ (-(9 / 2 : ℝ)) := by rw [← Real.rpow_sub hNpos]; norm_num
      calc _ ≤ N ^ (1 / 5 : ℝ) * N ^ (-(9 / 2 : ℝ)) := mul_le_mul ha0_ub hfrac (by positivity) (by positivity)
        _ = N ^ (-(43 / 10 : ℝ)) := by rw [← Real.rpow_add hNpos]; norm_num
        _ ≤ N ^ (-4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    exact rationalAffine_aff_helper hN16 hQ2 hW1 hWlb u 0 6 4 40 (by omega) hu_lb hu_ub (by norm_num) (by norm_num) (by norm_num)
      ((hQ_pow_nat_le 40).trans (Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith)))
  have hcov : nearSet ⊆ (hr.product kr).biUnion fun p =>
      S.filter fun v => circleNorm ((p.2 : ℝ) * slope ref.1 v /
        (localBaseRadix fixed epsilon N star : ℝ) ^ p.1) < ((Q : ℝ) ^ 40)⁻¹ := by
    intro v hv
    obtain ⟨hvS, h, hh1, hh2, hhd, k, hk1, hk2, hcn⟩ := Finset.mem_filter.mp hv
    have hk0 : k ≠ 0 := by intro hz; rw [hz] at hk1; norm_num at hk1
    exact Finset.mem_biUnion.mpr ⟨(h, k),
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hh1, hh2⟩, hhd⟩,
        Finset.mem_filter.mpr ⟨mem_Icc_floor_of_abs_le hk2, hk0⟩⟩,
      Finset.mem_filter.mpr ⟨hvS, hcn⟩⟩
  calc (nearSet.card : ℝ) / (W : ℝ)
      ≤ ∑ p ∈ hr.product kr, ((S.filter fun v => circleNorm ((p.2 : ℝ) * slope ref.1 v /
          (localBaseRadix fixed epsilon N star : ℝ) ^ p.1) < ((Q : ℝ) ^ 40)⁻¹).card : ℝ) / (W : ℝ) := by
        rw [← Finset.sum_div]; apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ hr.product kr, (4 * ((Q : ℝ) ^ 40)⁻¹) :=
        Finset.sum_le_sum fun p hp => hper p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2
    _ = (hr.card : ℝ) * (kr.card : ℝ) * (4 * ((Q : ℝ) ^ 40)⁻¹) := by
        simp only [Finset.sum_const, Finset.product_eq_sprod, Finset.card_product, nsmul_eq_mul,
          Nat.cast_mul]
    _ ≤ 17 * (3 * (Q : ℝ) ^ 30) * (4 * ((Q : ℝ) ^ 40)⁻¹) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hhr_card hkr_card (Nat.cast_nonneg _) (by norm_num)) (by positivity)
    _ = 204 * (Q : ℝ) ^ (-10 : ℝ) := by
        rw [show (Q : ℝ) ^ (-10 : ℝ) = ((Q : ℝ) ^ 10)⁻¹ by
          rw [Real.rpow_neg hQpos.le, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
        field_simp [hQpos.ne']; ring
-- Mixed lower tests


private theorem rationalAffine_mix_prop {shape : LocalShape}
    (star : Fin shape.baseCount) (windowLen : ℝ) (hwin : 11 < windowLen)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (heps200 : epsilon ≤ 1 / 200)
    {A : ℤ} (hA : 0 < A) {B : ℕ} (hB : 1 ≤ B)
    {N : ℝ} (hN16 : 16 ≤ N)
    (hBA : (B : ℝ) / (A : ℝ) ≤ N ^ (1 / 20 : ℝ))
    (hAB : (A : ℝ) / (B : ℝ) ≤ N ^ (1 / 10 : ℝ))
    (h2A : 2 * (A : ℝ) ≤ N ^ (1 / 2 : ℝ))
    (hB_le : (B : ℝ) ≤ N ^ (1 / 2 : ℝ))
    (h16_N : (16 : ℝ) ≤ N ^ (1 / 4 : ℝ))
    (grid : LocalGrid (rationalAffineLocalFixed shape star windowLen hwin) epsilon N)
    (hlow : ∀ a, N ^ (10 : ℝ) ≤ (localBaseRadix (rationalAffineLocalFixed shape star windowLen hwin) epsilon N a : ℝ) ^ grid.lowerHeight a ∧
      (localBaseRadix (rationalAffineLocalFixed shape star windowLen hwin) epsilon N a : ℝ) ^ grid.lowerHeight a <
        (localRadix (rationalAffineLocalFixed shape star windowLen hwin) epsilon N : ℝ) * N ^ (10 : ℝ))
    (hTlb : N ^ (5 : ℝ) ≤ (grid.targetModulus : ℝ))
    (hTub : (grid.targetModulus : ℝ) < (localRadix (rationalAffineLocalFixed shape star windowLen hwin) epsilon N : ℝ) * N ^ (5 : ℝ))
    (hQub : (localRadix (rationalAffineLocalFixed shape star windowLen hwin) epsilon N : ℝ) ≤ N ^ epsilon)
    (hQlb : N ^ (epsilon / 2) ≤ (localRadix (rationalAffineLocalFixed shape star windowLen hwin) epsilon N : ℝ))
    (hQa2 : ∀ a, 2 ≤ localBaseRadix (rationalAffineLocalFixed shape star windowLen hwin) epsilon N a)
    (hup_le : ∀ a, (localUpperHeight (rationalAffineLocalFixed shape star windowLen hwin) epsilon N a : ℝ) ≤ 4 * windowLen / epsilon + 2)
    (mFixed : ℕ) (hmF1 : 1 ≤ mFixed) (hmFub : (mFixed : ℝ) ≤ N ^ (1 / 10 : ℝ))
    (mConst : Fin shape.groups → ℕ)
    (M W : ℕ) (hW1 : 1 ≤ W) (hWlb : N ^ (100 : ℝ) ≤ (W : ℝ))
    (hindep : ∀ a b, a ≠ b → ¬ MultiplicativelyDependent (shape.base a) (shape.base b))
    (hepsSep : epsilon ≤ baseSeparationGap ⟨shape.baseCount, shape.baseCount_pos,
      shape.base, shape.base_ge_two, by
        intro a b heq; by_contra hne
        exact hindep a b hne ⟨1, 1, by omega, by omega, by simp [heq]⟩⟩ / 100) :
    let fixed := rationalAffineLocalFixed shape star windowLen hwin
    let Q := localRadix fixed epsilon N
    let ref := fixed.reference
    let Hmax : ℝ := 4 * windowLen / epsilon + 2
    let Ch : ℝ := 2 * (shape.baseCount : ℝ) * Hmax + 20
    let slope (g : Fin shape.groups) (v : ℕ) : ℝ :=
      (A : ℝ) / (B : ℝ) * (if g = ref.1 then (mFixed * v : ℝ) else (mConst g : ℝ))
    (((Finset.Ico M (M + W)).filter fun v =>
      ∃ (g : Fin shape.groups) (a : Fin shape.baseCount) (h : ℕ),
        1 ≤ h ∧ h ≤ grid.lowerHeight a ∧
        ¬ (g = ref.1 ∧ a = star ∧ |(h : ℤ) - (grid.retainedHeight : ℤ)| ≤ 8) ∧
        ∃ (k l : ℤ), 1 ≤ |(k : ℝ)| ∧ |(k : ℝ)| ≤ (Q : ℝ) ^ 8 ∧
          1 ≤ |(l : ℝ)| ∧ |(l : ℝ)| ≤ (Q : ℝ) ^ 8 ∧
          circleNorm ((k : ℝ) * slope g v / (localBaseRadix fixed epsilon N a : ℝ) ^ h +
            (l : ℝ) * slope ref.1 v / (grid.targetModulus : ℝ)) < ((Q : ℝ) ^ 50)⁻¹).card : ℝ) / (W : ℝ) ≤
      72 * Ch * (Q : ℝ) ^ (-34 : ℝ) := by
  let fixed := rationalAffineLocalFixed shape star windowLen hwin
  let Hmax : ℝ := 4 * windowLen / epsilon + 2
  have hHmax_pos : 0 < Hmax := by dsimp [Hmax]; positivity
  let Ch : ℝ := 2 * (shape.baseCount : ℝ) * Hmax + 20
  have hAR : (0 : ℝ) < A := by exact_mod_cast hA
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  set Q : ℕ := localRadix fixed epsilon N
  set ref := fixed.reference
  have hNpos : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hlogN_pos : 0 < Real.log N := Real.log_pos (by linarith)
  have hQref : localBaseRadix fixed epsilon N star = Q :=
    Drawing.localBaseRadix_reference fixed epsilon N
  have hQ2 : 2 ≤ Q := by rw [← hQref]; exact hQa2 star
  have hQR : (2 : ℝ) ≤ Q := by exact_mod_cast hQ2
  have hQpos : (0 : ℝ) < Q := by linarith
  have hQ_pow_le (t : ℝ) (ht : 0 ≤ t) : (Q : ℝ) ^ t ≤ N ^ (t * epsilon) := by
    calc (Q : ℝ) ^ t ≤ (N ^ epsilon) ^ t := Real.rpow_le_rpow hQpos.le hQub ht
      _ = N ^ (t * epsilon) := by rw [← Real.rpow_mul hNpos.le, mul_comm]
  have hQ_pow_nat_le (k : ℕ) : (Q : ℝ) ^ k ≤ N ^ ((k : ℝ) * epsilon) := by
    rw [← Real.rpow_natCast]; exact hQ_pow_le k (Nat.cast_nonneg k)
  have hQ100_le : (Q : ℝ) ^ 100 ≤ N ^ (1 / 2 : ℝ) :=
    (hQ_pow_nat_le 100).trans (Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith))
  have hQ50_le : (Q : ℝ) ^ 50 ≤ N ^ (1 / 4 : ℝ) :=
    (hQ_pow_nat_le 50).trans (Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith))
  have hQ30_le : (Q : ℝ) ^ 30 ≤ N ^ (3 / 20 : ℝ) :=
    (hQ_pow_nat_le 30).trans (Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith))
  have hQ9_le : (Q : ℝ) ^ 9 ≤ N ^ (9 / 200 : ℝ) :=
    (hQ_pow_nat_le 9).trans (Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith))
  have hQ8_le : (Q : ℝ) ^ 8 ≤ N ^ (1 / 25 : ℝ) :=
    (hQ_pow_nat_le 8).trans (Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith))
  have hQ1_le : (Q : ℝ) ≤ N ^ (1 / 200 : ℝ) :=
    hQub.trans (Real.rpow_le_rpow_of_exponent_le hN1 heps200)
  have hTpos : (0 : ℝ) < grid.targetModulus := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos 5) hTlb
  have hT_ub' : (grid.targetModulus : ℝ) ≤ N ^ (6 : ℝ) := by
    calc (grid.targetModulus : ℝ) ≤ (Q : ℝ) * N ^ (5 : ℝ) := hTub.le
      _ ≤ N ^ (1 : ℝ) * N ^ (5 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (hQ1_le.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 / 200 : ℝ) ≤ 1)))
            (Real.rpow_nonneg hNpos.le 5)
      _ = N ^ (6 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
  have ha0_lb : N ^ (-(1 / 20 : ℝ)) ≤ (A : ℝ) / (B : ℝ) * (mFixed : ℝ) := by
    have hm1 : (1 : ℝ) ≤ mFixed := by exact_mod_cast hmF1
    have h1 : N ^ (-(1 / 20 : ℝ)) ≤ (A : ℝ) / (B : ℝ) := by
      rw [Real.rpow_neg hNpos.le]
      have := inv_anti₀ (div_pos hBR hAR) hBA
      simpa [inv_div] using this
    exact h1.trans (le_mul_of_one_le_right (by positivity) hm1)
  have ha0_ub : (A : ℝ) / (B : ℝ) * (mFixed : ℝ) ≤ N ^ (1 / 5 : ℝ) := by
    calc (A : ℝ) / (B : ℝ) * (mFixed : ℝ)
        ≤ N ^ (1 / 10 : ℝ) * N ^ (1 / 10 : ℝ) := mul_le_mul hAB hmFub (by positivity) (by positivity)
      _ = N ^ (1 / 5 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
  have hδ_le_half (e : ℕ) (he : 1 ≤ e) : ((Q : ℝ) ^ e)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; apply inv_anti₀ (by norm_num)
    exact hQR.trans (le_self_pow₀ (by linarith) (by omega))
  let a0 : ℝ := (A : ℝ) / (B : ℝ) * (mFixed : ℝ)
  let slope (g : Fin shape.groups) (v : ℕ) : ℝ :=
    (A : ℝ) / (B : ℝ) * (if g = ref.1 then (mFixed * v : ℝ) else (mConst g : ℝ))
  let S := Finset.Ico M (M + W)
  have hQ_grp : (Fintype.card (Fin shape.groups) : ℝ) ≤ 2 := by
    rw [Fintype.card_fin]; rcases shape.groups_one_or_two with h | h <;> norm_num [h]
  let bases : DistinctBases := ⟨shape.baseCount, shape.baseCount_pos, shape.base,
    shape.base_ge_two, by
      intro a b heq; by_contra hne
      exact hindep a b hne ⟨1, 1, by omega, by omega, by simp [heq]⟩⟩
  let Λ₀ : ℝ := baseSeparationGap bases
  have hΛ₀_pos : 0 < Λ₀ := baseSeparationGap_pos hindep
  let mixSet := S.filter fun v =>
    ∃ (g : Fin shape.groups) (a : Fin shape.baseCount) (h : ℕ),
      1 ≤ h ∧ h ≤ grid.lowerHeight a ∧
      ¬ (g = ref.1 ∧ a = star ∧ |(h : ℤ) - (grid.retainedHeight : ℤ)| ≤ 8) ∧
      ∃ (k l : ℤ), 1 ≤ |(k : ℝ)| ∧ |(k : ℝ)| ≤ (Q : ℝ) ^ 8 ∧
        1 ≤ |(l : ℝ)| ∧ |(l : ℝ)| ≤ (Q : ℝ) ^ 8 ∧
        circleNorm ((k : ℝ) * slope g v / (localBaseRadix fixed epsilon N a : ℝ) ^ h +
          (l : ℝ) * slope ref.1 v / (grid.targetModulus : ℝ)) < ((Q : ℝ) ^ 50)⁻¹
  let kr := (Finset.Icc (-⌊(Q : ℝ) ^ 8⌋) ⌊(Q : ℝ) ^ 8⌋).filter fun k => k ≠ 0
  have hkr_card : (kr.card : ℝ) ≤ 3 * (Q : ℝ) ^ 8 := by
    have h1 := card_int_abs_le ((Q : ℝ) ^ 8) (by positivity)
    have h2 : (1 : ℝ) ≤ (Q : ℝ) ^ 8 := one_le_pow₀ (by linarith)
    have hle : (kr.card : ℝ) ≤ ((Finset.Icc (-⌊(Q : ℝ) ^ 8⌋) ⌊(Q : ℝ) ^ 8⌋).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_filter_le _ _)
    linarith
  have hper (g : Fin shape.groups) (a : Fin shape.baseCount) (h : ℕ)
      (hh1 : 1 ≤ h) (hh2 : h ≤ grid.lowerHeight a)
      (hnot : ¬ (g = ref.1 ∧ a = star ∧ |(h : ℤ) - (grid.retainedHeight : ℤ)| ≤ 8))
      (k l : ℤ) (hk1 : 1 ≤ |(k : ℝ)|) (hk2 : |(k : ℝ)| ≤ (Q : ℝ) ^ 8)
      (hl1 : 1 ≤ |(l : ℝ)|) (hl2 : |(l : ℝ)| ≤ (Q : ℝ) ^ 8) :
      ((S.filter fun v =>
        circleNorm ((k : ℝ) * slope g v / (localBaseRadix fixed epsilon N a : ℝ) ^ h +
          (l : ℝ) * slope ref.1 v / (grid.targetModulus : ℝ)) < ((Q : ℝ) ^ 50)⁻¹).card : ℝ) / (W : ℝ) ≤
        8 * ((Q : ℝ) ^ 50)⁻¹ := by
    let U'nat : ℕ := localBaseRadix fixed epsilon N a ^ h
    let U' : ℝ := (U'nat : ℝ)
    have hU'pos : 0 < U' := by dsimp [U', U'nat]; have := hQa2 a; positivity
    have hU'nat1 : 1 ≤ U'nat := Nat.one_le_pow h _ (Nat.le_trans (by decide : 1 ≤ 2) (hQa2 a))
    have hU'_eq : (localBaseRadix fixed epsilon N a : ℝ) ^ h = U' := by dsimp [U', U'nat]; push_cast; rfl
    have hU'_ub : U' ≤ N ^ (11 : ℝ) := by
      calc U' ≤ (localBaseRadix fixed epsilon N a : ℝ) ^ grid.lowerHeight a := by
            rw [← hU'_eq]; exact pow_le_pow_right₀ (by exact_mod_cast Nat.le_trans (by decide : 1 ≤ 2) (hQa2 a)) hh2
        _ ≤ (Q : ℝ) * N ^ (10 : ℝ) := (hlow a).2.le
        _ ≤ N ^ (1 : ℝ) * N ^ (10 : ℝ) :=
            mul_le_mul_of_nonneg_right
              (hQ1_le.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 / 200 : ℝ) ≤ 1)))
              (Real.rpow_nonneg hNpos.le 10)
        _ = N ^ (11 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
    let u : ℝ := a0 * ((l : ℝ) / (grid.targetModulus : ℝ) +
      if g = ref.1 then (k : ℝ) / U' else 0)
    let c' : ℝ := if g = ref.1 then 0 else (k : ℝ) * ((A : ℝ) / (B : ℝ) * (mConst g : ℝ)) / U'
    have hrew (v : ℕ) :
        (k : ℝ) * slope g v / (localBaseRadix fixed epsilon N a : ℝ) ^ h +
          (l : ℝ) * slope ref.1 v / (grid.targetModulus : ℝ) = u * (v : ℝ) + c' := by
      rw [hU'_eq]; simp only [slope, a0, u, c', ite_true]; split_ifs <;> ring
    simp_rw [hrew]
    by_cases hg : g = ref.1
    · by_cases hUlarge : N ≤ U'
      · -- Subcase B: U' ≥ N
        have hfrac_ub : |(l : ℝ) / (grid.targetModulus : ℝ) + (k : ℝ) / U'| ≤ N ^ (-(7 / 10 : ℝ)) := by
          have h1 : |(l : ℝ) / (grid.targetModulus : ℝ)| ≤ (Q : ℝ) ^ 8 / N := by
            have hN5 : N ≤ N ^ (5 : ℝ) := by
              simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 : ℝ) ≤ 5)
            rw [abs_div, abs_of_pos hTpos]
            exact div_le_div₀ (by positivity) hl2 hNpos (hN5.trans hTlb)
          have h2 : |(k : ℝ) / U'| ≤ (Q : ℝ) ^ 8 / N := by
            rw [abs_div, abs_of_pos hU'pos]; exact div_le_div₀ (by positivity) hk2 hNpos hUlarge
          calc |(l : ℝ) / (grid.targetModulus : ℝ) + (k : ℝ) / U'|
              ≤ 2 * (Q : ℝ) ^ 8 / N := by
                have := abs_add_le ((l : ℝ) / (grid.targetModulus : ℝ)) ((k : ℝ) / U')
                rw [show 2 * (Q : ℝ) ^ 8 / N = (Q : ℝ) ^ 8 / N + (Q : ℝ) ^ 8 / N by ring]
                linarith
            _ ≤ (N ^ (1 / 4 : ℝ) * N ^ (1 / 25 : ℝ)) / N :=
                div_le_div_of_nonneg_right
                  (mul_le_mul (by linarith) hQ8_le (by positivity) (by positivity)) hNpos.le
            _ = N ^ (29 / 100 : ℝ) / N ^ (1 : ℝ) := by rw [← Real.rpow_add hNpos, Real.rpow_one]; norm_num
            _ = N ^ (-(71 / 100 : ℝ)) := by rw [← Real.rpow_sub hNpos]; norm_num
            _ ≤ N ^ (-(7 / 10 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        have hfrac_lb : N ^ (-(159 / 10 : ℝ)) ≤ |(l : ℝ) / (grid.targetModulus : ℝ) + (k : ℝ) / U'| := by
          by_cases ha : a = star
          · subst ha
            have hfar : 9 ≤ |(h : ℤ) - (grid.retainedHeight : ℤ)| := by
              by_contra hlt; exact hnot ⟨hg, rfl, by omega⟩
            have hU_eq_Q : U' = (Q : ℝ) ^ h := by rw [← hU'_eq, hQref]
            have hT_eq_Q : (grid.targetModulus : ℝ) = (Q : ℝ) ^ grid.retainedHeight := by
              rw [LocalGrid.targetModulus, Nat.cast_pow]
            have hsep : 1 / (2 * max U' (grid.targetModulus : ℝ)) ≤
                |(l : ℝ) / (grid.targetModulus : ℝ) + (k : ℝ) / U'| := by
              rcases le_or_gt (grid.retainedHeight + 9) h with hge | hlt
              · have hratio : (Q : ℝ) ^ 9 * (grid.targetModulus : ℝ) ≤ U' := by
                  rw [hU_eq_Q, hT_eq_Q, ← pow_add]
                  exact pow_le_pow_right₀ (by linarith) (by omega)
                have h1 : 1 / (grid.targetModulus : ℝ) ≤ |(l : ℝ) / (grid.targetModulus : ℝ)| := by
                  rw [abs_div, abs_of_pos hTpos]; gcongr
                have h2 : |(k : ℝ) / U'| ≤ 1 / (2 * (grid.targetModulus : ℝ)) := by
                  rw [abs_div, abs_of_pos hU'pos]
                  calc |(k : ℝ)| / U' ≤ (Q : ℝ) ^ 8 / ((Q : ℝ) ^ 9 * (grid.targetModulus : ℝ)) := by gcongr
                    _ = 1 / ((Q : ℝ) * (grid.targetModulus : ℝ)) := by field_simp [hQpos.ne', hTpos.ne']
                    _ ≤ 1 / (2 * (grid.targetModulus : ℝ)) := by gcongr
                have htri := abs_sub_abs_le_abs_sub ((l : ℝ) / (grid.targetModulus : ℝ)) (-(k : ℝ) / U')
                simp only [sub_neg_eq_add, neg_div, abs_neg] at htri
                have hm : (grid.targetModulus : ℝ) ≤ max U' (grid.targetModulus : ℝ) := le_max_right _ _
                have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by positivity)
                  (mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 2))
                have hhalf : 1 / (grid.targetModulus : ℝ) - 1 / (2 * (grid.targetModulus : ℝ)) =
                    1 / (2 * (grid.targetModulus : ℝ)) := by field_simp [hTpos.ne']; ring
                linarith
              · have hge' : h + 9 ≤ grid.retainedHeight := by
                  have := le_abs.mp hfar; omega
                have hratio : (Q : ℝ) ^ 9 * U' ≤ (grid.targetModulus : ℝ) := by
                  rw [hU_eq_Q, hT_eq_Q, ← pow_add]
                  exact pow_le_pow_right₀ (by linarith) (by omega)
                have h1 : 1 / U' ≤ |(k : ℝ) / U'| := by
                  rw [abs_div, abs_of_pos hU'pos]; gcongr
                have h2 : |(l : ℝ) / (grid.targetModulus : ℝ)| ≤ 1 / (2 * U') := by
                  rw [abs_div, abs_of_pos hTpos]
                  calc |(l : ℝ)| / (grid.targetModulus : ℝ) ≤ (Q : ℝ) ^ 8 / ((Q : ℝ) ^ 9 * U') := by gcongr
                    _ = 1 / ((Q : ℝ) * U') := by field_simp [hQpos.ne', hU'pos.ne']
                    _ ≤ 1 / (2 * U') := by gcongr
                have htri := abs_sub_abs_le_abs_sub ((k : ℝ) / U') (-(l : ℝ) / (grid.targetModulus : ℝ))
                simp only [sub_neg_eq_add, neg_div, abs_neg] at htri
                rw [add_comm ((k : ℝ) / U')] at htri
                have hm : U' ≤ max U' (grid.targetModulus : ℝ) := le_max_left _ _
                have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by positivity)
                  (mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 2))
                have hhalf : 1 / U' - 1 / (2 * U') = 1 / (2 * U') := by field_simp [hU'pos.ne']; ring
                linarith
            refine le_trans ?_ hsep
            rw [Real.rpow_neg hNpos.le, one_div]; apply inv_anti₀ (by positivity)
            have hmax_le : max U' (grid.targetModulus : ℝ) ≤ N ^ (11 : ℝ) :=
              max_le hU'_ub (hT_ub'.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)))
            calc 2 * max U' (grid.targetModulus : ℝ)
                ≤ N ^ (1 : ℝ) * N ^ (11 : ℝ) := by
                  rw [Real.rpow_one]; exact mul_le_mul (by linarith) hmax_le (by positivity) (by linarith)
              _ = N ^ (12 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
              _ ≤ N ^ (159 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
          · -- Subcase B2: foreign base a ≠ star
            have hnum_ne : k * (grid.targetModulus : ℤ) + l * (U'nat : ℤ) ≠ 0 := by
              intro hrel
              have hQref_eq : (localBaseRadix fixed epsilon N star : ℕ) = Q := hQref
              let ea : ℕ := (Int.floor (Real.log (Q : ℝ) / Real.log (shape.base a : ℝ))).toNat
              let es : ℕ := (Int.floor (epsilon * (Real.log N / Real.log (shape.base star : ℝ)))).toNat
              have hU_pow : U'nat = shape.base a ^ (ea * h) := by
                dsimp [U'nat, localBaseRadix, ea]; rw [pow_mul]
              have hT_pow : grid.targetModulus = shape.base star ^ (es * grid.retainedHeight) := by
                rw [LocalGrid.targetModulus]
                change localRadix fixed epsilon N ^ grid.retainedHeight = _
                dsimp [localRadix, fixed, rationalAffineLocalFixed, es]
                rw [pow_mul]
              rw [hU_pow, hT_pow] at hrel
              have hobs := mixed_relation_l1_obstruction
                (shape.base_ge_two a) (shape.base_ge_two star)
                (ea * h) (es * grid.retainedHeight)
                (by intro hz; rw [hz] at hl1; norm_num at hl1)
                (by positivity : 0 < (Q : ℝ) ^ 8) hk2 hl2 hrel
              rw [← hT_pow] at hobs
              have hsep_le : Λ₀ ≤ primeL1Separation (shape.base a) (shape.base star) :=
                baseSeparationGap_le (bases := bases) ha
              have hlogT_lb : 5 * Real.log N ≤ Real.log (grid.targetModulus : ℝ) := by
                have h := Real.log_le_log (Real.rpow_pos_of_pos hNpos 5) hTlb
                rwa [Real.log_rpow hNpos] at h
              have hlogQ_ub : Real.log ((Q : ℝ) ^ 8) ≤ 8 * epsilon * Real.log N := by
                rw [Real.log_pow]
                have h := Real.log_le_log hQpos hQub
                rw [Real.log_rpow hNpos] at h
                push_cast; linarith
              have hle_sep : 5 * Real.log N * Λ₀ ≤ 24 * epsilon * Real.log N := by
                calc 5 * Real.log N * Λ₀
                    ≤ Real.log (grid.targetModulus : ℝ) * primeL1Separation (shape.base a) (shape.base star) :=
                      mul_le_mul hlogT_lb hsep_le hΛ₀_pos.le (by linarith)
                  _ ≤ 3 * Real.log ((Q : ℝ) ^ 8) := hobs
                  _ ≤ 24 * epsilon * Real.log N := by linarith
              have heps_lam : epsilon ≤ Λ₀ / 100 := hepsSep
              nlinarith [hlogN_pos, hΛ₀_pos]
            have hnum_ge1 : (1 : ℝ) ≤ |(k : ℝ) * (grid.targetModulus : ℝ) + (l : ℝ) * U'| := by
              have h1 : (1 : ℤ) ≤ |k * (grid.targetModulus : ℤ) + l * (U'nat : ℤ)| :=
                Int.one_le_abs hnum_ne
              have h2 : (1 : ℝ) ≤ ((|k * (grid.targetModulus : ℤ) + l * (U'nat : ℤ)| : ℤ) : ℝ) := by
                exact_mod_cast h1
              simpa [Int.cast_abs, Int.cast_add, Int.cast_mul, Int.cast_natCast, U'] using h2
            have hrew_frac : (l : ℝ) / (grid.targetModulus : ℝ) + (k : ℝ) / U' =
                ((k : ℝ) * (grid.targetModulus : ℝ) + (l : ℝ) * U') / (U' * (grid.targetModulus : ℝ)) := by
              field_simp [hTpos.ne', hU'pos.ne']; ring
            rw [hrew_frac, abs_div, abs_of_pos (mul_pos hU'pos hTpos)]
            calc N ^ (-(159 / 10 : ℝ))
                = 1 / N ^ (159 / 10 : ℝ) := by rw [Real.rpow_neg hNpos.le, one_div]
              _ ≤ 1 / (U' * (grid.targetModulus : ℝ)) := by
                  have hUT : U' * (grid.targetModulus : ℝ) ≤ N ^ (159 / 10 : ℝ) := by
                    have hU10 : U' ≤ (Q : ℝ) * N ^ (10 : ℝ) := by
                      rw [← hU'_eq]
                      exact (pow_le_pow_right₀ (by exact_mod_cast Nat.le_trans (by decide : 1 ≤ 2) (hQa2 a)) hh2).trans (hlow a).2.le
                    calc U' * (grid.targetModulus : ℝ)
                        ≤ ((Q : ℝ) * N ^ (10 : ℝ)) * ((Q : ℝ) * N ^ (5 : ℝ)) :=
                          mul_le_mul hU10 hTub.le hTpos.le (by positivity)
                      _ = (Q : ℝ) ^ 2 * N ^ (15 : ℝ) := by
                          rw [show (Q : ℝ) * N ^ (10 : ℝ) * ((Q : ℝ) * N ^ (5 : ℝ)) =
                            (Q : ℝ) ^ 2 * (N ^ (10 : ℝ) * N ^ (5 : ℝ)) by ring, ← Real.rpow_add hNpos]; norm_num
                      _ ≤ N ^ (1 / 2 : ℝ) * N ^ (15 : ℝ) :=
                          mul_le_mul_of_nonneg_right
                            ((hQ_pow_nat_le 2).trans (Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith)))
                            (Real.rpow_nonneg hNpos.le 15)
                      _ = N ^ (31 / 2 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
                      _ ≤ N ^ (159 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
                  exact one_div_le_one_div_of_le (mul_pos hU'pos hTpos) hUT
              _ ≤ _ := div_le_div_of_nonneg_right hnum_ge1 (by positivity)
        have hu_lb : N ^ (-16 : ℝ) ≤ |u| := by
          dsimp [u]; rw [if_pos hg, abs_mul, abs_of_pos (show 0 < a0 by dsimp [a0]; positivity)]
          calc N ^ (-16 : ℝ) ≤ N ^ (-(319 / 20 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
            _ = N ^ (-(1 / 20 : ℝ)) * N ^ (-(159 / 10 : ℝ)) := by
                rw [← Real.rpow_add hNpos]; norm_num
            _ ≤ _ := mul_le_mul ha0_lb hfrac_lb (by positivity) (by positivity)
        have hu_ub : |u| ≤ N ^ (-(1 / 2 : ℝ)) := by
          dsimp [u]; rw [if_pos hg, abs_mul, abs_of_pos (show 0 < a0 by dsimp [a0]; positivity)]
          calc _ ≤ N ^ (1 / 5 : ℝ) * N ^ (-(7 / 10 : ℝ)) :=
                mul_le_mul ha0_ub hfrac_ub (abs_nonneg _) (by positivity)
            _ = N ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add hNpos]; norm_num
        exact (rationalAffine_aff_helper hN16 hQ2 hW1 hWlb u c' 16 (1 / 2) 50 (by omega) hu_lb hu_ub (by norm_num) (by norm_num) (by norm_num)
          (hQ50_le.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)))).trans (by gcongr; norm_num)
      · -- Subcase C: U' < N (rational denominator bound)
        push_neg at hUlarge
        have hl0 : l ≠ 0 := by intro hz; rw [hz] at hl1; norm_num at hl1
        have hT_nat1 : 1 ≤ grid.targetModulus := by
          have : (0 : ℝ) < (grid.targetModulus : ℝ) := hTpos
          have : 0 < grid.targetModulus := by exact_mod_cast this
          omega
        obtain ⟨p, d, hd1, hcop, hu_eq, hd_lb, hd_ub⟩ :=
          rationalAffine_reduced_den_bounds hA hB hmF1 hU'nat1 hT_nat1 k l hl0
        have hu_rat : u = (p : ℝ) / (d : ℝ) := by
          dsimp [u, a0]; rw [if_pos hg, add_comm]; simpa [U'] using hu_eq
        have hd_lb_N : N ^ (3 : ℝ) ≤ (d : ℝ) := by
          refine le_trans ?_ hd_lb
          have hden_ub : (A : ℝ) * (mFixed : ℝ) * |(l : ℝ)| * U' ≤ N ^ (2 : ℝ) := by
            calc (A : ℝ) * (mFixed : ℝ) * |(l : ℝ)| * U'
                ≤ N ^ (1 / 2 : ℝ) * N ^ (1 / 10 : ℝ) * N ^ (1 / 25 : ℝ) * N ^ (1 : ℝ) := by
                  rw [Real.rpow_one]
                  apply mul_le_mul (mul_le_mul (mul_le_mul (by linarith) hmFub (by positivity) (by positivity))
                    (hl2.trans hQ8_le) (abs_nonneg _) (by positivity)) hUlarge.le (by positivity) (by positivity)
              _ = N ^ (41 / 25 : ℝ) := by
                  rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; norm_num
              _ ≤ N ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
          have hden_pos : 0 < (A : ℝ) * (mFixed : ℝ) * |(l : ℝ)| * U' := by positivity
          calc N ^ (3 : ℝ) = N ^ (5 : ℝ) / N ^ (2 : ℝ) := by rw [← Real.rpow_sub hNpos]; norm_num
            _ ≤ (grid.targetModulus : ℝ) / ((A : ℝ) * (mFixed : ℝ) * |(l : ℝ)| * U') :=
                div_le_div₀ (by positivity) hTlb hden_pos hden_ub
        have hd_ub_N : (d : ℝ) ≤ N ^ (8 : ℝ) := by
          calc (d : ℝ) ≤ (B : ℝ) * U' * (grid.targetModulus : ℝ) := by dsimp [U']; exact_mod_cast hd_ub
            _ ≤ N ^ (1 / 2 : ℝ) * N ^ (1 : ℝ) * N ^ (6 : ℝ) := by
                rw [Real.rpow_one]; gcongr
            _ = N ^ (15 / 2 : ℝ) := by rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; norm_num
            _ ≤ N ^ (8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        have hsub : S.filter (fun v : ℕ => circleNorm (u * (v : ℝ) + c') < ((Q : ℝ) ^ 50)⁻¹) ⊆
            S.filter (fun v : ℕ => circleNorm ((p : ℝ) / (d : ℝ) * (v : ℝ) + c') ≤ ((Q : ℝ) ^ 50)⁻¹) := fun _ hv => by
          simp only [Finset.mem_filter] at hv ⊢; exact ⟨hv.1, by rw [← hu_rat]; exact hv.2.le⟩
        have hcard : ((S.filter (fun v : ℕ => circleNorm (u * (v : ℝ) + c') < ((Q : ℝ) ^ 50)⁻¹)).card : ℝ) ≤
            ((S.filter (fun v : ℕ => circleNorm ((p : ℝ) / (d : ℝ) * (v : ℝ) + c') ≤ ((Q : ℝ) ^ 50)⁻¹)).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub)
        have hprop := (div_le_div_of_nonneg_right hcard (by positivity)).trans
          (rational_near_int_proportion_le M W hW1 hd1 hcop c' (δ := ((Q : ℝ) ^ 50)⁻¹) (by positivity) (hδ_le_half 50 (by omega)))
        have hterm1 : 3 / (d : ℝ) ≤ ((Q : ℝ) ^ 50)⁻¹ := by
          calc 3 / (d : ℝ) ≤ 3 / N ^ (3 : ℝ) := by gcongr
            _ ≤ N ^ (1 / 4 : ℝ) / N ^ (3 : ℝ) := by gcongr; linarith
            _ = N ^ (-(11 / 4 : ℝ)) := by rw [← Real.rpow_sub hNpos]; norm_num
            _ ≤ N ^ (-(1 / 4 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
            _ ≤ ((Q : ℝ) ^ 50)⁻¹ := by rw [Real.rpow_neg hNpos.le]; exact inv_anti₀ (by positivity) hQ50_le
        have hterm2 : 6 * (d : ℝ) / (W : ℝ) ≤ ((Q : ℝ) ^ 50)⁻¹ := by
          calc 6 * (d : ℝ) / (W : ℝ) ≤ 6 * N ^ (8 : ℝ) / N ^ (100 : ℝ) := by gcongr
            _ ≤ N ^ (1 / 4 : ℝ) * N ^ (8 : ℝ) / N ^ (100 : ℝ) := by gcongr; linarith
            _ = N ^ (-(367 / 4 : ℝ)) := by rw [← Real.rpow_add hNpos, ← Real.rpow_sub hNpos]; norm_num
            _ ≤ N ^ (-(1 / 4 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
            _ ≤ ((Q : ℝ) ^ 50)⁻¹ := by rw [Real.rpow_neg hNpos.le]; exact inv_anti₀ (by positivity) hQ50_le
        linarith
    · -- g ≠ ref: u = a0 * l / T_*
      have hu_lb : N ^ (-6 : ℝ) ≤ |u| := by
        dsimp [u]; rw [if_neg hg, add_zero, abs_mul, abs_of_pos (show 0 < a0 by dsimp [a0]; positivity),
          abs_div, abs_of_pos hTpos]
        calc N ^ (-6 : ℝ) ≤ N ^ (-(1 / 20 : ℝ)) * (1 / (Q * N ^ (5 : ℝ))) := by
              have h1 : N ^ (-(11 / 2 : ℝ)) ≤ 1 / (Q * N ^ (5 : ℝ)) := by
                rw [Real.rpow_neg hNpos.le, one_div]; apply inv_anti₀ (by positivity)
                calc (Q : ℝ) * N ^ (5 : ℝ) ≤ N ^ (1 / 2 : ℝ) * N ^ (5 : ℝ) := by
                      gcongr; exact hQ1_le.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
                  _ = N ^ (11 / 2 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
              calc N ^ (-6 : ℝ) ≤ N ^ (-(111 / 20 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
                _ = N ^ (-(1 / 20 : ℝ)) * N ^ (-(11 / 2 : ℝ)) := by rw [← Real.rpow_add hNpos]; norm_num
                _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ ≤ _ := mul_le_mul ha0_lb (div_le_div₀ (by norm_num) hl1 hTpos hTub.le) (by positivity) (by positivity)
      have hu_ub : |u| ≤ N ^ (-4 : ℝ) := by
        dsimp [u]; rw [if_neg hg, add_zero, abs_mul, abs_of_pos (show 0 < a0 by dsimp [a0]; positivity),
          abs_div, abs_of_pos hTpos]
        calc _ ≤ N ^ (1 / 5 : ℝ) * ((Q : ℝ) ^ 8 / N ^ (5 : ℝ)) := by gcongr
          _ ≤ N ^ (1 / 5 : ℝ) * (N ^ (1 / 25 : ℝ) / N ^ (5 : ℝ)) := by gcongr
          _ = N ^ (-(119 / 25 : ℝ)) := by rw [← Real.rpow_sub hNpos, ← Real.rpow_add hNpos]; norm_num
          _ ≤ N ^ (-4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      exact (rationalAffine_aff_helper hN16 hQ2 hW1 hWlb u c' 6 4 50 (by omega) hu_lb hu_ub (by norm_num) (by norm_num) (by norm_num)
        (hQ50_le.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)))).trans (by gcongr; norm_num)
  let idx := (Finset.univ : Finset (Fin shape.groups)).biUnion fun g =>
    (Finset.univ : Finset (Fin shape.baseCount)).biUnion fun a =>
    (Finset.Icc 1 (grid.lowerHeight a)).biUnion fun h =>
    kr.biUnion fun k =>
    kr.image fun l => (g, a, h, k, l)
  let goodIdx := idx.filter fun t =>
    ¬ (t.1 = ref.1 ∧ t.2.1 = star ∧ |(t.2.2.1 : ℤ) - (grid.retainedHeight : ℤ)| ≤ 8)
  have hcov : mixSet ⊆ goodIdx.biUnion fun t =>
      S.filter fun v =>
        circleNorm ((t.2.2.2.1 : ℝ) * slope t.1 v / (localBaseRadix fixed epsilon N t.2.1 : ℝ) ^ t.2.2.1 +
          (t.2.2.2.2 : ℝ) * slope ref.1 v / (grid.targetModulus : ℝ)) < ((Q : ℝ) ^ 50)⁻¹ := by
    intro v hv
    obtain ⟨hvS, g, a, h, hh1, hh2, hnot, k, l, hk1, hk2, hl1, hl2, hcn⟩ := Finset.mem_filter.mp hv
    have hk0 : k ≠ 0 := by intro hz; rw [hz] at hk1; norm_num at hk1
    have hl0 : l ≠ 0 := by intro hz; rw [hz] at hl1; norm_num at hl1
    refine Finset.mem_biUnion.mpr ⟨(g, a, h, k, l), Finset.mem_filter.mpr ⟨?_, hnot⟩,
      Finset.mem_filter.mpr ⟨hvS, hcn⟩⟩
    simp only [idx, kr, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Icc,
      Finset.mem_image, Finset.mem_filter]
    exact ⟨g, a, h, ⟨hh1, hh2⟩, k, ⟨Finset.mem_Icc.mp (mem_Icc_floor_of_abs_le hk2), hk0⟩,
      l, ⟨Finset.mem_Icc.mp (mem_Icc_floor_of_abs_le hl2), hl0⟩, rfl⟩
  have hidx_card : (goodIdx.card : ℝ) ≤ Ch * (9 * (Q : ℝ) ^ 16) := by
    have hc_le : (goodIdx.card : ℝ) ≤ (idx.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
    have hup_lo (a : Fin shape.baseCount) : (grid.lowerHeight a : ℝ) ≤ Hmax := by
      have h1 : (grid.lowerHeight a : ℝ) ≤ (localUpperHeight fixed epsilon N a : ℝ) := by
        have : grid.lowerHeight a ≤ localUpperHeight fixed epsilon N a := by
          have hQaPos : (0 : ℝ) < localBaseRadix fixed epsilon N a := by have := hQa2 a; positivity
          have hQaGt1 : (1 : ℝ) < localBaseRadix fixed epsilon N a :=
            by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 1 < 2) (hQa2 a)
          have hlogQa : 0 < Real.log (localBaseRadix fixed epsilon N a : ℝ) := Real.log_pos hQaGt1
          have hpow_lo : (localBaseRadix fixed epsilon N a : ℝ) ^ grid.lowerHeight a < N ^ (11 : ℝ) := by
            calc (localBaseRadix fixed epsilon N a : ℝ) ^ grid.lowerHeight a
                < (Q : ℝ) * N ^ (10 : ℝ) := (hlow a).2
              _ ≤ N ^ (1 : ℝ) * N ^ (10 : ℝ) := by
                  gcongr
                  exact hQ1_le.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 / 200 : ℝ) ≤ 1))
              _ = N ^ (11 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
          have hpow_hi : N ^ windowLen ≤ (localBaseRadix fixed epsilon N a : ℝ) ^ localUpperHeight fixed epsilon N a := by
            have hceil_le : windowLen * (Real.log N / Real.log (localBaseRadix fixed epsilon N a : ℝ)) ≤
                (localUpperHeight fixed epsilon N a : ℝ) := by
              unfold localUpperHeight
              let x : ℝ := windowLen * (Real.log N / Real.log (localBaseRadix fixed epsilon N a : ℝ))
              have h0 : 0 ≤ Int.ceil x := Int.ceil_nonneg (by positivity)
              have hc : ((Int.ceil x).toNat : ℝ) = (Int.ceil x : ℝ) := by
                exact_mod_cast Int.toNat_of_nonneg h0
              change x ≤ ((Int.ceil x).toNat : ℝ); rw [hc]; exact Int.le_ceil x
            rw [Real.rpow_def_of_pos hNpos, ← Real.rpow_natCast, Real.rpow_def_of_pos hQaPos]
            apply Real.exp_le_exp.mpr
            have := mul_le_mul_of_nonneg_left hceil_le hlogQa.le
            have heq : Real.log (localBaseRadix fixed epsilon N a : ℝ) *
                (windowLen * (Real.log N / Real.log (localBaseRadix fixed epsilon N a : ℝ))) =
                Real.log N * windowLen := by field_simp [hlogQa.ne']
            linarith
          have hN11 : N ^ (11 : ℝ) ≤ N ^ windowLen := Real.rpow_le_rpow_of_exponent_le hN1 hwin.le
          have hlt_pow : (localBaseRadix fixed epsilon N a : ℝ) ^ grid.lowerHeight a <
              (localBaseRadix fixed epsilon N a : ℝ) ^ localUpperHeight fixed epsilon N a :=
            lt_of_lt_of_le hpow_lo (hN11.trans hpow_hi)
          exact ((pow_lt_pow_iff_right₀ hQaGt1).mp hlt_pow).le
        exact_mod_cast this
      exact h1.trans (hup_le a)
    have hc3 : (idx.card : ℝ) ≤ (2 * (shape.baseCount : ℝ) * Hmax) * (9 * (Q : ℝ) ^ 16) := by
      calc (idx.card : ℝ)
          ≤ ∑ g : Fin shape.groups, ∑ a : Fin shape.baseCount,
              ∑ _h ∈ Finset.Icc 1 (grid.lowerHeight a), (9 * (Q : ℝ) ^ 16) := by
            have h1 : (idx.card : ℝ) ≤ ∑ g : Fin shape.groups,
                (((Finset.univ : Finset (Fin shape.baseCount)).biUnion fun a =>
                  (Finset.Icc 1 (grid.lowerHeight a)).biUnion fun h =>
                  kr.biUnion fun k =>
                  kr.image fun l => (g, a, h, k, l)).card : ℝ) := by
              exact_mod_cast Finset.card_biUnion_le
            refine h1.trans (Finset.sum_le_sum fun g _ => ?_)
            have h2 : (((Finset.univ : Finset (Fin shape.baseCount)).biUnion fun a =>
                  (Finset.Icc 1 (grid.lowerHeight a)).biUnion fun h =>
                  kr.biUnion fun k =>
                  kr.image fun l => (g, a, h, k, l)).card : ℝ) ≤
                ∑ a : Fin shape.baseCount,
                  (((Finset.Icc 1 (grid.lowerHeight a)).biUnion fun h =>
                    kr.biUnion fun k =>
                    kr.image fun l => (g, a, h, k, l)).card : ℝ) := by
              exact_mod_cast Finset.card_biUnion_le
            refine h2.trans (Finset.sum_le_sum fun a _ => ?_)
            have h3 : (((Finset.Icc 1 (grid.lowerHeight a)).biUnion fun h =>
                  kr.biUnion fun k =>
                  kr.image fun l => (g, a, h, k, l)).card : ℝ) ≤
                ∑ h ∈ Finset.Icc 1 (grid.lowerHeight a),
                  ((kr.biUnion fun k =>
                    kr.image fun l => (g, a, h, k, l)).card : ℝ) := by
              exact_mod_cast Finset.card_biUnion_le
            refine h3.trans (Finset.sum_le_sum fun h _ => ?_)
            calc _ ≤ ∑ k ∈ kr, ((kr.image fun l => (g, a, h, k, l)).card : ℝ) := by
                    exact_mod_cast Finset.card_biUnion_le
              _ ≤ ∑ _k ∈ kr, (3 * (Q : ℝ) ^ 8) :=
                    Finset.sum_le_sum fun k _ => (Nat.cast_le.mpr Finset.card_image_le).trans hkr_card
              _ = (kr.card : ℝ) * (3 * (Q : ℝ) ^ 8) := by simp [nsmul_eq_mul]
              _ ≤ (3 * (Q : ℝ) ^ 8) * (3 * (Q : ℝ) ^ 8) :=
                    mul_le_mul_of_nonneg_right hkr_card (by positivity)
              _ = 9 * (Q : ℝ) ^ 16 := by ring
        _ ≤ ∑ _g : Fin shape.groups, ∑ _a : Fin shape.baseCount, Hmax * (9 * (Q : ℝ) ^ 16) := by
            apply Finset.sum_le_sum; intro g _
            apply Finset.sum_le_sum; intro a _
            simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            simpa using hup_lo a
        _ = (Fintype.card (Fin shape.groups) : ℝ) * (shape.baseCount : ℝ) * Hmax * (9 * (Q : ℝ) ^ 16) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQ_grp (Nat.cast_nonneg _)) hHmax_pos.le
    exact (hc_le.trans hc3).trans (mul_le_mul_of_nonneg_right (by dsimp [Ch]; linarith) (by positivity))
  calc (mixSet.card : ℝ) / (W : ℝ)
      ≤ ∑ t ∈ goodIdx, ((S.filter fun v =>
          circleNorm ((t.2.2.2.1 : ℝ) * slope t.1 v / (localBaseRadix fixed epsilon N t.2.1 : ℝ) ^ t.2.2.1 +
            (t.2.2.2.2 : ℝ) * slope ref.1 v / (grid.targetModulus : ℝ)) < ((Q : ℝ) ^ 50)⁻¹).card : ℝ) / (W : ℝ) := by
        rw [← Finset.sum_div]; apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ goodIdx, (8 * ((Q : ℝ) ^ 50)⁻¹) := by
        apply Finset.sum_le_sum; intro t ht
        obtain ⟨hmem, hnot⟩ := Finset.mem_filter.mp ht
        simp only [idx, kr, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Icc,
          Finset.mem_image, Finset.mem_filter] at hmem
        obtain ⟨g, a, h, ⟨hh1, hh2⟩, k, ⟨hk, hk0⟩, l, ⟨hl, hl0⟩, rfl⟩ := hmem
        have hk' : |(k : ℝ)| ≤ (Q : ℝ) ^ 8 := by
          rw [abs_le]; have := hk
          constructor <;> linarith [Int.floor_le ((Q : ℝ) ^ 8),
            show (-(⌊(Q : ℝ) ^ 8⌋) : ℝ) ≤ k by exact_mod_cast this.1,
            show (k : ℝ) ≤ (⌊(Q : ℝ) ^ 8⌋ : ℝ) by exact_mod_cast this.2]
        have hl' : |(l : ℝ)| ≤ (Q : ℝ) ^ 8 := by
          rw [abs_le]; have := hl
          constructor <;> linarith [Int.floor_le ((Q : ℝ) ^ 8),
            show (-(⌊(Q : ℝ) ^ 8⌋) : ℝ) ≤ l by exact_mod_cast this.1,
            show (l : ℝ) ≤ (⌊(Q : ℝ) ^ 8⌋ : ℝ) by exact_mod_cast this.2]
        exact hper g a h hh1 hh2 hnot k l
          (by exact_mod_cast Int.one_le_abs hk0) hk'
          (by exact_mod_cast Int.one_le_abs hl0) hl'
    _ = (goodIdx.card : ℝ) * (8 * ((Q : ℝ) ^ 50)⁻¹) := by simp [nsmul_eq_mul]
    _ ≤ (Ch * (9 * (Q : ℝ) ^ 16)) * (8 * ((Q : ℝ) ^ 50)⁻¹) :=
        mul_le_mul_of_nonneg_right hidx_card (by positivity)
    _ = 72 * Ch * (Q : ℝ) ^ (-34 : ℝ) := by
        rw [show (Q : ℝ) ^ (-34 : ℝ) = ((Q : ℝ) ^ 34)⁻¹ by
          rw [Real.rpow_neg hQpos.le, show (34 : ℝ) = ((34 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
        field_simp [hQpos.ne']; ring


/-- Paper: `b:rational-affine` (`appendices/integer-affine.tex`). For any fixed pairwise-independent
bases, `groups ∈ {1, 2}`, `windowLen > 11`, `0 < epsilon ≤ min (1/200) (Λ₀ / 100)`, and fixed
`A > 0`, `B ≥ 1`, for all sufficiently large `N`, the proportion of `v ∈ [M, M + W)` (`W ≥ N^100`)
failing any upper, near-marginal, or mixed lower test is strictly less than `1 / Q`. -/
theorem eventually_rationalAffine_bad_proportion_le {shape : LocalShape}
    (star : Fin shape.baseCount) (windowLen : ℝ) (hwin : 11 < windowLen)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (heps200 : epsilon ≤ 1 / 200)
    (hindep : ∀ a b, a ≠ b → ¬ MultiplicativelyDependent (shape.base a) (shape.base b))
    (hepsSep : epsilon ≤ baseSeparationGap ⟨shape.baseCount, shape.baseCount_pos,
      shape.base, shape.base_ge_two, by
        intro a b heq; by_contra hne
        exact hindep a b hne ⟨1, 1, by omega, by omega, by simp [heq]⟩⟩ / 100)
    {A : ℤ} (hA : 0 < A) {B : ℕ} (hB : 1 ≤ B) :
    let fixed := rationalAffineLocalFixed shape star windowLen hwin
    ∀ᶠ N : ℝ in atTop,
      ∀ (grid : LocalGrid fixed epsilon N),
        (∀ a, N ^ (10 : ℝ) ≤ (localBaseRadix fixed epsilon N a : ℝ) ^ grid.lowerHeight a ∧
          (localBaseRadix fixed epsilon N a : ℝ) ^ grid.lowerHeight a <
            (localRadix fixed epsilon N : ℝ) * N ^ (10 : ℝ)) →
        N ^ (5 : ℝ) ≤ (grid.targetModulus : ℝ) →
        (grid.targetModulus : ℝ) < (localRadix fixed epsilon N : ℝ) * N ^ (5 : ℝ) →
        (localRadix fixed epsilon N : ℝ) ≤ N ^ epsilon →
        N ^ (epsilon / 2) ≤ (localRadix fixed epsilon N : ℝ) →
        (∀ a, 2 ≤ localBaseRadix fixed epsilon N a) →
        (∀ a, (localUpperHeight fixed epsilon N a : ℝ) ≤ 4 * windowLen / epsilon + 2) →
      ∀ (mFixed : ℕ), 1 ≤ mFixed → (mFixed : ℝ) ≤ N ^ (1 / 10 : ℝ) →
      ∀ (mConst : Fin shape.groups → ℕ),
      ∀ (M W : ℕ), 1 ≤ W → N ^ (100 : ℝ) ≤ (W : ℝ) →
        (((Finset.Ico M (M + W)).filter (fun v =>
          rationalAffineBadParam star windowLen hwin grid A B mFixed mConst v)).card : ℝ) / (W : ℝ) ≤
          ((localRadix fixed epsilon N : ℝ))⁻¹ := by
  intro fixed
  let bases : DistinctBases := ⟨shape.baseCount, shape.baseCount_pos, shape.base,
    shape.base_ge_two, by
      intro a b heq; by_contra hne
      exact hindep a b hne ⟨1, 1, by omega, by omega, by simp [heq]⟩⟩
  let Λ₀ : ℝ := baseSeparationGap bases
  have hΛ₀_pos : 0 < Λ₀ := baseSeparationGap_pos hindep
  have hAR : (0 : ℝ) < A := by exact_mod_cast hA
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  let Hmax : ℝ := 4 * windowLen / epsilon + 2
  have hHmax_pos : 0 < Hmax := by dsimp [Hmax]; positivity
  let Ch : ℝ := 2 * (shape.baseCount : ℝ) * Hmax + 20
  let Ctot : ℝ := 120 * Ch + 250
  have hCtot_pos : 0 < Ctot := by dsimp [Ctot, Ch]; positivity
  have hN_thr : ∀ᶠ N : ℝ in atTop,
      (16 : ℝ) ≤ N ∧
      (B : ℝ) / (A : ℝ) ≤ N ^ (1 / 20 : ℝ) ∧
      (A : ℝ) / (B : ℝ) ≤ N ^ (1 / 10 : ℝ) ∧
      2 * (A : ℝ) ≤ N ^ (1 / 2 : ℝ) ∧
      (B : ℝ) ≤ N ^ (1 / 2 : ℝ) ∧
      Ctot ≤ N ^ (9 * (epsilon / 2)) ∧
      (16 : ℝ) ≤ N ^ (1 / 4 : ℝ) := by
    have hr (p : ℝ) (hp : 0 < p) (c : ℝ) : ∀ᶠ N : ℝ in atTop, c ≤ N ^ p :=
      (tendsto_rpow_atTop hp).eventually (eventually_ge_atTop c)
    filter_upwards [eventually_ge_atTop (16 : ℝ),
      hr (1 / 20) (by norm_num) ((B : ℝ) / (A : ℝ)),
      hr (1 / 10) (by norm_num) ((A : ℝ) / (B : ℝ)),
      hr (1 / 2) (by norm_num) (2 * (A : ℝ)),
      hr (1 / 2) (by norm_num) (B : ℝ),
      hr (9 * (epsilon / 2)) (by positivity) Ctot,
      hr (1 / 4) (by norm_num) 16] with N h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  filter_upwards [hN_thr] with N ⟨hN16, hBA, hAB, h2A, hB_le, hCtot_N, h16_N⟩
  intro grid hlow hTlb hTub hQub hQlb hQa2 hup_le mFixed hmF1 hmFub mConst M W hW1 hWlb
  set Q : ℕ := localRadix fixed epsilon N
  set ref := fixed.reference
  have hNpos : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hlogN_pos : 0 < Real.log N := Real.log_pos (by linarith)
  have hQref : localBaseRadix fixed epsilon N star = Q :=
    Drawing.localBaseRadix_reference fixed epsilon N
  have hQ2 : 2 ≤ Q := by rw [← hQref]; exact hQa2 star
  have hQR : (2 : ℝ) ≤ Q := by exact_mod_cast hQ2
  have hQpos : (0 : ℝ) < Q := by linarith
  have hQ_pow_le (t : ℝ) (ht : 0 ≤ t) : (Q : ℝ) ^ t ≤ N ^ (t * epsilon) := by
    calc (Q : ℝ) ^ t ≤ (N ^ epsilon) ^ t := Real.rpow_le_rpow hQpos.le hQub ht
      _ = N ^ (t * epsilon) := by rw [← Real.rpow_mul hNpos.le, mul_comm]
  have hQ_pow_nat_le (k : ℕ) : (Q : ℝ) ^ k ≤ N ^ ((k : ℝ) * epsilon) := by
    rw [← Real.rpow_natCast]; exact hQ_pow_le k (Nat.cast_nonneg k)
  have hQ100_le : (Q : ℝ) ^ 100 ≤ N ^ (1 / 2 : ℝ) :=
    (hQ_pow_nat_le 100).trans (Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith))
  have hQ50_le : (Q : ℝ) ^ 50 ≤ N ^ (1 / 4 : ℝ) :=
    (hQ_pow_nat_le 50).trans (Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith))
  have hQ30_le : (Q : ℝ) ^ 30 ≤ N ^ (3 / 20 : ℝ) :=
    (hQ_pow_nat_le 30).trans (Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith))
  have hQ9_le : (Q : ℝ) ^ 9 ≤ N ^ (9 / 200 : ℝ) :=
    (hQ_pow_nat_le 9).trans (Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith))
  have hQ8_le : (Q : ℝ) ^ 8 ≤ N ^ (1 / 25 : ℝ) :=
    (hQ_pow_nat_le 8).trans (Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith))
  have hQ1_le : (Q : ℝ) ≤ N ^ (1 / 200 : ℝ) :=
    hQub.trans (Real.rpow_le_rpow_of_exponent_le hN1 heps200)
  have hTpos : (0 : ℝ) < grid.targetModulus := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos 5) hTlb
  have hT_ub' : (grid.targetModulus : ℝ) ≤ N ^ (6 : ℝ) := by
    calc (grid.targetModulus : ℝ) ≤ (Q : ℝ) * N ^ (5 : ℝ) := hTub.le
      _ ≤ N ^ (1 : ℝ) * N ^ (5 : ℝ) := by
          gcongr; exact hQ1_le.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 / 200 : ℝ) ≤ 1))
      _ = N ^ (6 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
  have ha0_lb : N ^ (-(1 / 20 : ℝ)) ≤ (A : ℝ) / (B : ℝ) * (mFixed : ℝ) := by
    have hm1 : (1 : ℝ) ≤ mFixed := by exact_mod_cast hmF1
    have h1 : N ^ (-(1 / 20 : ℝ)) ≤ (A : ℝ) / (B : ℝ) := by
      rw [Real.rpow_neg hNpos.le]
      have := inv_anti₀ (div_pos hBR hAR) hBA
      simpa [inv_div] using this
    exact h1.trans (le_mul_of_one_le_right (by positivity) hm1)
  have ha0_ub : (A : ℝ) / (B : ℝ) * (mFixed : ℝ) ≤ N ^ (1 / 5 : ℝ) := by
    calc (A : ℝ) / (B : ℝ) * (mFixed : ℝ)
        ≤ N ^ (1 / 10 : ℝ) * N ^ (1 / 10 : ℝ) := by gcongr
      _ = N ^ (1 / 5 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
  have hδ_le_half (e : ℕ) (he : 1 ≤ e) : ((Q : ℝ) ^ e)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; apply inv_anti₀ (by norm_num)
    exact hQR.trans (le_self_pow₀ (by linarith) (by omega))
  -- affine proportion bound when N^(-eLo) ≤ |u| ≤ N^(-eHi)
  let a0 : ℝ := (A : ℝ) / (B : ℝ) * (mFixed : ℝ)
  let slope (g : Fin shape.groups) (v : ℕ) : ℝ :=
    (A : ℝ) / (B : ℝ) * (if g = ref.1 then (mFixed * v : ℝ) else (mConst g : ℝ))
  let S := Finset.Ico M (M + W)
  -- bounds for upper tests
  let upSet := S.filter fun v =>
    ∃ (g : Fin shape.groups) (a : Fin shape.baseCount) (h : ℕ),
      grid.lowerHeight a < h ∧ h ≤ localUpperHeight fixed epsilon N a ∧
      ∃ (k l : ℤ), |(k : ℝ)| ≤ (Q : ℝ) ^ 30 ∧ 1 ≤ |(l : ℝ)| ∧ |(l : ℝ)| ≤ (Q : ℝ) ^ 30 ∧
        circleNorm ((k : ℝ) * slope g v / (localBaseRadix fixed epsilon N a : ℝ) ^ h +
          (l : ℝ) * slope ref.1 v / (grid.targetModulus : ℝ)) < ((Q : ℝ) ^ 100)⁻¹
  let nearSet := S.filter fun v =>
    ∃ (h : ℕ), 1 ≤ h ∧ h ≤ grid.lowerHeight star ∧
      |(h : ℤ) - (grid.retainedHeight : ℤ)| ≤ 8 ∧
      ∃ (k : ℤ), 1 ≤ |(k : ℝ)| ∧ |(k : ℝ)| ≤ (Q : ℝ) ^ 30 ∧
        circleNorm ((k : ℝ) * slope ref.1 v /
          (localBaseRadix fixed epsilon N star : ℝ) ^ h) < ((Q : ℝ) ^ 40)⁻¹
  let mixSet := S.filter fun v =>
    ∃ (g : Fin shape.groups) (a : Fin shape.baseCount) (h : ℕ),
      1 ≤ h ∧ h ≤ grid.lowerHeight a ∧
      ¬ (g = ref.1 ∧ a = star ∧ |(h : ℤ) - (grid.retainedHeight : ℤ)| ≤ 8) ∧
      ∃ (k l : ℤ), 1 ≤ |(k : ℝ)| ∧ |(k : ℝ)| ≤ (Q : ℝ) ^ 8 ∧
        1 ≤ |(l : ℝ)| ∧ |(l : ℝ)| ≤ (Q : ℝ) ^ 8 ∧
        circleNorm ((k : ℝ) * slope g v / (localBaseRadix fixed epsilon N a : ℝ) ^ h +
          (l : ℝ) * slope ref.1 v / (grid.targetModulus : ℝ)) < ((Q : ℝ) ^ 50)⁻¹
  have hQ_grp : (Fintype.card (Fin shape.groups) : ℝ) ≤ 2 := by
    rw [Fintype.card_fin]; rcases shape.groups_one_or_two with h | h <;> norm_num [h]
  have hup_prop := rationalAffine_up_prop star windowLen hwin hepsilon heps200 hA hB
    hN16 hBA hAB h2A hB_le h16_N grid hlow hTlb hTub hQub hQlb hQa2 hup_le
    mFixed hmF1 hmFub mConst M W hW1 hWlb
  have hnear_prop := rationalAffine_near_prop star windowLen hwin hepsilon heps200 hA hB
    hN16 hBA hAB h2A hB_le h16_N grid hlow hTlb hTub hQub hQlb hQa2 hup_le
    mFixed hmF1 hmFub mConst M W hW1 hWlb
  have hmix_prop := rationalAffine_mix_prop star windowLen hwin hepsilon heps200 hA hB
    hN16 hBA hAB h2A hB_le h16_N grid hlow hTlb hTub hQub hQlb hQa2 hup_le
    mFixed hmF1 hmFub mConst M W hW1 hWlb hindep hepsSep
  -- Combine all three sets
  have hunion : S.filter (fun v =>
      rationalAffineBadParam star windowLen hwin grid A B mFixed mConst v) ⊆
      upSet ∪ nearSet ∪ mixSet := by
    intro v hv
    obtain ⟨hvS, hbad⟩ := Finset.mem_filter.mp hv
    simp only [Finset.mem_union]
    rcases hbad with h1 | h2 | h3
    · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hvS, h1⟩))
    · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hvS, h2⟩))
    · exact Or.inr (Finset.mem_filter.mpr ⟨hvS, h3⟩)
  have hcard_u : ((S.filter (fun v =>
      rationalAffineBadParam star windowLen hwin grid A B mFixed mConst v)).card : ℝ) ≤
      (upSet.card : ℝ) + (nearSet.card : ℝ) + (mixSet.card : ℝ) := by
    have h1 := (Finset.card_le_card hunion).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le upSet nearSet
    exact_mod_cast (by omega : _ ≤ upSet.card + nearSet.card + mixSet.card)
  have hQ9_ge : Ctot ≤ (Q : ℝ) ^ 9 := by
    calc Ctot ≤ N ^ (9 * (epsilon / 2)) := hCtot_N
      _ = (N ^ (epsilon / 2)) ^ (9 : ℕ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; push_cast; ring
      _ ≤ (Q : ℝ) ^ 9 := pow_le_pow_left₀ (by positivity) hQlb 9
  have hq40 : (Q : ℝ) ^ (-40 : ℝ) ≤ (Q : ℝ) ^ (-10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hq34 : (Q : ℝ) ^ (-34 : ℝ) ≤ (Q : ℝ) ^ (-10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  calc ((S.filter (fun v =>
        rationalAffineBadParam star windowLen hwin grid A B mFixed mConst v)).card : ℝ) / (W : ℝ)
      ≤ (upSet.card : ℝ) / (W : ℝ) + (nearSet.card : ℝ) / (W : ℝ) + (mixSet.card : ℝ) / (W : ℝ) := by
        rw [← add_div, ← add_div]; exact div_le_div_of_nonneg_right hcard_u (by positivity)
    _ ≤ 36 * Ch * (Q : ℝ) ^ (-40 : ℝ) + 204 * (Q : ℝ) ^ (-10 : ℝ) + 72 * Ch * (Q : ℝ) ^ (-34 : ℝ) :=
        add_le_add (add_le_add hup_prop hnear_prop) hmix_prop
    _ ≤ Ctot * (Q : ℝ) ^ (-10 : ℝ) := by
        have hCh_nn : 0 ≤ Ch := by dsimp [Ch]; positivity
        dsimp [Ctot]; nlinarith [Real.rpow_pos_of_pos hQpos (-10 : ℝ)]
    _ ≤ (Q : ℝ) ^ 9 * (Q : ℝ) ^ (-10 : ℝ) := mul_le_mul_of_nonneg_right hQ9_ge (by positivity)
    _ = ((Q : ℝ))⁻¹ := by
        rw [← Real.rpow_natCast (Q : ℝ) 9, ← Real.rpow_add hQpos]; norm_num
        exact Real.rpow_neg_one (Q : ℝ)

end

end GelfondSarnak.Transfer
