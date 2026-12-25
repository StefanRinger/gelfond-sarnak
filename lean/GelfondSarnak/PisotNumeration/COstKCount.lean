import GelfondSarnak.PisotNumeration.COstKMeas
import GelfondSarnak.PisotNumeration.COstKInt

/-!
# Marked Ostrowski cube: fiber counting

Paper, Appendix `pisot.tex`, proof of Lemma `c:ostrowski-cube`, the large-deviation step:
"Conditioned on the words below a block, a block event has probability at most `8(A+1)` times
its Haar probability." A level-`N` cell `u` splits into its prefix `P_m(u)` (the word on
`[0, m)`) and its upper part `u - P_m(u)` (the word on `[m, N)`); every upper part has at least
`q_{m-1}` prefixes.

* `costk_upper_card`: `#(upper parts) · q_{m-1} ≤ #𝒰` for `𝒰` closed under prefix change;
* `costk_cond_le`: `|E ∩ B| ≤ 8(A+1) |E| |B|` for `E` determined below `m` and `B` a block event;
* `costk_room_fail_card`: few cells have their prefix within `S` of an end of its range.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset MeasureTheory

variable {a : ℕ → ℕ} {A : ℕ}

lemma costk_lowerCount_congr {m v v' : ℕ} (h : digit a m v = digit a m v') :
    lowerCount a m v = lowerCount a m v' := by
  unfold lowerCount; rw [h]

lemma costk_qPrev_le_R (hb : Bounded a A) (m v : ℕ) : qPrev a m ≤ lowerCount a m v := by
  unfold lowerCount; split_ifs
  · exact le_rfl
  · exact cost_qPrev_le hb m

lemma costk_q_le_qPrev (hb : Bounded a A) {m : ℕ} (hm : 1 ≤ m) :
    q a m ≤ (A + 1) * qPrev a m := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simpa [qPrev] using cost_q_succ_le hb m'

lemma costk_qPrev_pos (hb : Bounded a A) {m : ℕ} (hm : 1 ≤ m) : 1 ≤ qPrev a m := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simpa [qPrev] using cost_q_pos hb m'

/-- Two level-`N` cells with the same digits from `m` on have the same upper part. -/
lemma costk_upper_eq (hb : Bounded a A) {m N u u' : ℕ} (hu : u < q a N) (hu' : u' < q a N)
    (h : ∀ j, m ≤ j → digit a j u = digit a j u') :
    u - prefixVal a m u = u' - prefixVal a m u' := by
  have h1 : u - prefixVal a m u < q a N := lt_of_le_of_lt (Nat.sub_le _ _) hu
  have h2 : u' - prefixVal a m u' < q a N := lt_of_le_of_lt (Nat.sub_le _ _) hu'
  rw [← cost_value_digit hb h1, ← cost_value_digit hb h2]
  refine cost_value_congr N fun j _ => ?_
  rw [costk_digit_high hb, costk_digit_high hb]
  split_ifs with hj
  · rfl
  · exact h j (by omega)

/-- Sets of level-`N` cells determined by the digits from `m` on. -/
def CostkClosed (a : ℕ → ℕ) (m N : ℕ) (𝒰 : Finset ℕ) : Prop :=
  𝒰 ⊆ range (q a N) ∧ ∀ u ∈ 𝒰, ∀ u', u' < q a N → (∀ j, m ≤ j → digit a j u' = digit a j u) →
    u' ∈ 𝒰

lemma costk_closed_range (m N : ℕ) : CostkClosed a m N (range (q a N)) :=
  ⟨subset_rfl, fun _ _ _ hu' _ => mem_range.mpr hu'⟩

/-- Paper: c:ostrowski-cube. Every upper part has at least `q_{m-1}` prefixes. -/
lemma costk_upper_card (hb : Bounded a A) {m N : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) {𝒰 : Finset ℕ}
    (h𝒰 : CostkClosed a m N 𝒰) :
    (𝒰.image fun u => u - prefixVal a m u).card * qPrev a m ≤ 𝒰.card := by
  rw [← card_range (qPrev a m), ← card_product]
  refine card_le_card_of_injOn (fun p => p.1 + p.2) ?_ ?_
  · intro p hp
    simp only [coe_product, Set.mem_prod, mem_coe, mem_image, mem_range] at hp
    obtain ⟨⟨u, hu, hpu⟩, hL⟩ := hp
    have huN := mem_range.mp (h𝒰.1 hu)
    have hR := lt_of_lt_of_le hL (costk_qPrev_le_R hb m u)
    obtain ⟨h1, h2⟩ := costk_fiber hb hm hmN huN hR
    simp only [mem_coe]
    rw [← hpu]
    refine h𝒰.2 u hu _ h1 fun j hj => ?_
    rw [h2 j, ite_eq_right (by omega)]
  · intro p hp p' hp' he
    simp only [coe_product, Set.mem_prod, mem_coe, mem_image, mem_range] at hp hp'
    obtain ⟨⟨u, hu, hpu⟩, hL⟩ := hp
    obtain ⟨⟨u', hu', hpu'⟩, hL'⟩ := hp'
    have huN := mem_range.mp (h𝒰.1 hu)
    have huN' := mem_range.mp (h𝒰.1 hu')
    have e1 := costk_fiber_prefix hb hm hmN huN (lt_of_lt_of_le hL (costk_qPrev_le_R hb m u))
    have e2 := costk_fiber_prefix hb hm hmN huN' (lt_of_lt_of_le hL' (costk_qPrev_le_R hb m u'))
    simp only at he
    rw [← hpu, ← hpu'] at he
    have hL2 : p.2 = p'.2 := by rw [← e1, ← e2, he]
    have hV : p.1 = p'.1 := by rw [← hpu, ← hpu']; omega
    exact Prod.ext hV hL2

/-- Paper: c:ostrowski-cube. Counting form of the conditioning bound. -/
lemma costk_cond_card (hb : Bounded a A) {m N : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) {𝒰 : Finset ℕ}
    (h𝒰 : CostkClosed a m N 𝒰) (ℰ : Finset ℕ) :
    (𝒰.filter fun u => prefixVal a m u ∈ ℰ).card * qPrev a m ≤ ℰ.card * 𝒰.card := by
  have h1 : (𝒰.filter fun u => prefixVal a m u ∈ ℰ).card ≤
      ℰ.card * (𝒰.image fun u => u - prefixVal a m u).card := by
    rw [← card_product]
    refine card_le_card_of_injOn (fun u => (prefixVal a m u, u - prefixVal a m u)) ?_ ?_
    · intro u hu
      simp only [coe_filter, Set.mem_ofPred_eq] at hu
      simp only [coe_product, Set.mem_prod, mem_coe, mem_image]
      exact ⟨hu.2, u, hu.1, rfl⟩
    · intro u _ u' _ he
      simp only [Prod.mk.injEq] at he
      have := costk_prefix_le hb m u
      have := costk_prefix_le hb m u'
      omega
  calc (𝒰.filter fun u => prefixVal a m u ∈ ℰ).card * qPrev a m
      ≤ ℰ.card * (𝒰.image fun u => u - prefixVal a m u).card * qPrev a m :=
        Nat.mul_le_mul_right _ h1
    _ = ℰ.card * ((𝒰.image fun u => u - prefixVal a m u).card * qPrev a m) := by ring
    _ ≤ ℰ.card * 𝒰.card := Nat.mul_le_mul_left _ (costk_upper_card hb hm hmN h𝒰)

/-- Paper: c:ostrowski-cube. Few level-`N` cells have their prefix value within `S` of either
end of its range `[0, R_m)`. -/
lemma costk_room_fail_card (hb : Bounded a A) {m N : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) (S : ℕ) :
    ((range (q a N)).filter fun u => prefixVal a m u < S ∨
        lowerCount a m u < prefixVal a m u + S).card * qPrev a m ≤ 2 * S * q a N := by
  set 𝒱 := (range (q a N)).image fun u => u - prefixVal a m u
  have hV := costk_upper_card hb hm hmN (costk_closed_range (a := a) m N)
  rw [card_range] at hV
  have hdm : ∀ u, digit a m (u - prefixVal a m u) = digit a m u := fun u => by
    rw [costk_digit_high hb, ite_eq_right (by omega)]
  have h1 : ((range (q a N)).filter fun u => prefixVal a m u < S).card ≤ 𝒱.card * S := by
    rw [← card_range S, ← card_product]
    refine card_le_card_of_injOn (fun u => (u - prefixVal a m u, prefixVal a m u)) ?_ ?_
    · intro u hu
      simp only [coe_filter, Set.mem_ofPred_eq, mem_range, card_range] at hu
      simp only [coe_product, Set.mem_prod, mem_coe, mem_image, mem_range, 𝒱]
      exact ⟨⟨u, hu.1, rfl⟩, hu.2⟩
    · intro u _ u' _ he
      simp only [Prod.mk.injEq] at he
      have := costk_prefix_le hb m u
      have := costk_prefix_le hb m u'
      omega
  have h2 : ((range (q a N)).filter fun u => lowerCount a m u < prefixVal a m u + S).card ≤
      𝒱.card * S := by
    rw [← card_range S, ← card_product]
    refine card_le_card_of_injOn
      (fun u => (u - prefixVal a m u, lowerCount a m u - 1 - prefixVal a m u)) ?_ ?_
    · intro u hu
      simp only [coe_filter, Set.mem_ofPred_eq, mem_range, card_range] at hu
      simp only [coe_product, Set.mem_prod, mem_coe, mem_image, mem_range, 𝒱]
      have := costk_prefix_lt_R hb hm u
      exact ⟨⟨u, hu.1, rfl⟩, by omega⟩
    · intro u _ u' _ he
      simp only [Prod.mk.injEq] at he
      have hR : lowerCount a m u = lowerCount a m u' := by
        rw [← costk_lowerCount_congr (hdm u), ← costk_lowerCount_congr (hdm u'), he.1]
      have := costk_prefix_le hb m u
      have := costk_prefix_le hb m u'
      have := costk_prefix_lt_R hb hm u
      have := costk_prefix_lt_R hb hm u'
      omega
  calc ((range (q a N)).filter fun u => prefixVal a m u < S ∨
        lowerCount a m u < prefixVal a m u + S).card * qPrev a m
      ≤ (𝒱.card * S + 𝒱.card * S) * qPrev a m := by
        refine Nat.mul_le_mul_right _ ?_
        rw [filter_or]
        exact (card_union_le _ _).trans (Nat.add_le_add h1 h2)
    _ = 2 * S * (𝒱.card * qPrev a m) := by ring
    _ ≤ 2 * S * q a N := Nat.mul_le_mul_left _ hV

/-! ### Measures -/

lemma costk_cellIndex_prefix' (hb : Bounded a A) {m N : ℕ} (hmN : m ≤ N) (x : ℝ) :
    cellIndex a m x = prefixVal a m (cellIndex a N x) := by
  have := cost_cellIndex_prefix hb m x (N - m)
  rwa [show m + (N - m) = N by omega] at this

/-- Paper: c:ostrowski-cube. The conditioning bound `|E ∩ B| ≤ 8(A+1) |E| |B|` for `E`
determined by the digits below `m` and `B` determined by the digits on `[m, N)`. -/
theorem costk_cond_le (hb : Bounded a A) {m N : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) {𝒰 : Finset ℕ}
    (h𝒰 : CostkClosed a m N 𝒰) (ℰ : Finset ℕ) (hℰ : ℰ ⊆ range (q a m)) :
    volume {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ cellIndex a m x ∈ ℰ ∧ cellIndex a N x ∈ 𝒰} ≤
      ENNReal.ofReal (8 * (A + 1)) * volume {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ cellIndex a m x ∈ ℰ} *
        volume {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ cellIndex a N x ∈ 𝒰} := by
  set 𝒰ℰ := 𝒰.filter fun u => prefixVal a m u ∈ ℰ
  have hset : {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ cellIndex a m x ∈ ℰ ∧ cellIndex a N x ∈ 𝒰} =
      {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ cellIndex a N x ∈ 𝒰ℰ} := by
    ext x
    simp only [Set.mem_ofPred_eq, 𝒰ℰ, mem_filter, costk_cellIndex_prefix' hb hmN x]
    tauto
  have hf1 : 𝒰ℰ.filter (· < q a N) = 𝒰ℰ :=
    filter_true_of_mem fun u hu => mem_range.mp (h𝒰.1 (mem_filter.mp hu).1)
  have hf2 : 𝒰.filter (· < q a N) = 𝒰 := filter_true_of_mem fun u hu => mem_range.mp (h𝒰.1 hu)
  have hf3 : ℰ.filter (· < q a m) = ℰ := filter_true_of_mem fun u hu => mem_range.mp (hℰ hu)
  have h1 := costk_vol_cells_le hb N 𝒰ℰ
  have h2 := costk_vol_cells_ge hb m ℰ
  have h3 := costk_vol_cells_ge hb N 𝒰
  rw [hf1] at h1; rw [hf3] at h2; rw [hf2] at h3
  rw [hset]
  refine h1.trans ?_
  refine le_trans ?_ (mul_le_mul' (mul_le_mul' le_rfl h2) h3)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hc := costk_cond_card hb hm hmN h𝒰 ℰ
  have hq := costk_q_le_qPrev hb hm
  have hqp := costk_qPrev_pos hb hm
  have hqm := cost_q_pos_real hb m
  have hqN := cost_q_pos_real hb N
  have hc' : ((𝒰ℰ.card : ℝ)) * qPrev a m ≤ ℰ.card * 𝒰.card := by exact_mod_cast hc
  have hq' : (q a m : ℝ) ≤ (A + 1) * qPrev a m := by exact_mod_cast hq
  have hqp' : (1 : ℝ) ≤ qPrev a m := by exact_mod_cast hqp
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  rw [show 8 * ((A : ℝ) + 1) * (1 / (2 * q a m) * ℰ.card) * (1 / (2 * q a N) * 𝒰.card) =
    2 * (A + 1) * (ℰ.card * 𝒰.card) / (q a m * q a N) by field_simp; ring]
  rw [show 2 / (q a N : ℝ) * 𝒰ℰ.card = 2 * 𝒰ℰ.card / q a N by ring]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have key : (𝒰ℰ.card : ℝ) * q a m ≤ (A + 1) * (ℰ.card * 𝒰.card) := by
    have e1 : (𝒰ℰ.card : ℝ) * q a m ≤ 𝒰ℰ.card * ((A + 1) * qPrev a m) :=
      mul_le_mul_of_nonneg_left hq' (Nat.cast_nonneg _)
    nlinarith
  nlinarith

end GelfondSarnak.PisotNumeration.COst
