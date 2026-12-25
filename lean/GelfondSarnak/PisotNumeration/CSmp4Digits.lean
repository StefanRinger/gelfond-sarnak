import GelfondSarnak.PisotNumeration.CSmp4Core
import GelfondSarnak.PisotNumeration.CAperPhase

/-!
# The digit sum splits into the local words

Paper, proof of Proposition `c:arithmetic-sampling`: the positive digit sum
`z_+(v/c) = ∑_{i ≥ 0} e_i(v/c)` splits as

  central block `[0, A_1 W)` + lower windows `[(r−1)W, rW)`, `A_1 < r ≤ H`
  + upper words `[(r−1)W, rW)`, `H < r ≤ J_+` + terminal digits `≥ J_+ W`.

* `csmp4_clocWord_sum`: the digit sum of the word `clocWord x h n`;
* `csmp4_clocWord_drop`: the low half of the word of length `2W` at the cut `h` is the word of
  length `W` at the cut `h − W` (the window read from a coding at `p_{(r+1)W}`);
* `csmp4_sum_blocks`: windows of length `W` tile `[aW, bW)`;
* `csmp4_lower_eq`: the lower factor of `ccharLower ϑ` is `e(ϑ ∑_{i < HW} e_i(v/c))` (all
  discarded windows, the central block and, in the distinguished group, the retained window);
* `csmp4_posDigitSum_split`, `csmp4Term`: the split at two cuts;
* `csmp4_upper_sum`: the upper labels `H + 1 + k ≤ J` are the windows `H < r ≤ J`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem csmp4_list_sum_map_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- The digit sum of the word `e_{h−1} ⋯ e_{h−n}`. -/
theorem csmp4_clocWord_sum (x : ℝ) {h n : ℕ} (hn : n ≤ h) :
    (clocWord β x h n).sum = ∑ i ∈ Ico (h - n) h, digitAt β x i := by
  unfold clocWord
  rw [csmp4_list_sum_map_range, Finset.sum_Ico_eq_sum_range, Nat.sub_sub_self hn,
    ← Finset.sum_range_reflect (fun k => digitAt β x (h - n + k)) n]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  congr 1
  omega

/-- The low half of the word of length `2W` at the cut `h`. -/
theorem csmp4_clocWord_drop (x : ℝ) (h W : ℕ) :
    (clocWord β x h (2 * W)).drop W = clocWord β x (h - W) W := by
  unfold clocWord
  rw [two_mul, List.range_add, List.map_append, List.drop_left' (by simp), List.map_map]
  congr 1
  funext j
  simp only [Function.comp]
  congr 1
  omega

/-- Windows of length `W` tile `[aW, bW)`. -/
theorem csmp4_sum_blocks (f : ℕ → ℕ) (W : ℕ) {a b : ℕ} (hab : a ≤ b) :
    ∑ r ∈ Ioc a b, ∑ i ∈ Ico (r * W - W) (r * W), f i = ∑ i ∈ Ico (a * W) (b * W), f i := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ioc_succ_top hab, ih]
    have h1 : (b + 1) * W - W = b * W := by rw [add_mul, one_mul, Nat.add_sub_cancel]
    rw [h1, Finset.sum_Ico_consecutive _ (Nat.mul_le_mul_right W hab)
      (Nat.mul_le_mul_right W (Nat.le_succ b))]

/-- The digit sum of the lower windows, the central block and the retained window. -/
theorem csmp4_lower_digits {ng : ℕ} (g₀ i : Fin ng) (ε N : ℝ) (x : ℝ)
    (hA : csampA1 β ≤ csampH β ε N) (hW0 : 0 < csampW β ε N)
    (hr₀ : ∃ r₀, csampA1 β < r₀ ∧ r₀ ≤ csampH β ε N ∧
      r₀ * csampW β ε N = csampK β ε N + csampW β ε N) :
    (∑ r ∈ clocDiscSet β g₀ ε N i,
        (clocWord β x (r * csampW β ε N) (csampW β ε N)).sum) +
      (clocWord β x (csampA1 β * csampW β ε N) (csampA1 β * csampW β ε N)).sum +
      (if i = g₀ then (clocWord β x (csampK β ε N + csampW β ε N) (csampW β ε N)).sum else 0) =
    ∑ j ∈ range (csampH β ε N * csampW β ε N), digitAt β x j := by
  classical
  set W := csampW β ε N with hW
  set H := csampH β ε N with hH
  set A := csampA1 β with hAd
  obtain ⟨r₀, hr1, hr2, hr3⟩ := hr₀
  have hwin : ∀ r, 1 ≤ r →
      (clocWord β x (r * W) W).sum = ∑ j ∈ Ico (r * W - W) (r * W), digitAt β x j :=
    fun r hr => csmp4_clocWord_sum x (by nlinarith)
  have hfull : ∑ r ∈ Ioc A H, (clocWord β x (r * W) W).sum =
      ∑ j ∈ Ico (A * W) (H * W), digitAt β x j := by
    rw [Finset.sum_congr rfl fun r hr => hwin r (by rw [Finset.mem_Ioc] at hr; omega)]
    exact csmp4_sum_blocks _ W hA
  have hcent : (clocWord β x (A * W) (A * W)).sum = ∑ j ∈ range (A * W), digitAt β x j := by
    rw [csmp4_clocWord_sum x le_rfl, Nat.sub_self, Finset.range_eq_Ico]
  have hsplit : ∑ j ∈ range (H * W), digitAt β x j =
      ∑ j ∈ range (A * W), digitAt β x j + ∑ j ∈ Ico (A * W) (H * W), digitAt β x j :=
    (Finset.sum_range_add_sum_Ico _ (Nat.mul_le_mul_right W hA)).symm
  by_cases hi : i = g₀
  · have hset : clocDiscSet β g₀ ε N i = (Ioc A H).erase r₀ := by
      ext r
      simp only [clocDiscSet, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_erase, hi,
        true_and]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun h => h2 (h ▸ hr3), h1⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h2, fun h => h1 ?_⟩
        exact Nat.eq_of_mul_eq_mul_right hW0 (h.trans hr3.symm)
    rw [hset, if_pos hi, ← hr3]
    have hmem : r₀ ∈ Ioc A H := Finset.mem_Ioc.mpr ⟨hr1, hr2⟩
    rw [add_right_comm, Finset.sum_erase_add _ _ hmem, hfull, hcent, hsplit]
    ring
  · have hset : clocDiscSet β g₀ ε N i = Ioc A H := by
      ext r
      simp only [clocDiscSet, Finset.mem_filter, hi, false_and, not_false_eq_true, and_true]
      exact Iff.rfl
    rw [hset, if_neg hi, add_zero, hfull, hcent, hsplit]
    ring

/-- Paper: c:arithmetic-sampling. The lower factor of the copy with frequency `ϑ` is the
digit character `e(ϑ ∑_{i < HW} e_i(v/c))` of all digits below the place `HW`, provided the
retained window `[K, K+W)` is one of the lower windows. -/
theorem csmp4_lower_eq (c : Fld β) (sh : CSampLocalShape β) (ε N ϑ : ℝ) (i : Fin sh.ng)
    (v : ℝ) (hA : csampA1 β ≤ csampH β ε N) (hW0 : 0 < csampW β ε N)
    (hr₀ : ∃ r₀, csampA1 β < r₀ ∧ r₀ ≤ csampH β ε N ∧
      r₀ * csampW β ε N = csampK β ε N + csampW β ε N) :
    ccharLowerValue c sh ε N ϑ i v =
      e (ϑ * ((∑ j ∈ range (csampH β ε N * csampW β ε N), digitAt β (v / (c : ℝ)) j : ℕ) : ℝ)) := by
  classical
  have hd := csmp4_lower_digits sh.g₀ i ε N (v / (c : ℝ)) hA hW0 hr₀
  unfold ccharLowerValue clocLowerValue ccharLower
  simp only [Nat.cast_zero, add_zero, eR_eq_e]
  rw [← hd]
  push_cast
  rw [mul_add, mul_add, e_add, e_add, Finset.mul_sum, e_sum]
  congr 1
  split_ifs with h
  · rfl
  · simp

/-! ### The split of the positive digit sum -/

/-- The terminal digit sum `∑_{h ≤ i < top} e_i(x)` of the places `≥ h`. -/
def csmp4Term (β x : ℝ) (h : ℕ) : ℕ := ∑ i ∈ Ico h (topPlace β x), digitAt β x i

theorem csmp4_sum_range_top (hβ : 1 < β) (x : ℝ) (M : ℕ) :
    ∑ i ∈ range (topPlace β x), digitAt β x i =
      ∑ i ∈ range M, digitAt β x i + csmp4Term β x M := by
  unfold csmp4Term
  rcases le_or_gt M (topPlace β x) with hM | hM
  · exact (Finset.sum_range_add_sum_Ico _ hM).symm
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, add_zero,
      ← Finset.sum_range_add_sum_Ico _ hM.le, Finset.sum_eq_zero (s := Ico _ _), add_zero]
    intro i hi
    rw [Finset.mem_Ico] at hi
    exact digitAt_eq_zero hβ hi.1

/-- Paper: c:arithmetic-sampling. `z_+(x) = ∑_{i < h₁} e_i + ∑_{h₁ ≤ i < h₂} e_i +
(terminal digits ≥ h₂)`. -/
theorem csmp4_posDigitSum_split (hβ : 1 < β) (x : ℝ) {h₁ h₂ : ℕ} (h12 : h₁ ≤ h₂) :
    posDigitSum β x = ∑ i ∈ range h₁, digitAt β x i + ∑ i ∈ Ico h₁ h₂, digitAt β x i +
      csmp4Term β x h₂ := by
  unfold posDigitSum
  rw [csmp4_sum_range_top hβ x h₂, ← Finset.sum_range_add_sum_Ico _ h12]

/-- The upper labels `H + 1 + k ≤ J`, `k < n`, are the windows `H < r ≤ J` (if `J ≤ H + n`). -/
theorem csmp4_upper_sum (s : ℕ → ℝ) (H J n : ℕ) (hJ : J ≤ H + n) :
    ∑ k : Fin n, (if H + 1 + (k : ℕ) ≤ J then s (H + 1 + k) else 0) = ∑ r ∈ Ioc H J, s r := by
  classical
  rw [Fin.sum_univ_eq_sum_range (fun k => if H + 1 + k ≤ J then s (H + 1 + k) else 0) n,
    ← Finset.sum_filter]
  rcases le_or_gt J H with hJH | hJH
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_filter] at hk
    omega
  · have hf : (range n).filter (fun k => H + 1 + k ≤ J) = range (J - H) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hf]
    have hI : Ioc H J = Ico (H + 1) (H + 1 + (J - H)) := by
      ext r
      simp only [Finset.mem_Ioc, Finset.mem_Ico]
      omega
    rw [hI, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

/-- The window digit sums of `[(r−1)W, rW)`, `H < r ≤ J`, tile `[HW, JW)`. -/
theorem csmp4_upper_blocks (x : ℝ) (W : ℕ) {H J : ℕ} (hHJ : H ≤ J) :
    ∑ r ∈ Ioc H J, ((clocWord β x (r * W) W).sum : ℝ) =
      ((∑ i ∈ Ico (H * W) (J * W), digitAt β x i : ℕ) : ℝ) := by
  rw [← csmp4_sum_blocks _ W hHJ, Nat.cast_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mem_Ioc] at hr
  rw [csmp4_clocWord_sum x (by nlinarith)]

end GelfondSarnak.PisotNumeration
