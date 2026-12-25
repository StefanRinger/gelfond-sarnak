import GelfondSarnak.PisotNumeration.CQLocDefs
import GelfondSarnak.PisotNumeration.CQuadRem
import GelfondSarnak.PisotNumeration.CSmp4Digits

/-!
# Paired quadratic words: the digits of the paired lower words

Paper, proof of Proposition `c:quadratic-sampling`: "pair every window `[h − W, h)` with its
mirror `[1 − h, 1 − h + W)`". With the two-sided greedy remainders `cqRem β x l` and digits
`cqDig β x l`, `l ∈ ℤ` (`CQuadRem.lean`):

* `cqloc_cqRem_shift`, `cqloc_cqDig_shift`: `r_{l+m}(xβ^m) = r_l(x)`, `e_{l+m}(xβ^m) = e_l(x)`;
* `cqloc_digitAt_shift_ge`, `cqloc_digitAt_shift_lt`: `e_h(xβ^m) = e_{h−m}(x)` for `h ≥ m` and
  `e_h(xβ^m) = e_{−(m−h)}(x) = ccharNegDigit β x (m − 1 − h)` for `h < m`;
* `cqloc_mirWord_sum`: the mirror word `[1 − rW, 1 − rW + W)` has digit sum
  `∑_{(r−1)W − 1 ≤ j < rW − 1} ccharNegDigit β v j` (the places `−(j + 1)`);
* `cqloc_mirWords_sum`: the mirror words of `a < r ≤ b` tile the places `−(j+1)`,
  `aW − 1 ≤ j < bW − 1`;
* `cqloc_centWord_sum`: the central word on `[1 − A_1W, A_1W)`;
* `cqloc_lower_eq`: the paired lower factor of `cqlocLower ϑ` is
  `e(ϑ (∑_{0 ≤ i < HW} e_i(v) + ∑_{0 ≤ j < HW − 1} e_{−(j+1)}(v)))`, i.e. the digit character of
  all places `1 − HW ≤ i < HW`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset

variable {β : ℝ}

/-! ### Shifts of the two-sided expansion -/

/-- `r_{l+m}(xβ^m) = r_l(x)`. -/
theorem cqloc_cqRem_shift (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) (m : ℕ) (l : ℤ) :
    cqRem β (x * β ^ m) (l + m) = cqRem β x l := by
  have hb : 0 < β := by linarith
  have hxm : 0 ≤ x * β ^ m := mul_nonneg hx (pow_pos hb _).le
  set N : ℕ := max l.toNat (max (topPlace β x) (topPlace β (x * β ^ m))) with hN
  have hN1 : topPlace β x ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have hN2 : topPlace β (x * β ^ m) ≤ N + m :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (Nat.le_add_right _ _)
  have hlN : l ≤ (N : ℤ) := by
    have : l.toNat ≤ N := le_max_left _ _
    omega
  set k : ℕ := ((N : ℤ) - l).toNat with hk
  have hk' : l = (N : ℤ) - k := by omega
  have h1 := cqRem_iter hβ hx N hN1 k
  have h2 := cqRem_iter hβ hxm (N + m) hN2 k
  rw [← hk'] at h1
  have e : ((N + m : ℕ) : ℤ) - k = l + m := by push_cast; omega
  rw [e] at h2
  rw [h1, h2]
  congr 1
  rw [pow_add]
  field_simp

/-- `e_{l+m}(xβ^m) = e_l(x)`. -/
theorem cqloc_cqDig_shift (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) (m : ℕ) (l : ℤ) :
    cqDig β (x * β ^ m) (l + m) = cqDig β x l := by
  unfold cqDig
  rw [show l + (m : ℤ) + 1 = (l + 1) + m by ring, cqloc_cqRem_shift hβ hx]

/-- `e_h(xβ^m) = e_{h−m}(x)` for `h ≥ m`. -/
theorem cqloc_digitAt_shift_ge (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) {m h : ℕ} (hmh : m ≤ h) :
    digitAt β (x * β ^ m) h = digitAt β x (h - m) := by
  have hb : 0 < β := by linarith
  rw [← cqDig_eq_digitAt hβ (mul_nonneg hx (pow_pos hb _).le),
    ← cqDig_eq_digitAt hβ hx]
  have := cqloc_cqDig_shift hβ hx m ((h - m : ℕ) : ℤ)
  rw [show ((h - m : ℕ) : ℤ) + m = (h : ℤ) by omega] at this
  exact this

/-- `e_h(xβ^m) = e_{−(m−h)}(x) = ccharNegDigit β x (m − 1 − h)` for `h < m`. -/
theorem cqloc_digitAt_shift_lt (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) {m h : ℕ} (hmh : h < m) :
    digitAt β (x * β ^ m) h = ccharNegDigit β x (m - 1 - h) := by
  have hb : 0 < β := by linarith
  rw [← cqDig_eq_digitAt hβ (mul_nonneg hx (pow_pos hb _).le), ← cqDig_neg_eq hβ hx]
  have := cqloc_cqDig_shift hβ hx m (-(((m - 1 - h : ℕ) : ℤ) + 1))
  rw [show -(((m - 1 - h : ℕ) : ℤ) + 1) + m = (h : ℤ) by omega] at this
  exact this

/-! ### Word sums -/

variable [Fact (IsIntegral ℤ β)]

/-- The digit sum of the word of `xβ^m` on `[0, n)` for `n ≤ m`: the negative digits of `x` on
`[−m, −m + n)`. -/
theorem cqloc_shiftWord_sum (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) {m n : ℕ} (hnm : n ≤ m) :
    (clocWord β (x * β ^ m) n n).sum = ∑ i ∈ Ico (m - n) m, ccharNegDigit β x i := by
  rw [csmp4_clocWord_sum _ le_rfl, Nat.sub_self]
  rw [Finset.sum_congr rfl fun h hh => cqloc_digitAt_shift_lt hβ hx
    (lt_of_lt_of_le (Finset.mem_Ico.1 hh).2 hnm)]
  rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range, Nat.sub_zero,
    show m - (m - n) = n by omega]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  congr 1
  omega

/-- The mirror word of the window `[rW − W, rW)`: the places `−(j+1)`, `(r−1)W − 1 ≤ j < rW − 1`,
i.e. the places `1 − rW ≤ i < 1 − rW + W`. -/
theorem cqloc_mirWord_sum (hβ : 1 < β) {v : ℝ} (hv : 0 ≤ v) {r W : ℕ} (hrW : W + 1 ≤ r * W) :
    (cqlocMirWord β v r W).sum = ∑ j ∈ Ico (r * W - W - 1) (r * W - 1), ccharNegDigit β v j := by
  unfold cqlocMirWord
  rw [cqloc_shiftWord_sum hβ hv (by omega : W ≤ r * W - 1),
    show r * W - 1 - W = r * W - W - 1 by omega]

/-- Mirror windows of length `W` tile the places `−(j+1)`, `aW − 1 ≤ j < bW − 1`. -/
theorem cqloc_mirWords_sum (hβ : 1 < β) {v : ℝ} (hv : 0 ≤ v) {W : ℕ} (hW : 1 ≤ W) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ r ∈ Ioc a b, (cqlocMirWord β v r W).sum =
      ∑ j ∈ Ico (a * W - 1) (b * W - 1), ccharNegDigit β v j := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ioc_succ_top hab, ih]
    have h2 : W + 1 ≤ (b + 1) * W := by nlinarith
    rw [cqloc_mirWord_sum hβ hv h2]
    have h1 : (b + 1) * W - W - 1 = b * W - 1 := by rw [add_mul, one_mul, Nat.add_sub_cancel]
    have hbW : 1 ≤ b * W := by nlinarith
    rw [h1, Finset.sum_Ico_consecutive _ (by
      have := Nat.mul_le_mul_right W hab; omega) (by
      have := Nat.mul_le_mul_right W (Nat.le_succ b); omega)]

/-- The central word on `[1 − A_1W, A_1W)`: the positive digits below `A_1 W` and the places
`−(j+1)`, `j < A_1 W − 1`. -/
theorem cqloc_centWord_sum (hβ : 1 < β) {v : ℝ} (hv : 0 ≤ v) (ε N : ℝ)
    (hAW : 1 ≤ csampA1 β * csampW β ε N) :
    (cqlocCentWord β ε N v).sum =
      (clocWord β v (csampA1 β * csampW β ε N) (csampA1 β * csampW β ε N)).sum +
        ∑ j ∈ range (csampA1 β * csampW β ε N - 1), ccharNegDigit β v j := by
  have hb : 0 < β := by linarith
  set m := csampA1 β * csampW β ε N with hm
  unfold cqlocCentWord
  rw [← hm, csmp4_clocWord_sum _ le_rfl, Nat.sub_self, csmp4_clocWord_sum _ le_rfl,
    Nat.sub_self, ← Finset.range_eq_Ico, ← Finset.range_eq_Ico,
    show 2 * m - 1 = (m - 1) + m by omega,
    ← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right (m - 1) m)]
  have h1 : ∑ i ∈ range (m - 1), digitAt β (v * β ^ (m - 1)) i =
      ∑ i ∈ range (m - 1), ccharNegDigit β v i := by
    have := cqloc_shiftWord_sum hβ hv (le_refl (m - 1))
    rw [csmp4_clocWord_sum _ le_rfl, Nat.sub_self] at this
    rw [Finset.range_eq_Ico]; exact this
  have h2 : ∑ i ∈ Ico (m - 1) (m - 1 + m), digitAt β (v * β ^ (m - 1)) i =
      ∑ i ∈ range m, digitAt β v i := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cqloc_digitAt_shift_ge hβ hv (Nat.le_add_right (m - 1) i), Nat.add_sub_cancel_left]
  rw [h1, h2, add_comm]

/-- The mirror digit sum of the paired discarded windows, the central block and the retained
mirror window: all places `−(j+1)`, `j < HW − 1`. -/
theorem cqloc_mir_digits (hβ : 1 < β) {ng : ℕ} (g₀ i : Fin ng) (ε N : ℝ) {v : ℝ} (hv : 0 ≤ v)
    (hA1 : 1 ≤ csampA1 β) (hA : csampA1 β ≤ csampH β ε N) (hW0 : 0 < csampW β ε N)
    (hr₀ : ∃ r₀, csampA1 β < r₀ ∧ r₀ ≤ csampH β ε N ∧
      r₀ * csampW β ε N = csampK β ε N + csampW β ε N) :
    (∑ r ∈ clocDiscSet β g₀ ε N i, (cqlocMirWord β v r (csampW β ε N)).sum) +
      ∑ j ∈ range (csampA1 β * csampW β ε N - 1), ccharNegDigit β v j +
      (if i = g₀ then (cqlocMirWord β v ((csampK β ε N + csampW β ε N) / csampW β ε N)
        (csampW β ε N)).sum else 0) =
    ∑ j ∈ range (csampH β ε N * csampW β ε N - 1), ccharNegDigit β v j := by
  classical
  set W := csampW β ε N with hW
  set H := csampH β ε N with hH
  set A := csampA1 β with hAd
  obtain ⟨r₀, hr1, hr2, hr3⟩ := hr₀
  have hfull := cqloc_mirWords_sum hβ hv (W := W) (by omega) hA1 hA
  have hAW : 1 ≤ A * W := Nat.mul_le_mul hA1 hW0
  have hsplit : ∑ j ∈ range (H * W - 1), ccharNegDigit β v j =
      ∑ j ∈ range (A * W - 1), ccharNegDigit β v j +
        ∑ j ∈ Ico (A * W - 1) (H * W - 1), ccharNegDigit β v j :=
    (Finset.sum_range_add_sum_Ico _ (by have := Nat.mul_le_mul_right W hA; omega)).symm
  have hdiv : (csampK β ε N + W) / W = r₀ := by
    rw [← hr3]; exact Nat.mul_div_cancel r₀ hW0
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
    rw [hset, hdiv]
    simp only [hi, ↓reduceIte]
    have hmem : r₀ ∈ Ioc A H := Finset.mem_Ioc.mpr ⟨hr1, hr2⟩
    rw [add_right_comm, Finset.sum_erase_add _ _ hmem, hfull, hsplit]
    ring
  · have hset : clocDiscSet β g₀ ε N i = Ioc A H := by
      ext r
      simp only [clocDiscSet, Finset.mem_filter, hi, false_and, not_false_eq_true, and_true]
      exact Iff.rfl
    rw [hset]
    simp only [hi, ↓reduceIte, add_zero]
    rw [hfull, hsplit]
    ring

/-- Paper: c:quadratic-sampling. The paired lower factor of the copy with frequency `ϑ` is the
digit character of all places `1 − HW ≤ i < HW`, provided `1 ≤ A_1 ≤ H` and the retained window
`[K, K+W)` is one of the lower windows. -/
theorem cqloc_lower_eq (hβ : 1 < β) {ng : ℕ} (g₀ i : Fin ng) (ε N ϑ : ℝ) {v : ℝ} (hv : 0 ≤ v)
    (hA1 : 1 ≤ csampA1 β) (hA : csampA1 β ≤ csampH β ε N) (hW0 : 0 < csampW β ε N)
    (hr₀ : ∃ r₀, csampA1 β < r₀ ∧ r₀ ≤ csampH β ε N ∧
      r₀ * csampW β ε N = csampK β ε N + csampW β ε N) :
    cqlocLowerValue β g₀ ε N i (cqlocLower ϑ) v =
      e (ϑ * (((∑ j ∈ range (csampH β ε N * csampW β ε N), digitAt β v j : ℕ) : ℝ) +
        ((∑ j ∈ range (csampH β ε N * csampW β ε N - 1), ccharNegDigit β v j : ℕ) : ℝ))) := by
  classical
  set W := csampW β ε N with hW
  have hd := csmp4_lower_digits g₀ i ε N v hA hW0 hr₀
  have hm := cqloc_mir_digits hβ g₀ i ε N hv hA1 hA hW0 hr₀
  have hc := cqloc_centWord_sum hβ hv ε N (Nat.mul_le_mul hA1 hW0)
  rw [← hW] at hd hm hc
  have key : (∑ r ∈ clocDiscSet β g₀ ε N i,
        ((clocWord β v (r * W) W).sum + (cqlocMirWord β v r W).sum)) +
      (cqlocCentWord β ε N v).sum +
      (if i = g₀ then (clocWord β v (csampK β ε N + W) W).sum +
        (cqlocMirWord β v ((csampK β ε N + W) / W) W).sum else 0) =
      (∑ j ∈ range (csampH β ε N * W), digitAt β v j) +
        ∑ j ∈ range (csampH β ε N * W - 1), ccharNegDigit β v j := by
    rw [← hd, ← hm, hc, Finset.sum_add_distrib]
    split_ifs <;> ring
  unfold cqlocLowerValue cqlocLower
  simp only [eR_eq_e]
  rw [← e_sum, ← e_add]
  have hif : (if i = g₀ then e (ϑ * (((clocWord β v (csampK β ε N + W) W).sum : ℝ) +
        ((cqlocMirWord β v ((csampK β ε N + W) / W) W).sum : ℝ))) else 1) =
      e (ϑ * ((if i = g₀ then (clocWord β v (csampK β ε N + W) W).sum +
        (cqlocMirWord β v ((csampK β ε N + W) / W) W).sum else 0 : ℕ) : ℝ)) := by
    split_ifs <;> simp
  rw [hif, ← e_add]
  congr 1
  rw [← Finset.mul_sum, ← mul_add, ← mul_add]
  congr 1
  exact_mod_cast key

end GelfondSarnak.PisotNumeration
