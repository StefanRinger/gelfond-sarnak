import GelfondSarnak.PisotNumeration.CNegDefs
import GelfondSarnak.PisotNumeration.CQuadRem
import GelfondSarnak.PisotNumeration.CSmp4Digits

/-!
# Case (B) sampling: the digits of shifted inputs and the lower words

Paper, proof of Proposition `c:arithmetic-sampling`, case (B): "the greedy digits of `vβ^m`
at the places `< m` are the negative digits of `v`". With the two-sided greedy remainders
`cqRem β x l` and digits `cqDig β x l`, `l ∈ ℤ` (`CQuadRem.lean`):

* `cnegS_cqRem_shift`, `cnegS_cqDig_shift`: `r_{l+m}(xβ^m) = r_l(x)`, `e_{l+m}(xβ^m) = e_l(x)`;
* `cnegS_digitAt_shift_ge`, `cnegS_digitAt_shift_lt`: `e_h(xβ^m) = e_{h−m}(x)` for `h ≥ m`, and
  `e_h(xβ^m) = e_{−(m−h)}(x) = ccharNegDigit β x (m − 1 − h)` for `h < m`;
* `cnegS_negWord_sum`, `cnegS_negWords_sum`: the negative window `[−(r+1)W, −rW)`
  (`cnegNegWord`) has digit sum `∑_{rW ≤ i < (r+1)W} ccharNegDigit β v i`;
* `cnegS_centWord_sum`: the central word on `[−A_1W, A_1W)`;
* `cnegS_lower_eq`: the lower factor of `cnegLower ϑ` is
  `e(ϑ (∑_{i < HW} e_i(v) + ∑_{i < H_- W} e_{−(i+1)}(v)))`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset

variable {β : ℝ}

/-! ### Shifts of the two-sided expansion -/

/-- `r_{l+m}(xβ^m) = r_l(x)`. -/
theorem cnegS_cqRem_shift (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) (m : ℕ) (l : ℤ) :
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
theorem cnegS_cqDig_shift (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) (m : ℕ) (l : ℤ) :
    cqDig β (x * β ^ m) (l + m) = cqDig β x l := by
  unfold cqDig
  rw [show l + (m : ℤ) + 1 = (l + 1) + m by ring, cnegS_cqRem_shift hβ hx]

/-- `e_h(xβ^m) = e_{h−m}(x)` for `h ≥ m`. -/
theorem cnegS_digitAt_shift_ge (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) {m h : ℕ} (hmh : m ≤ h) :
    digitAt β (x * β ^ m) h = digitAt β x (h - m) := by
  have hb : 0 < β := by linarith
  rw [← cqDig_eq_digitAt hβ (mul_nonneg hx (pow_pos hb _).le),
    ← cqDig_eq_digitAt hβ hx]
  have := cnegS_cqDig_shift hβ hx m ((h - m : ℕ) : ℤ)
  rw [show ((h - m : ℕ) : ℤ) + m = (h : ℤ) by omega] at this
  exact this

/-- `e_h(xβ^m) = e_{−(m−h)}(x) = ccharNegDigit β x (m − 1 − h)` for `h < m`. -/
theorem cnegS_digitAt_shift_lt (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) {m h : ℕ} (hmh : h < m) :
    digitAt β (x * β ^ m) h = ccharNegDigit β x (m - 1 - h) := by
  have hb : 0 < β := by linarith
  rw [← cqDig_eq_digitAt hβ (mul_nonneg hx (pow_pos hb _).le), ← cqDig_neg_eq hβ hx]
  have := cnegS_cqDig_shift hβ hx m (-(((m - 1 - h : ℕ) : ℤ) + 1))
  rw [show -(((m - 1 - h : ℕ) : ℤ) + 1) + m = (h : ℤ) by omega] at this
  exact this

/-! ### Word sums -/

variable [Fact (IsIntegral ℤ β)]

/-- The digit sum of the word of `xβ^m` on `[0, n)` for `n ≤ m`: the negative digits of `x` on
`[−m, −m + n)`. -/
theorem cnegS_shiftWord_sum (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) {m n : ℕ} (hnm : n ≤ m) :
    (clocWord β (x * β ^ m) n n).sum = ∑ i ∈ Ico (m - n) m, ccharNegDigit β x i := by
  rw [csmp4_clocWord_sum _ le_rfl, Nat.sub_self]
  rw [Finset.sum_congr rfl fun h hh => cnegS_digitAt_shift_lt hβ hx
    (lt_of_lt_of_le (Finset.mem_Ico.1 hh).2 hnm)]
  rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range, Nat.sub_zero,
    show m - (m - n) = n by omega]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  congr 1
  omega

/-- Paper: c:arithmetic-sampling, case (B). The negative window `[−(r+1)W, −rW)`. -/
theorem cnegS_negWord_sum (hβ : 1 < β) {v : ℝ} (hv : 0 ≤ v) (r W : ℕ) :
    (cnegNegWord β v r W).sum = ∑ i ∈ Ico (r * W) ((r + 1) * W), ccharNegDigit β v i := by
  unfold cnegNegWord
  rw [cnegS_shiftWord_sum hβ hv (by nlinarith : W ≤ (r + 1) * W)]
  congr 1
  rw [add_mul, one_mul, Nat.add_sub_cancel]

/-- The negative windows `a ≤ r < b` tile `[aW, bW)`. -/
theorem cnegS_negWords_sum (hβ : 1 < β) {v : ℝ} (hv : 0 ≤ v) (W : ℕ) {a b : ℕ} (hab : a ≤ b) :
    ∑ r ∈ Ico a b, (cnegNegWord β v r W).sum =
      ∑ i ∈ Ico (a * W) (b * W), ccharNegDigit β v i := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ih, cnegS_negWord_sum hβ hv,
      Finset.sum_Ico_consecutive _ (Nat.mul_le_mul_right W hab)
        (Nat.mul_le_mul_right W (Nat.le_succ b))]

/-- The central word on `[−A_1W, A_1W)`: the positive digits below `A_1 W` and the negative
digits above `−A_1 W`. -/
theorem cnegS_centWord_sum (hβ : 1 < β) {v : ℝ} (hv : 0 ≤ v) (ε N : ℝ) :
    (cnegCentWord β ε N v).sum =
      (clocWord β v (csampA1 β * csampW β ε N) (csampA1 β * csampW β ε N)).sum +
        ∑ i ∈ range (csampA1 β * csampW β ε N), ccharNegDigit β v i := by
  have hb : 0 < β := by linarith
  set m := csampA1 β * csampW β ε N with hm
  unfold cnegCentWord
  rw [← hm, csmp4_clocWord_sum _ le_rfl, Nat.sub_self, csmp4_clocWord_sum _ le_rfl,
    Nat.sub_self, two_mul, ← Finset.range_eq_Ico, ← Finset.range_eq_Ico,
    ← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right m m)]
  have h1 : ∑ i ∈ range m, digitAt β (v * β ^ m) i = ∑ i ∈ range m, ccharNegDigit β v i := by
    have := cnegS_shiftWord_sum hβ hv (le_refl m)
    rw [csmp4_clocWord_sum _ le_rfl, Nat.sub_self] at this
    rw [Finset.range_eq_Ico]; exact this
  have h2 : ∑ i ∈ Ico m (m + m), digitAt β (v * β ^ m) i = ∑ i ∈ range m, digitAt β v i := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cnegS_digitAt_shift_ge hβ hv (Nat.le_add_right m i), Nat.add_sub_cancel_left]
  rw [h1, h2, add_comm]

/-- Paper: c:arithmetic-sampling, case (B). The lower factor of the copy with frequency `ϑ`
is the digit character of all digits on `[−H_- W, HW)`, provided `A_1 ≤ H`, `A_1 ≤ H_-` and the
retained window `[K, K+W)` is one of the positive lower windows. -/
theorem cnegS_lower_eq (hβ : 1 < β) {ng : ℕ} (g₀ i : Fin ng) (ε N ϑ : ℝ) {v : ℝ} (hv : 0 ≤ v)
    (hA : csampA1 β ≤ csampH β ε N) (hAm : csampA1 β ≤ cnegHm β ε N) (hW0 : 0 < csampW β ε N)
    (hr₀ : ∃ r₀, csampA1 β < r₀ ∧ r₀ ≤ csampH β ε N ∧
      r₀ * csampW β ε N = csampK β ε N + csampW β ε N) :
    cnegLowerValue β g₀ ε N i (cnegLower ϑ) v =
      e (ϑ * (((∑ j ∈ range (csampH β ε N * csampW β ε N), digitAt β v j : ℕ) : ℝ) +
        ((∑ j ∈ range (cnegHm β ε N * csampW β ε N), ccharNegDigit β v j : ℕ) : ℝ))) := by
  classical
  set W := csampW β ε N with hW
  have hd := csmp4_lower_digits g₀ i ε N v hA hW0 hr₀
  have hneg := cnegS_negWords_sum hβ hv W hAm
  have hc := cnegS_centWord_sum hβ hv ε N
  rw [← hW] at hc
  have hsplit : ∑ j ∈ range (cnegHm β ε N * W), ccharNegDigit β v j =
      ∑ j ∈ range (csampA1 β * W), ccharNegDigit β v j +
        ∑ j ∈ Ico (csampA1 β * W) (cnegHm β ε N * W), ccharNegDigit β v j :=
    (Finset.sum_range_add_sum_Ico _ (Nat.mul_le_mul_right W hAm)).symm
  have key : (∑ r ∈ clocDiscSet β g₀ ε N i, (clocWord β v (r * W) W).sum) +
      (∑ r ∈ cnegNegSet β ε N, (cnegNegWord β v r W).sum) + (cnegCentWord β ε N v).sum +
      (if i = g₀ then (clocWord β v (csampK β ε N + W) W).sum else 0) =
      (∑ j ∈ range (csampH β ε N * W), digitAt β v j) +
        ∑ j ∈ range (cnegHm β ε N * W), ccharNegDigit β v j := by
    rw [← hd, hsplit, ← hneg, hc]
    unfold cnegNegSet
    ring
  unfold cnegLowerValue cnegLower
  simp only [eR_eq_e]
  rw [← e_sum, ← e_sum, ← e_add, ← e_add]
  have hif : (if i = g₀ then e (ϑ * ((clocWord β v (csampK β ε N + W) W).sum : ℝ)) else 1) =
      e (ϑ * ((if i = g₀ then (clocWord β v (csampK β ε N + W) W).sum else 0 : ℕ) : ℝ)) := by
    split_ifs <;> simp
  rw [hif, ← e_add]
  congr 1
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← mul_add, ← mul_add]
  congr 1
  exact_mod_cast key

end GelfondSarnak.PisotNumeration
