import GelfondSarnak.PisotNumeration.COstCircle
import GelfondSarnak.PisotNumeration.COstStatement

/-!
# Marked Ostrowski cube: integer digit changes

Paper, Appendix `pisot.tex`, proof of Lemma `c:ostrowski-cube`: "An admissible change on
`[k-U, k+U)` adds `q_k` to the integer word value, preserves both end digits and remains legal.
Unique finite representation makes it injective, and the adjacency rule preserves legality with
every exterior."

* `costkRepl`: replacing the digits on a window; `costk_repl_adm` (legality with every exterior);
* `costk_win_change`: the digits of the changed value are the replaced digits;
* `costk_digit_high`, `costk_fiber`: the integers with fixed digits at `≥ m` form an interval
  of `R = lowerCount` lower completions;
* the reference words `(0, a_*-1, 0)`, `(0, 1, a_*-1, 0, 0)` (`costk_pat_proper`,
  `costk_pat_full`) and their changes.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset

variable {a : ℕ → ℕ} {A : ℕ}

/-! ### Splicing and window replacement -/

/-- Replace the digits of `d` on the window `[lo, hi)` by those of `W`. -/
def costkRepl (d W : ℕ → ℕ) (lo hi : ℕ) : ℕ → ℕ := fun j => if lo ≤ j ∧ j < hi then W j else d j

/-- Splicing two admissible sequences at `m ≥ 1` with a legal junction. -/
lemma costk_splice_adm {d d' : ℕ → ℕ} (hd : Admissible a d)
    (hd' : Admissible a d') {m : ℕ} (hm : 1 ≤ m) (hj : d' m = a (m + 1) → d (m - 1) = 0) :
    Admissible a (fun j => if j < m then d j else d' j) := by
  refine ⟨?_, fun j hj1 => ?_⟩
  · simp only [show 0 < m by omega, ite_true]; exact hd.1
  · obtain ⟨b1, r1⟩ := hd.2 j hj1
    obtain ⟨b2, r2⟩ := hd'.2 j hj1
    by_cases hjm : j < m
    · simp only [hjm, ite_true, show j - 1 < m by omega]
      exact ⟨b1, r1⟩
    · simp only [hjm, ite_false]
      refine ⟨b2, fun he => ?_⟩
      by_cases hjm' : j - 1 < m
      · have : j = m := by omega
        subst this; simp only [hjm', ite_true]; exact hj he
      · simp only [hjm', ite_false]; exact r2 he

/-- Paper: c:ostrowski-cube. Replacing the word on `[lo, hi)` by a legal word with the same
end digits keeps the sequence admissible (legality with every exterior). -/
lemma costk_repl_adm {d W : ℕ → ℕ} (hd : Admissible a d)
    (hW : Admissible a W) {lo hi : ℕ} (hlo : 1 ≤ lo) (hlh : lo < hi) (h1 : W lo = d lo)
    (h2 : W (hi - 1) = d (hi - 1)) : Admissible a (costkRepl d W lo hi) := by
  refine ⟨?_, fun j hj1 => ?_⟩
  · simp only [costkRepl, show ¬ (lo ≤ 0 ∧ 0 < hi) by omega, ite_false]; exact hd.1
  · obtain ⟨b1, r1⟩ := hd.2 j hj1
    obtain ⟨b2, r2⟩ := hW.2 j hj1
    unfold costkRepl
    by_cases hin : lo ≤ j ∧ j < hi
    · simp only [hin, and_self, ite_true]
      refine ⟨b2, fun he => ?_⟩
      by_cases hin' : lo ≤ j - 1 ∧ j - 1 < hi
      · simp only [hin', and_self, ite_true]; exact r2 he
      · have hj : j = lo := by omega
        subst hj
        simp only [hin', ite_false]; exact r1 (h1 ▸ he)
    · simp only [hin, ite_false]
      refine ⟨b1, fun he => ?_⟩
      by_cases hin' : lo ≤ j - 1 ∧ j - 1 < hi
      · have hj : j = hi := by omega
        subst hj
        simp only [hin', and_self, ite_true]; rw [h2]; exact r1 he
      · simp only [hin', ite_false]; exact r1 he

lemma costk_sum_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) {lo hi N : ℕ} (hlh : lo ≤ hi) (hhN : hi ≤ N) :
    ∑ j ∈ range N, f j = ∑ j ∈ range lo, f j + ∑ j ∈ Ico lo hi, f j + ∑ j ∈ Ico hi N, f j := by
  rw [← sum_range_add_sum_Ico f hhN, ← sum_range_add_sum_Ico f hlh]

lemma costk_value_repl (d W : ℕ → ℕ) {lo hi N : ℕ} (hlh : lo ≤ hi) (hhN : hi ≤ N) :
    value a (costkRepl d W lo hi) N + ∑ j ∈ Ico lo hi, d j * q a j =
      value a d N + ∑ j ∈ Ico lo hi, W j * q a j := by
  unfold value
  rw [costk_sum_split _ hlh hhN, costk_sum_split (fun j => d j * q a j) hlh hhN]
  have e1 : ∑ j ∈ range lo, costkRepl d W lo hi j * q a j = ∑ j ∈ range lo, d j * q a j :=
    sum_congr rfl fun j hj => by
      simp only [costkRepl, show ¬ (lo ≤ j ∧ j < hi) by simp at hj; omega, ite_false]
  have e2 : ∑ j ∈ Ico lo hi, costkRepl d W lo hi j * q a j = ∑ j ∈ Ico lo hi, W j * q a j :=
    sum_congr rfl fun j hj => by
      simp only [costkRepl, show lo ≤ j ∧ j < hi by simp at hj; omega, and_self, ite_true]
  have e3 : ∑ j ∈ Ico hi N, costkRepl d W lo hi j * q a j = ∑ j ∈ Ico hi N, d j * q a j :=
    sum_congr rfl fun j hj => by
      simp only [costkRepl, show ¬ (lo ≤ j ∧ j < hi) by simp at hj; omega, ite_false]
  rw [e1, e2, e3]; ring

/-- Paper: c:ostrowski-cube. A window change of the digits of `v < q_N`: the value `v'` of the
replaced sequence satisfies `v' + ∑_win d_j q_j = v + ∑_win W_j q_j`, and its digits are the
replaced digits. -/
lemma costk_win_change (hb : Bounded a A) {v N lo hi : ℕ} (hv : v < q a N) (hlo : 1 ≤ lo)
    (hlh : lo < hi) (hhN : hi ≤ N) {W : ℕ → ℕ} (hW : Admissible a W)
    (h1 : W lo = digit a lo v) (h2 : W (hi - 1) = digit a (hi - 1) v) :
    value a (costkRepl (fun j => digit a j v) W lo hi) N < q a N ∧
      value a (costkRepl (fun j => digit a j v) W lo hi) N +
          ∑ j ∈ Ico lo hi, digit a j v * q a j = v + ∑ j ∈ Ico lo hi, W j * q a j ∧
      ∀ j, digit a j (value a (costkRepl (fun j => digit a j v) W lo hi) N) =
        costkRepl (fun j => digit a j v) W lo hi j := by
  have hadm := costk_repl_adm (cost_digit_adm hb v) hW hlo hlh h1 h2
  have hsupp : SupportedBelow (costkRepl (fun j => digit a j v) W lo hi) N := by
    intro j hj
    simp only [costkRepl, show ¬ (lo ≤ j ∧ j < hi) by omega, ite_false]
    exact cost_digit_ge hb hv hj
  refine ⟨cost_value_lt hb hadm N, ?_, fun j => congrFun (cost_digit_unique hb hadm hsupp) j⟩
  rw [costk_value_repl _ _ hlh.le hhN, cost_value_digit hb hv]

/-! ### Windows admitting the change by `± q_k` -/

/-- The word of `D` on `[lo, hi)` admits the change by `+q_k` with the word of `W`: `W` is legal,
has the same end digits, and its window value is larger by `q_k`. -/
def costkAdm (a : ℕ → ℕ) (k lo hi : ℕ) (D W : ℕ → ℕ) : Prop :=
  Admissible a W ∧ W lo = D lo ∧ W (hi - 1) = D (hi - 1) ∧
    ∑ j ∈ Ico lo hi, W j * q a j = ∑ j ∈ Ico lo hi, D j * q a j + q a k

/-- The word of `D` on `[lo, hi)` admits the change by `-q_k` with the word of `W`. -/
def costkAdmNeg (a : ℕ → ℕ) (k lo hi : ℕ) (D W : ℕ → ℕ) : Prop :=
  Admissible a W ∧ W lo = D lo ∧ W (hi - 1) = D (hi - 1) ∧
    ∑ j ∈ Ico lo hi, W j * q a j + q a k = ∑ j ∈ Ico lo hi, D j * q a j

lemma costk_adm_congr {k lo hi : ℕ} {D D' W : ℕ → ℕ} (hlh : lo < hi)
    (hDD : ∀ j, lo ≤ j → j < hi → D j = D' j) : costkAdm a k lo hi D W ↔ costkAdm a k lo hi D' W := by
  have hs : ∑ j ∈ Ico lo hi, D j * q a j = ∑ j ∈ Ico lo hi, D' j * q a j :=
    sum_congr rfl fun j hj => by rw [hDD j (by simp at hj; omega) (by simp at hj; omega)]
  unfold costkAdm
  rw [hDD lo le_rfl hlh, hDD (hi - 1) (by omega) (by omega), hs]

lemma costk_admNeg_congr {k lo hi : ℕ} {D D' W : ℕ → ℕ} (hlh : lo < hi)
    (hDD : ∀ j, lo ≤ j → j < hi → D j = D' j) :
    costkAdmNeg a k lo hi D W ↔ costkAdmNeg a k lo hi D' W := by
  have hs : ∑ j ∈ Ico lo hi, D j * q a j = ∑ j ∈ Ico lo hi, D' j * q a j :=
    sum_congr rfl fun j hj => by rw [hDD j (by simp at hj; omega) (by simp at hj; omega)]
  unfold costkAdmNeg
  rw [hDD lo le_rfl hlh, hDD (hi - 1) (by omega) (by omega), hs]

lemma costk_repl_win {d W : ℕ → ℕ} {lo hi j : ℕ} (h1 : lo ≤ j) (h2 : j < hi) :
    costkRepl d W lo hi j = W j := by
  simp [costkRepl, h1, h2]

lemma costk_repl_out {d W : ℕ → ℕ} {lo hi j : ℕ} (h : ¬ (lo ≤ j ∧ j < hi)) :
    costkRepl d W lo hi j = d j := by
  simp [costkRepl, h]

lemma costk_sum_repl_win (D W : ℕ → ℕ) (lo hi : ℕ) :
    ∑ j ∈ Ico lo hi, costkRepl D W lo hi j * q a j = ∑ j ∈ Ico lo hi, W j * q a j :=
  sum_congr rfl fun j hj => by
    simp only [costkRepl]; rw [ite_eq_left (by simp at hj; omega)]

/-- After a `+q_k` change the new word admits the `-q_k` change back. -/
lemma costk_adm_back {k lo hi : ℕ} {D W : ℕ → ℕ} (hlh : lo < hi) (hD : Admissible a D)
    (h : costkAdm a k lo hi D W) : costkAdmNeg a k lo hi (costkRepl D W lo hi) D := by
  obtain ⟨_, h1, h2, h3⟩ := h
  refine ⟨hD, ?_, ?_, ?_⟩
  · rw [costk_repl_win le_rfl hlh, h1]
  · rw [costk_repl_win (by omega) (by omega), h2]
  · rw [costk_sum_repl_win, h3]

/-- After a `-q_k` change the new word admits the `+q_k` change back. -/
lemma costk_admNeg_back {k lo hi : ℕ} {D W : ℕ → ℕ} (hlh : lo < hi) (hD : Admissible a D)
    (h : costkAdmNeg a k lo hi D W) : costkAdm a k lo hi (costkRepl D W lo hi) D := by
  obtain ⟨_, h1, h2, h3⟩ := h
  refine ⟨hD, ?_, ?_, ?_⟩
  · rw [costk_repl_win le_rfl hlh, h1]
  · rw [costk_repl_win (by omega) (by omega), h2]
  · rw [costk_sum_repl_win, h3]

/-- Paper: c:ostrowski-cube. An admissible `+q_k` change: the digits of `v + q_k` are those of
`v` with the window replaced. -/
lemma costk_win_add (hb : Bounded a A) {v N k lo hi : ℕ} (hv : v < q a N) (hlo : 1 ≤ lo)
    (hlh : lo < hi) (hhN : hi ≤ N) {W : ℕ → ℕ}
    (h : costkAdm a k lo hi (fun j => digit a j v) W) :
    v + q a k < q a N ∧
      ∀ j, digit a j (v + q a k) = costkRepl (fun j => digit a j v) W lo hi j := by
  obtain ⟨hW, h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  obtain ⟨hlt, hval, hdig⟩ := costk_win_change hb hv hlo hlh hhN hW h1 h2
  have : value a (costkRepl (fun j => digit a j v) W lo hi) N = v + q a k := by
    rw [h3] at hval; omega
  rw [this] at hlt hdig
  exact ⟨hlt, hdig⟩

/-- Paper: c:ostrowski-cube. An admissible `-q_k` change. -/
lemma costk_win_sub (hb : Bounded a A) {v N k lo hi : ℕ} (hv : v < q a N) (hlo : 1 ≤ lo)
    (hlh : lo < hi) (hhN : hi ≤ N) {W : ℕ → ℕ}
    (h : costkAdmNeg a k lo hi (fun j => digit a j v) W) :
    q a k ≤ v ∧ ∀ j, digit a j (v - q a k) = costkRepl (fun j => digit a j v) W lo hi j := by
  obtain ⟨hW, h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  obtain ⟨_, hval, hdig⟩ := costk_win_change hb hv hlo hlh hhN hW h1 h2
  have : value a (costkRepl (fun j => digit a j v) W lo hi) N + q a k = v := by
    rw [← h3] at hval; omega
  refine ⟨by omega, ?_⟩
  rw [show v - q a k = value a (costkRepl (fun j => digit a j v) W lo hi) N by omega]
  exact hdig

/-- The digit sum changes by the window difference. -/
lemma costk_sum_repl (d W : ℕ → ℕ) {lo hi N : ℕ} (hlh : lo ≤ hi) (hhN : hi ≤ N) :
    ((∑ j ∈ range N, costkRepl d W lo hi j : ℕ) : ℤ) =
      ((∑ j ∈ range N, d j : ℕ) : ℤ) + ∑ j ∈ Ico lo hi, ((W j : ℤ) - d j) := by
  rw [Nat.cast_sum, Nat.cast_sum, costk_sum_split (fun j => (costkRepl d W lo hi j : ℤ)) hlh hhN,
    costk_sum_split (fun j => (d j : ℤ)) hlh hhN, sum_sub_distrib]
  have e1 : ∑ j ∈ range lo, (costkRepl d W lo hi j : ℤ) = ∑ j ∈ range lo, (d j : ℤ) :=
    sum_congr rfl fun j hj => by
      simp only [costkRepl]; rw [ite_eq_right (by simp at hj; omega)]
  have e2 : ∑ j ∈ Ico lo hi, (costkRepl d W lo hi j : ℤ) = ∑ j ∈ Ico lo hi, (W j : ℤ) :=
    sum_congr rfl fun j hj => by
      simp only [costkRepl]; rw [ite_eq_left (by simp at hj; omega)]
  have e3 : ∑ j ∈ Ico hi N, (costkRepl d W lo hi j : ℤ) = ∑ j ∈ Ico hi N, (d j : ℤ) :=
    sum_congr rfl fun j hj => by
      simp only [costkRepl]; rw [ite_eq_right (by simp at hj; omega)]
  rw [e1, e2, e3]; ring

/-! ### High parts and lower completions -/

/-- The digits of the high part `v - prefix_m(v)`. -/
lemma costk_digit_high (hb : Bounded a A) (m v j : ℕ) :
    digit a j (v - prefixVal a m v) = if j < m then 0 else digit a j v := by
  set d : ℕ → ℕ := fun j => if j < m then 0 else digit a j v with hd
  have hadm : Admissible a d := by
    obtain ⟨h0, hj⟩ := cost_digit_adm hb v
    refine ⟨?_, fun j hj1 => ?_⟩
    · simp only [hd]; split_ifs
      · exact hb.pos 1 le_rfl
      · exact h0
    · obtain ⟨b1, r1⟩ := hj j hj1
      simp only [hd]
      by_cases hjm : j < m
      · simp only [hjm, ite_true]
        refine ⟨Nat.zero_le _, fun he => ?_⟩
        have := hb.pos (j + 1) (by omega); omega
      · simp only [hjm, ite_false]
        refine ⟨b1, fun he => ?_⟩
        split_ifs
        · rfl
        · exact r1 he
  set N := m + v + 1
  have hv : v < q a N := lt_of_lt_of_le (cost_lt_q_succ hb v) (cost_q_mono hb (by omega))
  have hsupp : SupportedBelow d N := by
    intro j hj; simp only [hd, show ¬ j < m by omega, ite_false]; exact cost_digit_ge hb hv hj
  have hval : value a d N = v - prefixVal a m v := by
    have h1 := cost_value_digit hb hv
    unfold value at h1
    unfold prefixVal value
    simp only at h1 ⊢
    rw [← sum_range_add_sum_Ico _ (show m ≤ N by omega)] at h1
    have : ∑ j ∈ range N, d j * q a j = ∑ j ∈ Ico m N, digit a j v * q a j := by
      rw [← sum_range_add_sum_Ico _ (show m ≤ N by omega)]
      rw [sum_eq_zero fun j hj => by simp only [hd, show j < m by simpa using hj, ite_true,
        zero_mul], zero_add]
      exact sum_congr rfl fun j hj => by
        simp only [hd, show ¬ j < m by simp at hj; omega, ite_false]
    rw [this]; omega
  have := congrFun (cost_digit_unique hb hadm hsupp) j
  rw [hval] at this; exact this

lemma costk_prefix_le (hb : Bounded a A) (m v : ℕ) : prefixVal a m v ≤ v := by
  have h := costk_digit_high hb m v 0
  by_contra hlt
  push Not at hlt
  have e : v - prefixVal a m v = 0 := by omega
  -- the prefix value is at most the full value
  have h1 : prefixVal a m v ≤ prefixVal a (m + v + 1) v := by
    unfold prefixVal value
    exact sum_le_sum_of_subset (range_subset_range.mpr (by omega))
  have h2 : prefixVal a (m + v + 1) v = v := cost_prefixVal_of_lt hb
    (lt_of_lt_of_le (cost_lt_q_succ hb v) (cost_q_mono hb (by omega)))
  omega

/-- The lower completions: `prefix_m(v) < R = lowerCount m v`. -/
lemma costk_prefix_lt_R (hb : Bounded a A) {m : ℕ} (hm : 1 ≤ m) (v : ℕ) :
    prefixVal a m v < lowerCount a m v := by
  unfold lowerCount
  split_ifs with hd
  · obtain ⟨_, hj⟩ := cost_digit_adm hb v
    have h0 : digit a (m - 1) v = 0 := (hj m hm).2 hd
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at h0
    rw [cost_prefixVal_succ, h0, zero_mul, add_zero, qPrev_succ]
    exact cost_prefixVal_lt hb m' v
  · exact cost_prefixVal_lt hb m v

lemma costk_R_le (hb : Bounded a A) (m v : ℕ) : lowerCount a m v ≤ q a m := by
  unfold lowerCount
  split_ifs
  · exact cost_qPrev_le hb m
  · exact le_rfl

lemma costk_R_ge (hb : Bounded a A) {m : ℕ} (hm : 1 ≤ m) (v : ℕ) :
    qPrev a m ≤ lowerCount a m v := by
  unfold lowerCount
  split_ifs
  · exact le_rfl
  · exact cost_qPrev_le hb m

/-- Paper: c:ostrowski-detection (lower completions). For `L < R` the integer
`v - prefix_m(v) + L` has the digits of `L` below `m` and those of `v` at `≥ m`. -/
lemma costk_fiber (hb : Bounded a A) {m N v L : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N)
    (hv : v < q a N) (hL : L < lowerCount a m v) :
    v - prefixVal a m v + L < q a N ∧
      ∀ j, digit a j (v - prefixVal a m v + L) = if j < m then digit a j L else digit a j v := by
  have hLm : L < q a m := by
    unfold lowerCount at hL
    split_ifs at hL
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp only [qPrev_succ] at hL
      exact lt_of_lt_of_le hL (cost_q_mono_succ hb m')
    · exact hL
  set d : ℕ → ℕ := fun j => if j < m then digit a j L else digit a j v with hd
  have hadm : Admissible a d := by
    refine costk_splice_adm (cost_digit_adm hb L) (cost_digit_adm hb v) hm fun he => ?_
    have hL' : L < qPrev a m := by unfold lowerCount at hL; rwa [ite_eq_left he] at hL
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [qPrev_succ] at hL'
    exact cost_digit_ge hb hL' (by omega)
  have hsupp : SupportedBelow d N := by
    intro j hj; simp only [hd, show ¬ j < m by omega, ite_false]; exact cost_digit_ge hb hv hj
  have hval : value a d N = v - prefixVal a m v + L := by
    have h1 := cost_value_digit hb hv
    have h2 := cost_value_digit hb hLm
    have hpre := costk_prefix_le hb m v
    unfold value at h1 h2
    unfold prefixVal value at hpre ⊢
    simp only at h1 h2 hpre ⊢
    rw [← sum_range_add_sum_Ico _ hmN] at h1 ⊢
    have e1 : ∑ j ∈ range m, d j * q a j = ∑ j ∈ range m, digit a j L * q a j :=
      sum_congr rfl fun j hj => by simp only [hd, show j < m by simpa using hj, ite_true]
    have e2 : ∑ j ∈ Ico m N, d j * q a j = ∑ j ∈ Ico m N, digit a j v * q a j :=
      sum_congr rfl fun j hj => by simp only [hd, show ¬ j < m by simp at hj; omega, ite_false]
    rw [e1, e2, h2]; omega
  have hdig := cost_digit_unique hb hadm hsupp
  rw [hval] at hdig
  refine ⟨hval ▸ cost_value_lt hb hadm N, fun j => congrFun hdig j⟩

lemma costk_fiber_prefix (hb : Bounded a A) {m N v L : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N)
    (hv : v < q a N) (hL : L < lowerCount a m v) :
    prefixVal a m (v - prefixVal a m v + L) = L := by
  have hLm : L < q a m := lt_of_lt_of_le hL (costk_R_le hb m v)
  have hd : ∀ j < m, digit a j (v - prefixVal a m v + L) = digit a j L := fun j hj => by
    rw [(costk_fiber hb hm hmN hv hL).2 j, ite_eq_left hj]
  calc prefixVal a m (v - prefixVal a m v + L) = value a (fun j => digit a j L) m :=
        cost_value_congr m hd
    _ = L := cost_value_digit hb hLm

/-- Room in the low part: if `prefix_m(v) + g < R`, the digits of `v + g` at `≥ m` are those of
`v`. -/
lemma costk_room (hb : Bounded a A) {m N v g : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) (hv : v < q a N)
    (hg : prefixVal a m v + g < lowerCount a m v) :
    v + g < q a N ∧ ∀ j, m ≤ j → digit a j (v + g) = digit a j v := by
  have hpre := costk_prefix_le hb m v
  have e : v + g = v - prefixVal a m v + (prefixVal a m v + g) := by omega
  obtain ⟨h1, h2⟩ := costk_fiber hb hm hmN hv hg
  rw [e]
  exact ⟨h1, fun j hj => by rw [h2 j, ite_eq_right (by omega)]⟩

/-! ### The reference words -/

lemma costk_cflag_lt (hb : Bounded a A) {k P : ℕ} (hk : 1 ≤ k) (hP : P < q a (k - 1)) :
    cflag a k P = 0 := by
  unfold cflag
  rw [ite_eq_right (by omega), ite_eq_left (cost_digit_ge hb hP le_rfl)]

/-- Paper: c:ostrowski-cube. The proper reference word: `v = P + (a_* - 1) q_k` with
`P < q_{k-1}` has digits `(0, a_* - 1, 0)` on `[k-1, k+2)`. -/
lemma costk_pat_proper (hb : Bounded a A) {k s P : ℕ} (hk : 1 ≤ k) (hs : a (k + 1) = s)
    (hs1 : 1 ≤ s) (hP : P < q a (k - 1)) :
    P + (s - 1) * q a k < q a (k + 1) ∧ digit a (k - 1) (P + (s - 1) * q a k) = 0 ∧
      digit a k (P + (s - 1) * q a k) = s - 1 ∧ digit a (k + 1) (P + (s - 1) * q a k) = 0 ∧
      prefixVal a k (P + (s - 1) * q a k) = P := by
  have hPk : P < q a k := lt_of_lt_of_le hP (cost_q_mono hb (by omega))
  obtain ⟨h1, h2, h3⟩ := cost_extend hb hPk (l := s - 1) (by
    rw [costk_cflag_lt hb hk hP]; omega)
  refine ⟨h1, ?_, h3, cost_digit_ge hb h1 le_rfl, h2⟩
  have := cost_digit_prefixVal hb k (P + (s - 1) * q a k) (k - 1)
  rw [ite_eq_left (by omega), h2] at this
  rw [← this]; exact cost_digit_ge hb hP le_rfl

/-- Paper: c:ostrowski-cube. The full reference word: `v = P + q_{k-1} + (a_* - 1) q_k` with
`P < q_{k-2}` has digits `(0, 1, a_* - 1, 0, 0)` on `[k-2, k+3)`. -/
lemma costk_pat_full (hb : Bounded a A) {k s P : ℕ} (hk : 2 ≤ k) (hs : a (k + 1) = s)
    (hs1 : 1 ≤ s) (hP : P < q a (k - 2)) :
    let v := P + 1 * q a (k - 1) + (s - 1) * q a k
    v < q a (k + 1) ∧ digit a (k - 2) v = 0 ∧ digit a (k - 1) v = 1 ∧ digit a k v = s - 1 ∧
      digit a (k + 1) v = 0 ∧ digit a (k + 2) v = 0 := by
  intro v
  have hk1 : k - 1 - 1 = k - 2 := by omega
  have hP1 : P < q a (k - 1) := lt_of_lt_of_le hP (cost_q_mono hb (by omega))
  obtain ⟨g1, g2, g3⟩ := cost_extend hb hP1 (l := 1) (by
    rw [costk_cflag_lt hb (by omega) (by rw [hk1]; exact hP)]
    have := hb.pos (k - 1 + 1) (by omega); omega)
  rw [show k - 1 + 1 = k by omega] at g1
  have hc : cflag a k (P + 1 * q a (k - 1)) = 1 := by
    unfold cflag; rw [ite_eq_right (by omega), ite_eq_right (by rw [g3]; omega)]
  obtain ⟨f1, f2, f3⟩ := cost_extend hb g1 (l := s - 1) (by rw [hc]; omega)
  have hpre : ∀ j, j < k → digit a j v = digit a j (P + 1 * q a (k - 1)) := by
    intro j hj
    have := cost_digit_prefixVal hb k v j
    rw [ite_eq_left hj, f2] at this; exact this.symm
  refine ⟨f1, ?_, ?_, f3, cost_digit_ge hb f1 le_rfl, cost_digit_ge hb f1 (by omega)⟩
  · rw [hpre _ (by omega)]
    have := cost_digit_prefixVal hb (k - 1) (P + 1 * q a (k - 1)) (k - 2)
    rw [ite_eq_left (by omega), g2] at this
    rw [← this]; exact cost_digit_ge hb hP le_rfl
  · rw [hpre _ (by omega), g3]

/-- The word with the single digit `s` at `k` (the proper word after the change). -/
def costkSingle (k s : ℕ) : ℕ → ℕ := fun j => if j = k then s else 0

lemma costk_single_adm (hb : Bounded a A) {k s : ℕ} (hk : 1 ≤ k) (hs : s ≤ a (k + 1)) :
    Admissible a (costkSingle k s) := by
  refine ⟨?_, fun j hj => ?_⟩
  · simp only [costkSingle, show (0 : ℕ) ≠ k by omega, ite_false]; exact hb.pos 1 le_rfl
  · unfold costkSingle
    by_cases hjk : j = k
    · subst hjk; simp only [ite_true, show j - 1 ≠ j by omega, ite_false]
      exact ⟨hs, fun _ => by simp⟩
    · simp only [hjk, ite_false]
      refine ⟨Nat.zero_le _, fun he => ?_⟩
      have := hb.pos (j + 1) (by omega); omega

/-- The word `(1, s)` at `(k-1, k)` (the full word before the change). -/
def costkPair (k s : ℕ) : ℕ → ℕ := fun j => if j = k - 1 then 1 else if j = k then s else 0

lemma costk_pair_adm (hb : Bounded a A) {k s : ℕ} (hk : 2 ≤ k) (hs : s + 1 ≤ a (k + 1)) :
    Admissible a (costkPair k s) := by
  refine ⟨?_, fun j hj => ?_⟩
  · simp only [costkPair, show (0 : ℕ) ≠ k - 1 by omega, show (0 : ℕ) ≠ k by omega,
      ite_false]; exact hb.pos 1 le_rfl
  · unfold costkPair
    by_cases h1 : j = k - 1
    · subst h1
      simp only [ite_true, show k - 1 - 1 ≠ k - 1 by omega, show k - 1 - 1 ≠ k by omega,
        ite_false]
      refine ⟨by have := hb.pos (k - 1 + 1) (by omega); omega, fun _ => by simp⟩
    · by_cases h2 : j = k
      · subst h2
        simp only [h1, ite_false, ite_true]
        refine ⟨by omega, fun he => ?_⟩
        omega
      · simp only [h1, h2, ite_false]
        refine ⟨Nat.zero_le _, fun he => ?_⟩
        have := hb.pos (j + 1) (by omega); omega

end GelfondSarnak.PisotNumeration.COst
