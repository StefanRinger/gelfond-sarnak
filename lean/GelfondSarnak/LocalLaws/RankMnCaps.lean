import GelfondSarnak.LocalLaws.RankMnPoly

/-!
# Multinacci caps, the legal language and the rank objects

Paper: Corollary `c:multinacci` (proof), with Section `c:ranks` in the standard convention
`m(a) = 1`. For the root `1 < β < 2` of `f_k`, the cap recursion `a ↦ min(1, βa − j)` started at
`1` only visits the caps `a_t = β^t − ∑_{i<t} β^i` (`0 ≤ t < k`): `βa_t = 1 + a_{t+1}`,
`0 < a_t ≤ 1` for `t < k` and `a_k = f_k(β) = 0`. At `a_t` the digit `0` returns to `a_0 = 1`,
the digit `1` is legal iff `t + 1 < k` and leads to `a_{t+1}`, and no digit `≥ 2` is legal.
Hence:

* the legal words are the binary words with no `k` consecutive ones (`legal_iff_runOK`,
  `MnRoot.legal_iff`);
* the rank counts are `G_i = mnG k i` (`mn_crankG`): from the state `t` the counts satisfy
  `N_t(i+1) = N_0(i) + [t+1<k] N_{t+1}(i)`, so `N_0(i) = 2^i` for `i < k` and
  `N_0(i) = ∑_{j<k} N_0(i−1−j)` for `i ≥ k`;
* the rank objects of length `L` from `a_t` are listed in lexicographic order, and the word `w`
  sits at index `∑_{exponents i of ones} G_i` (`mn_objs_index`, `mn_objs_elem`); this gives the
  unique representation `v = ∑_{i∈e} G_i` (`mn_repr`) and identifies the rank object of `v` with
  its representation word (`mn_rankObj`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset GelfondSarnak.Pisot GelfondSarnak.PisotNumeration

/-- The cap `a_t = β^t − ∑_{i<t} β^i` after `t` consecutive ones. -/
def mnCap (β : ℝ) (t : ℕ) : ℝ := β ^ t - ∑ i ∈ range t, β ^ i

theorem mnCap_zero (β : ℝ) : mnCap β 0 = 1 := by simp [mnCap]

theorem mnCap_succ (β : ℝ) (t : ℕ) : mnCap β (t + 1) = β * mnCap β t - 1 := by
  unfold mnCap
  rw [Finset.sum_range_succ', mul_sub, Finset.mul_sum]
  simp only [pow_succ', pow_zero]
  ring

/-- The data of a multinacci root: `k ≥ 2`, `1 < β < 2`, `f_k(β) = 0`. -/
structure MnRoot (k : ℕ) (β : ℝ) : Prop where
  two_le : 2 ≤ k
  one_lt : 1 < β
  lt_two : β < 2
  cap_k : mnCap β k = 0

theorem mnRoot_of {k : ℕ} {β : ℝ} (hk : 2 ≤ k) (hβ1 : 1 < β)
    (hβ : Polynomial.aeval β (mnPoly k) = 0) : MnRoot k β := by
  rw [aeval_mnPoly] at hβ
  exact ⟨hk, hβ1, mn_root_lt_two hk hβ1 hβ, hβ⟩

/-- The rank objects of length `i` from the cap `a_t` (standard convention). -/
def mnObjs (β : ℝ) (t i : ℕ) : List CRankObj := crankObjs β (fun _ => 1) (mnCap β t) i

/-- The legal words from the state `t` (`t` ones just read): binary, and no run of `k` ones. -/
def mnRunOK (k : ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | _, 0 :: w => mnRunOK k 0 w
  | t, 1 :: w => t + 1 < k ∧ mnRunOK k (t + 1) w
  | _, (_ + 2) :: _ => False

/-- The rank of a word: `∑_{ones at exponent i} G_i`. -/
def mnRankW (k : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: w => d * mnG k w.length + mnRankW k w

/-- The high-first binary word of length `L` with ones at the exponents in `e`. -/
def mnWord (e : Finset ℕ) (L : ℕ) : List ℕ :=
  (List.range L).reverse.map (fun i => if i ∈ e then 1 else 0)

/-- The exponents of the ones of a high-first word. -/
def mnSet : List ℕ → Finset ℕ
  | [] => ∅
  | d :: w => if d = 1 then insert w.length (mnSet w) else mnSet w

/-- Every window of `k` consecutive exponents below `L + t` meets a zero below `L` (the `t`
positions `L, …, L+t−1` are ones). -/
def MnWin (k : ℕ) (e : Finset ℕ) (L t : ℕ) : Prop :=
  ∀ i, i + k ≤ L + t → ∃ j < k, i + j < L ∧ i + j ∉ e

namespace MnRoot

variable {k : ℕ} {β : ℝ} (h : MnRoot k β)
include h

theorem pos : 0 < β := by linarith [h.one_lt]

theorem cap_nonneg_pos (s : ℕ) :
    ∀ t : ℕ, t + s = k → 0 ≤ mnCap β t ∧ (0 < s → 0 < mnCap β t) := by
  induction s with
  | zero =>
    intro t hts
    rw [show t = k by omega]
    exact ⟨h.cap_k.ge, fun h0 => absurd h0 (lt_irrefl 0)⟩
  | succ s ih =>
    intro t hts
    have ih' := (ih (t + 1) (by omega)).1
    have hs := mnCap_succ β t
    have hp : 0 < mnCap β t := by
      by_contra hc
      push Not at hc
      have : β * mnCap β t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h.pos.le hc
      linarith
    exact ⟨hp.le, fun _ => hp⟩

theorem cap_pos {t : ℕ} (ht : t < k) : 0 < mnCap β t :=
  (h.cap_nonneg_pos (k - t) t (by omega)).2 (by omega)

theorem cap_nonneg {t : ℕ} (ht : t ≤ k) : 0 ≤ mnCap β t :=
  (h.cap_nonneg_pos (k - t) t (by omega)).1

theorem cap_le_one (t : ℕ) : mnCap β t ≤ 1 := by
  induction t with
  | zero => rw [mnCap_zero]
  | succ t ih =>
    rw [mnCap_succ]
    nlinarith [h.pos, h.lt_two]

theorem cap_succ_lt_one (t : ℕ) : mnCap β (t + 1) < 1 := by
  rw [mnCap_succ]
  have := h.cap_le_one t
  nlinarith [h.pos, h.lt_two]

theorem mul_cap (t : ℕ) : β * mnCap β t = 1 + mnCap β (t + 1) := by
  rw [mnCap_succ]
  ring

theorem capStep_zero {t : ℕ} (ht : t < k) : capStep β (mnCap β t) 0 = mnCap β 0 := by
  rw [mnCap_zero, capStep]
  have := h.cap_nonneg (t := t + 1) (by omega)
  have hs := h.mul_cap t
  simp only [Nat.cast_zero, sub_zero]
  exact min_eq_left (by linarith)

theorem capStep_one (t : ℕ) : capStep β (mnCap β t) 1 = mnCap β (t + 1) := by
  rw [capStep]
  simp only [Nat.cast_one]
  rw [← mnCap_succ]
  exact min_eq_right (h.cap_succ_lt_one t).le

theorem ceil_cap {t : ℕ} (ht : t < k) :
    ⌈β * mnCap β t⌉₊ = if t + 1 < k then 2 else 1 := by
  rw [h.mul_cap t]
  split_ifs with h1
  · have h0 := h.cap_pos h1
    have h2 := h.cap_succ_lt_one t
    rw [Nat.ceil_eq_iff (by norm_num)]
    constructor <;> norm_num <;> linarith
  · rw [show t + 1 = k by omega, h.cap_k, add_zero, Nat.ceil_one]

/-! ### The legal language -/

theorem legalFrom_iff (w : List ℕ) :
    ∀ t : ℕ, t < k → (LegalFrom β (mnCap β t) w ↔ mnRunOK k t w) := by
  induction w with
  | nil => intro t _; simp [LegalFrom, mnRunOK]
  | cons j w ih =>
    intro t ht
    have hc := h.cap_pos ht
    have hmc := h.mul_cap t
    match j with
    | 0 =>
      simp only [LegalFrom, mnRunOK, Nat.cast_zero]
      rw [h.capStep_zero ht, ih 0 (by omega)]
      have : (0 : ℝ) < β * mnCap β t := mul_pos h.pos hc
      simp [this]
    | 1 =>
      simp only [LegalFrom, mnRunOK, Nat.cast_one]
      rw [h.capStep_one]
      by_cases h1 : t + 1 < k
      · rw [ih (t + 1) h1]
        have := h.cap_pos h1
        constructor
        · exact fun hh => ⟨h1, hh.2⟩
        · exact fun hh => ⟨by linarith, hh.2⟩
      · rw [show t + 1 = k by omega, h.cap_k] at hmc
        constructor
        · exact fun hh => absurd hh.1 (by linarith)
        · exact fun hh => absurd hh.1 h1
    | j + 2 =>
      simp only [LegalFrom, mnRunOK, iff_false, not_and]
      intro hlt
      have := h.cap_le_one t
      have : β * mnCap β t ≤ β := by nlinarith [h.pos]
      have : ((j + 2 : ℕ) : ℝ) ≥ 2 := by push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      linarith [h.lt_two]

theorem legal_iff_runOK (w : List ℕ) : Legal β w ↔ mnRunOK k 0 w := by
  unfold Legal
  rw [← mnCap_zero β]
  exact h.legalFrom_iff w 0 (by have := h.two_le; omega)

end MnRoot

/-! ### Runs of ones and infixes -/

theorem mnRunOK_binary (k : ℕ) (w : List ℕ) : ∀ t, mnRunOK k t w → ∀ x ∈ w, x ≤ 1 := by
  induction w with
  | nil => intro t _ x hx; simp at hx
  | cons d w ih =>
    intro t hrun x hx
    match d, hrun, hx with
    | 0, hrun, hx =>
      rcases List.mem_cons.1 hx with hx | hx
      · omega
      · exact ih 0 hrun x hx
    | 1, hrun, hx =>
      rcases List.mem_cons.1 hx with hx | hx
      · omega
      · exact ih (t + 1) hrun.2 x hx
    | _ + 2, hrun, _ => exact absurd hrun (by simp [mnRunOK])

theorem mn_prefix_le (w : List ℕ) :
    ∀ s : ℕ, ∀ k : ℕ, List.replicate k 1 <+: List.replicate s 1 ++ 0 :: w → k ≤ s := by
  intro s
  induction s with
  | zero =>
    intro k hk
    cases k with
    | zero => exact le_refl 0
    | succ k =>
      simp only [List.replicate_succ, List.replicate_zero, List.nil_append,
        List.cons_prefix_cons] at hk
      exact absurd hk.1 (by norm_num)
  | succ s ih =>
    intro k hk
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      simp only [List.replicate_succ, List.cons_append, List.cons_prefix_cons] at hk
      exact Nat.succ_le_succ (ih k hk.2)

theorem mn_infix_zero (k : ℕ) (w : List ℕ) (t : ℕ) (ht : t < k) :
    List.replicate k 1 <:+: List.replicate t 1 ++ 0 :: w ↔ List.replicate k 1 <:+: w := by
  induction t with
  | zero =>
    simp only [List.replicate_zero, List.nil_append]
    rw [List.infix_cons_iff]
    constructor
    · rintro (hp | hi)
      · have := mn_prefix_le w 0 k (by simpa using hp)
        omega
      · exact hi
    · exact fun hi => Or.inr hi
  | succ t ih =>
    rw [List.replicate_succ, List.cons_append, List.infix_cons_iff, ← ih (by omega)]
    constructor
    · rintro (hp | hi)
      · have := mn_prefix_le w (t + 1) k (by
          rw [List.replicate_succ, List.cons_append]
          exact hp)
        omega
      · exact hi
    · exact fun hi => Or.inr hi

/-- The legal words from the state `t`: binary words `w` such that `1^t w` has no run of `k`
ones. -/
theorem mnRunOK_iff (k : ℕ) (w : List ℕ) :
    ∀ t : ℕ, t < k → (mnRunOK k t w ↔
      (∀ x ∈ w, x ≤ 1) ∧ ¬ List.replicate k 1 <:+: List.replicate t 1 ++ w) := by
  induction w with
  | nil =>
    intro t ht
    simp only [mnRunOK, List.not_mem_nil, false_imp_iff, imp_true_iff, true_and,
      List.append_nil, true_iff]
    intro hi
    have := hi.length_le
    simp only [List.length_replicate] at this
    omega
  | cons d w ih =>
    intro t ht
    match d with
    | 0 =>
      simp only [mnRunOK]
      rw [ih 0 (by omega), mn_infix_zero k w t ht]
      simp
    | 1 =>
      simp only [mnRunOK]
      have hrep : List.replicate t 1 ++ 1 :: w = List.replicate (t + 1) 1 ++ w := by
        rw [List.replicate_succ', List.append_assoc]
        rfl
      rw [hrep]
      by_cases h1 : t + 1 < k
      · rw [ih (t + 1) h1]
        simp [h1]
      · have hk : t + 1 = k := by omega
        rw [hk]
        simp only [lt_irrefl, false_and, false_iff, not_and, not_not]
        intro _
        exact (List.prefix_append _ _).isInfix
    | j + 2 =>
      simp only [mnRunOK, false_iff, not_and]
      intro hb
      have := hb (j + 2) List.mem_cons_self
      omega

/-- Paper: c:multinacci. The legal language of the cap recursion is the binary language with
no `k` consecutive ones. -/
theorem MnRoot.legal_iff {k : ℕ} {β : ℝ} (h : MnRoot k β) (w : List ℕ) :
    Legal β w ↔ (∀ x ∈ w, x ≤ 1) ∧ ¬ List.replicate k 1 <:+: w := by
  rw [h.legal_iff_runOK, mnRunOK_iff k w 0 (by have := h.two_le; omega)]
  simp

end GelfondSarnak.LocalLaws
