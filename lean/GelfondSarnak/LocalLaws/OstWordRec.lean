import GelfondSarnak.LocalLaws.OstCut

/-!
# The word recursion and the lower bounds of `M_L, V_L` (Lemma `cllt:o-mgf`)

Paper, Appendix `pisot-laws.tex`, Lemma `cllt:o-mgf`, proof: "Enumeration by the high digit
gives `A_0(t) = 1`, `A_1(t) = S_{a_1}(t)`, and
`A_l(t) = S_{a_l}(t)A_{l−1}(t) + exp(a_l t)A_{l−2}(t)`." and "For lower bounds …".

* `ost_z_split`: `z(v) = ⌊v/q_h⌋ + z(v mod q_h)` for `v < q_{h+1}`;
* `ost_sum_step`: the enumeration by the high digit, for an arbitrary function of `z`;
* `ost_blocks_var`, `ost_blocks_mean`: law of total variance / mean over a block identity;
* `ost_mean_lower`, `ost_var_lower`: `M_n, V_n ≥ g(n − 3)/3`, `g = 1/(2(A+1)²)`.

The lower bounds use the law of total variance for the enumeration by the high digit
(two steps when `a_{h+1} = 1`): two blocks of equal length whose digit sums differ by exactly one
carry a fixed positive proportion of `[0, q_{h+1})`. This replaces the paper's conditioning on the
centres `2, 5, 8, …` by an equivalent elementary argument.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset
open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst

variable {a : ℕ → ℕ} {A : ℕ}

theorem ost_z_zero (a : ℕ → ℕ) : z a 0 = 0 := by
  simp [z, digit, dBelow]

/-- `z(v) = ⌊v/q_h⌋ + z(v mod q_h)` for `v < q_{h+1}`. -/
theorem ost_z_split (hb : Bounded a A) {h v : ℕ} (hv : v < q a (h + 1)) :
    z a v = v / q a h + z a (v % q a h) := by
  have hmod : v % q a h < q a h := Nat.mod_lt _ (cost_q_pos hb h)
  rw [cost_z_eq hb hv, Finset.sum_range_succ, cost_z_eq hb hmod]
  have e1 : ∀ j ∈ range h, digit a j v = digit a j (v % q a h) := by
    intro j hj
    rw [cost_digit_eq hb hv, cost_digit_eq hb hmod, cost_dBelow_succ,
      Function.update_of_ne (by simp at hj; omega)]
  rw [Finset.sum_congr rfl e1, cost_digit_eq hb hv, cost_dBelow_succ, Function.update_self]
  ring

/-- `d_j(v) ≤ A` (copy of `PisotNumeration.cxost_digit_le`). -/
theorem ost_digit_le (hb : Bounded a A) (j v : ℕ) : digit a j v ≤ A := by
  have hadm := cost_digit_adm hb v
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have h1 := hb.le 1 le_rfl
    have h2 : digit a 0 v < a 1 := hadm.1
    omega
  · have h1 : digit a j v ≤ a (j + 1) := (hadm.2 j hj).1
    have := hb.le (j + 1) (by omega)
    omega

theorem ost_z_le (hb : Bounded a A) {n v : ℕ} (hv : v < q a n) : z a v ≤ A * n := by
  rw [cost_z_eq hb hv]
  calc ∑ j ∈ range n, digit a j v ≤ ∑ _j ∈ range n, A :=
        Finset.sum_le_sum fun j _ => ost_digit_le hb j v
    _ = A * n := by rw [sum_const, card_range, smul_eq_mul, mul_comm]

/-- Splitting a sum over `[0, e·m)` into `e` blocks of length `m`. -/
theorem ost_sum_range_mul {M : Type*} [AddCommMonoid M] (g : ℕ → M) (m : ℕ) :
    ∀ e : ℕ, ∑ v ∈ range (e * m), g v = ∑ i ∈ range e, ∑ u ∈ range m, g (i * m + u)
  | 0 => by simp
  | e + 1 => by
    rw [add_mul, one_mul, Finset.sum_range_add, ost_sum_range_mul g m e, Finset.sum_range_succ]

/-- Paper: `cllt:o-mgf` (proof). Enumeration by the high digit: for `f : ℕ → M`,
`∑_{v<q_{h+1}} f(z(v)) = ∑_{e<a_{h+1}} ∑_{u<q_h} f(e + z(u)) + ∑_{u<q_{h−1}} f(a_{h+1} + z(u))`
(with `q_{−1} = 0`). -/
theorem ost_sum_step {M : Type*} [AddCommMonoid M] (hb : Bounded a A) (h : ℕ) (f : ℕ → M) :
    ∑ v ∈ range (q a (h + 1)), f (z a v) =
      ∑ e ∈ range (a (h + 1)), ∑ u ∈ range (q a h), f (e + z a u) +
        ∑ u ∈ range (qPrev a h), f (a (h + 1) + z a u) := by
  have hq := cost_q_pos hb h
  rw [q_succ, Finset.sum_range_add, ost_sum_range_mul]
  congr 1
  · refine Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun u hu => ?_
    have he' : e < a (h + 1) := Finset.mem_range.mp he
    have hu' : u < q a h := Finset.mem_range.mp hu
    have hlt : e * q a h + u < q a (h + 1) := by
      rw [q_succ]; nlinarith
    rw [ost_z_split hb hlt]
    congr 2
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hu', zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu']
  · refine Finset.sum_congr rfl fun u hu => ?_
    have hu' : u < qPrev a h := Finset.mem_range.mp hu
    have hu2 : u < q a h := lt_of_lt_of_le hu' (cost_qPrev_le hb h)
    have hlt : a (h + 1) * q a h + u < q a (h + 1) := by rw [q_succ]; omega
    rw [ost_z_split hb hlt]
    congr 2
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hu2, zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu2]

/-! ### Means and variances over a block identity -/

/-- `S_n(f) = ∑_{v<q_n} f(z(v))` for real `f`. -/
def ostSz (a : ℕ → ℕ) (n : ℕ) (f : ℝ → ℝ) : ℝ := ∑ v ∈ range (q a n), f (z a v)

theorem ostSz_one (a : ℕ → ℕ) (n : ℕ) : ostSz a n (fun _ => 1) = q a n := by
  simp [ostSz]

theorem ostSz_mean (hb : Bounded a A) (n : ℕ) :
    ostSz a n (fun x => x) = q a n * ostWordMean a n := by
  have := cost_q_pos_real hb n
  unfold ostSz ostWordMean
  field_simp

theorem ostSz_var (hb : Bounded a A) (n : ℕ) :
    ostSz a n (fun x => (x - ostWordMean a n) ^ 2) = q a n * ostWordVar a n := by
  have := cost_q_pos_real hb n
  unfold ostSz ostWordVar
  field_simp

theorem ostSz_centred (hb : Bounded a A) (n : ℕ) :
    ostSz a n (fun x => x - ostWordMean a n) = 0 := by
  have := ostSz_mean hb n
  unfold ostSz at *
  rw [Finset.sum_sub_distrib, this, sum_const, card_range, nsmul_eq_mul]
  ring

theorem ostWordVar_nonneg (a : ℕ → ℕ) (n : ℕ) : 0 ≤ ostWordVar a n := by
  unfold ostWordVar
  exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

theorem ostWordMean_nonneg (a : ℕ → ℕ) (n : ℕ) : 0 ≤ ostWordMean a n := by
  unfold ostWordMean
  exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- A block identity `S_n(f) = ∑_{i∈s} S_{m_i}(f(T_i + ·))`. -/
def OstBlocks (a : ℕ → ℕ) (n : ℕ) {ι : Type} (s : Finset ι) (T m : ι → ℕ) : Prop :=
  ∀ f : ℝ → ℝ, ostSz a n f = ∑ i ∈ s, ostSz a (m i) (fun x => f (T i + x))

theorem ost_blocks_card {n : ℕ} {ι : Type} {s : Finset ι} {T m : ι → ℕ}
    (hB : OstBlocks a n s T m) : (q a n : ℝ) = ∑ i ∈ s, (q a (m i) : ℝ) := by
  have := hB (fun _ => 1)
  simp only [ostSz_one] at this
  exact this

/-- Law of total mean. -/
theorem ost_blocks_mean (hb : Bounded a A) {n : ℕ} {ι : Type} {s : Finset ι} {T m : ι → ℕ}
    (hB : OstBlocks a n s T m) :
    (q a n : ℝ) * ostWordMean a n = ∑ i ∈ s, (q a (m i) : ℝ) * (T i + ostWordMean a (m i)) := by
  rw [← ostSz_mean hb, hB]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := ostSz_mean hb (m i)
  unfold ostSz at *
  rw [Finset.sum_add_distrib, h1, sum_const, card_range, nsmul_eq_mul]
  ring

/-- Law of total variance. -/
theorem ost_blocks_var (hb : Bounded a A) {n : ℕ} {ι : Type} {s : Finset ι} {T m : ι → ℕ}
    (hB : OstBlocks a n s T m) :
    (q a n : ℝ) * ostWordVar a n = ∑ i ∈ s, ((q a (m i) : ℝ) * ostWordVar a (m i) +
      (q a (m i) : ℝ) * (T i + ostWordMean a (m i) - ostWordMean a n) ^ 2) := by
  rw [← ostSz_var hb, hB]
  refine Finset.sum_congr rfl fun i _ => ?_
  set c : ℝ := T i + ostWordMean a (m i) - ostWordMean a n
  have h1 := ostSz_var hb (m i)
  have h2 := ostSz_centred hb (m i)
  have hexp : ∀ x : ℝ, ((T i : ℝ) + x - ostWordMean a n) ^ 2 =
      (x - ostWordMean a (m i)) ^ 2 + 2 * c * (x - ostWordMean a (m i)) + c ^ 2 := by
    intro x; simp only [c]; ring
  unfold ostSz at *
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h1, h2, sum_const, card_range, nsmul_eq_mul]
  ring

/-- Lower bound for the variance from two blocks of equal length whose shifts differ by one. -/
theorem ost_blocks_var_lower (hb : Bounded a A) {n : ℕ} {ι : Type} {s : Finset ι} {T m : ι → ℕ}
    (hB : OstBlocks a n s T m) {B : ℝ} (hBv : ∀ i ∈ s, B ≤ ostWordVar a (m i))
    {i₁ i₂ : ι} (h₁ : i₁ ∈ s) (h₂ : i₂ ∈ s) (hne : i₁ ≠ i₂) (hm : m i₁ = m i₂)
    (hT : T i₂ = T i₁ + 1) :
    B + (q a (m i₁) : ℝ) / (2 * q a n) ≤ ostWordVar a n := by
  classical
  have hqn := cost_q_pos_real hb n
  have htot := ost_blocks_var hb hB
  have hcard := ost_blocks_card hB
  set g : ι → ℝ := fun i => (q a (m i) : ℝ) * (T i + ostWordMean a (m i) - ostWordMean a n) ^ 2
  have hg0 : ∀ i ∈ s, 0 ≤ g i := fun i _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hpair : (q a (m i₁) : ℝ) / 2 ≤ g i₁ + g i₂ := by
    simp only [g]
    rw [← hm, hT]
    push_cast
    set x : ℝ := T i₁ + ostWordMean a (m i₁) - ostWordMean a n
    have hx : ((T i₁ : ℝ) + 1 + ostWordMean a (m i₁) - ostWordMean a n) = x + 1 := by
      simp only [x]; ring
    rw [hx]
    have hq0 : (0 : ℝ) ≤ q a (m i₁) := Nat.cast_nonneg _
    nlinarith [sq_nonneg (2 * x + 1)]
  have hsub : g i₁ + g i₂ ≤ ∑ i ∈ s, g i := by
    rw [← Finset.sum_pair hne]
    exact Finset.sum_le_sum_of_subset_of_nonneg (by
      intro i hi; simp only [mem_insert, mem_singleton] at hi; rcases hi with rfl | rfl <;> assumption)
      (fun i hi _ => hg0 i hi)
  have hV : B * q a n ≤ ∑ i ∈ s, (q a (m i) : ℝ) * ostWordVar a (m i) := by
    rw [hcard, Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hBv i hi) (Nat.cast_nonneg _)
  rw [Finset.sum_add_distrib] at htot
  rw [add_div' _ _ _ (by positivity), div_le_iff₀ (by positivity)]
  nlinarith

/-- Lower bound for the mean from one block with shift at least one. -/
theorem ost_blocks_mean_lower (hb : Bounded a A) {n : ℕ} {ι : Type} {s : Finset ι} {T m : ι → ℕ}
    (hB : OstBlocks a n s T m) {B : ℝ} (hBm : ∀ i ∈ s, B ≤ ostWordMean a (m i))
    {i₂ : ι} (h₂ : i₂ ∈ s) (hT : 1 ≤ T i₂) :
    B + (q a (m i₂) : ℝ) / q a n ≤ ostWordMean a n := by
  have hqn := cost_q_pos_real hb n
  have htot := ost_blocks_mean hb hB
  have hcard := ost_blocks_card hB
  have h1 : B * q a n + q a (m i₂) ≤ ∑ i ∈ s, (q a (m i) : ℝ) * (T i + ostWordMean a (m i)) := by
    have hsplit : ∑ i ∈ s, (q a (m i) : ℝ) * (T i + ostWordMean a (m i)) =
        ∑ i ∈ s, (q a (m i) : ℝ) * T i + ∑ i ∈ s, (q a (m i) : ℝ) * ostWordMean a (m i) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit]
    have hT1 : (q a (m i₂) : ℝ) ≤ ∑ i ∈ s, (q a (m i) : ℝ) * T i := by
      calc (q a (m i₂) : ℝ) ≤ (q a (m i₂) : ℝ) * T i₂ := by
            have : (1 : ℝ) ≤ T i₂ := by exact_mod_cast hT
            nlinarith [(Nat.cast_nonneg (q a (m i₂)) : (0 : ℝ) ≤ _)]
        _ ≤ _ := Finset.single_le_sum (f := fun i => (q a (m i) : ℝ) * T i)
            (fun i _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) h₂
    have hM : B * q a n ≤ ∑ i ∈ s, (q a (m i) : ℝ) * ostWordMean a (m i) := by
      rw [hcard, Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hBm i hi) (Nat.cast_nonneg _)
    linarith
  rw [← htot] at h1
  rw [add_div' _ _ _ (by positivity), div_le_iff₀ (by positivity)]
  linarith

/-! ### The two block families -/

/-- The enumeration by the high digit as a block identity (`h ≥ 1`):
blocks `i < a_{h+1}` (shift `i`, length `q_h`) and `i = a_{h+1}` (shift `a_{h+1}`, length
`q_{h−1}`). -/
theorem ost_blocks_one (hb : Bounded a A) {h : ℕ} (hh : 1 ≤ h) :
    OstBlocks a (h + 1) (range (a (h + 1) + 1)) (fun i => i)
      (fun i => if i < a (h + 1) then h else h - 1) := by
  intro f
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  unfold ostSz
  have hs := ost_sum_step hb (k + 1) (fun n : ℕ => f (n : ℝ))
  beta_reduce at hs
  rw [hs, Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range.mp hi, ite_true, Nat.cast_add]
  · simp only [lt_irrefl, ite_false, qPrev_succ, Nat.add_sub_cancel, Nat.cast_add]

/-- The two-step family for `a_{h+1} = 1` (`h ≥ 2`): blocks `i < a_h` (shift `i`, length
`q_{h−1}`), `i = a_h` (shift `a_h`, length `q_{h−2}`) and `i = a_h + 1` (shift `1`, length
`q_{h−1}`). -/
theorem ost_blocks_two (hb : Bounded a A) {h : ℕ} (hh : 2 ≤ h) (ha : a (h + 1) = 1) :
    OstBlocks a (h + 1) (range (a h + 2)) (fun i => if i ≤ a h then i else 1)
      (fun i => if i < a h then h - 1 else if i = a h then h - 2 else h - 1) := by
  intro f
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 2 := ⟨h - 2, by omega⟩
  unfold ostSz
  have hs2 := ost_sum_step hb (k + 2) (fun n : ℕ => f (n : ℝ))
  have hs1 := ost_sum_step hb (k + 1) (fun n : ℕ => f (n : ℝ))
  beta_reduce at hs2 hs1
  rw [ha, Finset.sum_range_one] at hs2
  simp only [zero_add] at hs2
  rw [show k + 1 + 1 = k + 2 from rfl] at hs1
  rw [hs2, hs1, Finset.sum_range_succ, Finset.sum_range_succ]
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    simp only [hi', hi'.le, ite_true, Nat.cast_add, show k + 2 - 1 = k + 1 by omega]
  · simp only [lt_irrefl, ite_false, ite_true, le_refl, qPrev_succ, Nat.cast_add,
      show k + 2 - 2 = k by omega]
  · simp only [show ¬ (a (k + 2) + 1 < a (k + 2)) by omega, show a (k + 2) + 1 ≠ a (k + 2) by omega,
      show ¬ (a (k + 2) + 1 ≤ a (k + 2)) by omega, ite_false, qPrev_succ, Nat.cast_add,
      Nat.cast_one, show k + 2 - 1 = k + 1 by omega]

/-! ### The lower bounds -/

/-- `q_{h+1} ≤ (A+1)² q_{h−1}`. -/
theorem ost_q_two_le (hb : Bounded a A) (h : ℕ) : q a (h + 2) ≤ (A + 1) ^ 2 * q a h := by
  have h1 := cost_q_succ_le hb (h + 1)
  have h2 := cost_q_succ_le hb h
  calc q a (h + 2) ≤ (A + 1) * q a (h + 1) := h1
    _ ≤ (A + 1) * ((A + 1) * q a h) := Nat.mul_le_mul_left _ h2
    _ = (A + 1) ^ 2 * q a h := by ring

/-- The gain `g = 1/(2(A+1)²)`. -/
def ostGain (A : ℕ) : ℝ := 1 / (2 * ((A : ℝ) + 1) ^ 2)

theorem ostGain_pos (A : ℕ) : 0 < ostGain A := by unfold ostGain; positivity

/-- One step of the lower bound: if `B` bounds `V_h, V_{h−1}, V_{h−2}` (resp. the means) from
below, then `V_{h+1} ≥ B + g` (resp. `M_{h+1} ≥ B + g`), for `h ≥ 2`. -/
theorem ost_step_lower (hb : Bounded a A) {h : ℕ} (hh : 2 ≤ h) (F : ℕ → ℝ)
    (hF : F = ostWordVar a ∨ F = ostWordMean a) {B : ℝ}
    (hB : B ≤ F h ∧ B ≤ F (h - 1) ∧ B ≤ F (h - 2)) :
    B + ostGain A ≤ F (h + 1) := by
  have hA1 : (1 : ℝ) ≤ (A : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) A; linarith
  have hqn := cost_q_pos_real hb (h + 1)
  rcases Nat.lt_or_ge (a (h + 1)) 2 with ha | ha
  · -- `a_{h+1} = 1`: two-step family
    have ha1 : a (h + 1) = 1 := by have := hb.pos (h + 1) (by omega); omega
    have hB2 := ost_blocks_two hb hh ha1
    have hah := hb.pos h (by omega)
    have hw : ostGain A ≤ (q a (h - 1) : ℝ) / (2 * q a (h + 1)) := by
      have hq2 : (q a (h + 1) : ℝ) ≤ ((A : ℝ) + 1) ^ 2 * q a (h - 1) := by
        have := ost_q_two_le hb (h - 1)
        rw [show h - 1 + 2 = h + 1 by omega] at this
        exact_mod_cast this
      unfold ostGain
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hmem : ∀ i ∈ range (a h + 2), B ≤ F (if i < a h then h - 1 else if i = a h then h - 2
        else h - 1) := by
      intro i _
      split_ifs
      · exact hB.2.1
      · exact hB.2.2
      · exact hB.2.1
    rcases hF with rfl | rfl
    · have := ost_blocks_var_lower hb hB2 hmem (i₁ := 0) (i₂ := a h + 1)
        (by simp) (by simp) (by omega) (by simp [show 0 < a h by omega]) (by simp)
      simp only [show 0 < a h by omega, ite_true] at this
      linarith
    · have := ost_blocks_mean_lower hb hB2 hmem (i₂ := a h + 1) (by simp) (by simp)
      simp only [show ¬ (a h + 1 < a h) by omega, show a h + 1 ≠ a h by omega, ite_false] at this
      have hw' : ostGain A ≤ (q a (h - 1) : ℝ) / q a (h + 1) := by
        refine hw.trans ?_
        apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) hqn
        linarith
      linarith
  · -- `a_{h+1} ≥ 2`: one-step family
    have hB1 := ost_blocks_one hb (h := h) (by omega)
    have hw : ostGain A ≤ (q a h : ℝ) / (2 * q a (h + 1)) := by
      have hq1 : (q a (h + 1) : ℝ) ≤ ((A : ℝ) + 1) * q a h := by
        exact_mod_cast cost_q_succ_le hb h
      have hqh := cost_q_pos_real hb h
      unfold ostGain
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hmem : ∀ i ∈ range (a (h + 1) + 1), B ≤ F (if i < a (h + 1) then h else h - 1) := by
      intro i _
      split_ifs
      · exact hB.1
      · exact hB.2.1
    rcases hF with rfl | rfl
    · have := ost_blocks_var_lower hb hB1 hmem (i₁ := 0) (i₂ := 1)
        (by simp) (by simp; omega) (by omega) (by simp [show 0 < a (h + 1) by omega,
          show 1 < a (h + 1) by omega]) (by simp)
      simp only [show 0 < a (h + 1) by omega, ite_true] at this
      linarith
    · have := ost_blocks_mean_lower hb hB1 hmem (i₂ := 1) (by simp; omega) le_rfl
      simp only [show 1 < a (h + 1) by omega, ite_true] at this
      have hw' : ostGain A ≤ (q a h : ℝ) / q a (h + 1) := by
        refine hw.trans ?_
        apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) hqn
        linarith
      linarith

/-- Paper: `cllt:o-mgf` (lower bounds): `V_n, M_n ≥ g(n − 3)/3`. -/
theorem ost_lower (hb : Bounded a A) (F : ℕ → ℝ) (hF : F = ostWordVar a ∨ F = ostWordMean a) :
    ∀ n : ℕ, ostGain A * ((n : ℝ) - 3) / 3 ≤ F n := by
  have hF0 : ∀ n, 0 ≤ F n := by
    rcases hF with rfl | rfl
    · exact ostWordVar_nonneg a
    · exact ostWordMean_nonneg a
  have hg := ostGain_pos A
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 4 with hn | hn
    · have : ((n : ℝ) - 3) ≤ 0 := by
        have : (n : ℝ) ≤ 3 := by exact_mod_cast (show n ≤ 3 by omega)
        linarith
      have := mul_nonpos_of_nonneg_of_nonpos hg.le this
      linarith [hF0 n]
    · obtain ⟨h, rfl⟩ : ∃ h, n = h + 1 := ⟨n - 1, by omega⟩
      have hB : ostGain A * ((h : ℝ) - 5) / 3 ≤ F h ∧ ostGain A * ((h : ℝ) - 5) / 3 ≤ F (h - 1) ∧
          ostGain A * ((h : ℝ) - 5) / 3 ≤ F (h - 2) := by
        have key : ∀ j, j < h + 1 → h - 2 ≤ j → ostGain A * ((h : ℝ) - 5) / 3 ≤ F j := by
          intro j hj hj2
          refine le_trans ?_ (ih j hj)
          have : (h : ℝ) - 5 ≤ (j : ℝ) - 3 := by
            have : (h : ℝ) - 2 ≤ j := by
              have : ((h - 2 : ℕ) : ℝ) ≤ j := by exact_mod_cast hj2
              rw [Nat.cast_sub (by omega)] at this; push_cast at this; linarith
            linarith
          have := mul_le_mul_of_nonneg_left this hg.le
          linarith
        exact ⟨key h (by omega) (by omega), key (h - 1) (by omega) (by omega),
          key (h - 2) (by omega) le_rfl⟩
      have := ost_step_lower hb (h := h) (by omega) F hF hB
      push_cast
      linarith

end GelfondSarnak.LocalLaws
