import GelfondSarnak.PisotNumeration.COstKForce
import GelfondSarnak.PisotNumeration.COstKDev

/-!
# Marked Ostrowski cube: good centers of an external offset

Paper, Appendix `pisot.tex`, proof of Lemma `c:ostrowski-cube`: "A center `k` is good for the
offset `c_i` if `c_i + α m_k` is regular. This depends, up to a more robust regularity, only on
the digits of `c_i` on the block `[k-B, k+B)`." The block-determined good event makes the bad
events at separated centers almost independent (`costk_dev_law`).

* `costkGoodCell`, `costkBad`: the good cells and the (closed) set of bad cells;
* `costk_good_reg`: a good cell gives a regular point;
* `costk_bad_vol`: the Haar measure of the bad cells;
* `costk_tau_le`: the uniform bound `34 · 2^{-e}` for the parameters `U = 2e+4`,
  `D = 2U+1`, `B = 4U`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset MeasureTheory

variable {a : ℕ → ℕ} {A : ℕ}

/-- The level-`(k+B)` cell `u` of an external offset is good at the center `k`. -/
def costkGoodCell (a : ℕ → ℕ) (k U D B s : ℕ) (u : ℕ) : Prop :=
  ∀ x' : ℝ, (∀ j, k - B ≤ j → j < k + B → circDigit a j x' = digit a j u) →
    costkReg a k U (q a (k - D) + 2 * q a (k - B)) (2 / q a (k + B))
      (x' + alpha a * costkM a k D s)

open Classical in
/-- The bad level-`(k+B)` cells. -/
def costkBad (a : ℕ → ℕ) (k U D B s : ℕ) : Finset ℕ :=
  (range (q a (k + B))).filter fun u => ¬ costkGoodCell a k U D B s u

lemma costk_bad_closed (k U D B s : ℕ) : CostkClosed a (k - B) (k + B) (costkBad a k U D B s) := by
  classical
  refine ⟨filter_subset _ _, fun u hu u' hu' hd => ?_⟩
  simp only [costkBad, mem_filter, mem_range] at hu ⊢
  refine ⟨hu', fun hg => hu.2 fun x' hx' => hg x' fun j h1 h2 => ?_⟩
  rw [hx' j h1 h2, hd j h1]

lemma costk_good_reg (hb : Bounded a A) {k U D B s : ℕ} {x : ℝ}
    (hx : cellIndex a (k + B) x ∉ costkBad a k U D B s) :
    costkReg a k U (q a (k - D) + 2 * q a (k - B)) (2 / q a (k + B))
      (x + alpha a * costkM a k D s) := by
  classical
  simp only [costkBad, mem_filter, mem_range, not_and, not_not] at hx
  exact hx (cost_cellIndex_spec hb _ x).1 x fun j _ h2 => cost_circDigit_eq hb h2 x

/-! ### Measurability and periodicity of regularity -/

lemma costk_margin_measurable (hb : Bounded a A) (L : ℕ) (δ : ℝ) :
    MeasurableSet {w | costkMargin a L δ w} := by
  have : {w | costkMargin a L δ w} = ⋃ u : ℕ, (cellIndex a L ⁻¹' {u}) ∩ ⋃ n : ℤ,
      (fun w : ℝ => w - alpha a * u - n) ⁻¹'
        Set.Ico (Jleft a L (cflag a L u) + δ) (Jright a L (cflag a L u) - δ) := by
    ext w
    simp only [costkMargin, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun ⟨n, hn⟩ => ⟨_, rfl, n, hn⟩, fun ⟨u, hu, n, hn⟩ => ⟨n, hu ▸ hn⟩⟩
  rw [this]
  exact MeasurableSet.iUnion fun u => ((costk_cellIndex_measurable hb L)
    (measurableSet_singleton u)).inter (MeasurableSet.iUnion fun n =>
      measurableSet_Ico.preimage (by fun_prop))

lemma costk_reg_measurable (hb : Bounded a A) (k U S : ℕ) (δ : ℝ) :
    MeasurableSet {w | costkReg a k U S δ w} := by
  have : {w | costkReg a k U S δ w} =
      cellIndex a (k + U) ⁻¹' {v | S ≤ prefixVal a (k - U) v ∧
        prefixVal a (k - U) v + S ≤ lowerCount a (k - U) v ∧
        ∃ W, costkAdm a k (k - U) (k + U) (fun j => digit a j v) W} ∩
      {w | costkMargin a (k + U) δ w} := by
    ext w; simp only [costkReg, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]; tauto
  rw [this]
  exact ((costk_cellIndex_measurable hb _) (Set.to_countable _).measurableSet).inter
    (costk_margin_measurable hb _ _)

lemma costk_reg_periodic (hb : Bounded a A) (k U S : ℕ) (δ w : ℝ) :
    costkReg a k U S δ (w + 1) ↔ costkReg a k U S δ w := by
  have hc : cellIndex a (k + U) (w + 1) = cellIndex a (k + U) w := by
    have := costk_cellIndex_add_int (a := a) hb (k + U) w 1; simpa using this
  have hm : costkMargin a (k + U) δ (w + 1) ↔ costkMargin a (k + U) δ w := by
    unfold costkMargin; rw [hc]
    constructor
    · rintro ⟨n, hn⟩; exact ⟨n - 1, by push_cast; convert hn using 1; ring⟩
    · rintro ⟨n, hn⟩; exact ⟨n + 1, by push_cast; convert hn using 1; ring⟩
  unfold costkReg; rw [hc, hm]

/-! ### The Haar measure of the bad cells -/

/-- Paper: c:ostrowski-cube. Bad cells come from non-robustly-regular points. -/
lemma costk_bad_sub (hb : Bounded a A) {k U D B s : ℕ} (hU : 1 ≤ U) (hUk : U + 1 ≤ k) :
    {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ cellIndex a (k + B) x ∈ costkBad a k U D B s} ⊆
      {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ ¬ costkReg a k U (q a (k - D) + 2 * q a (k - B) + q a (k - B))
        (2 / q a (k + B) + 2 / q a (k + B)) (x + alpha a * costkM a k D s)} := by
  classical
  rintro x ⟨hx0, hx⟩
  refine ⟨hx0, fun hR => ?_⟩
  simp only [costkBad, mem_filter, mem_range] at hx
  refine hx.2 fun x' hx' => ?_
  have hu := (cost_cellIndex_spec hb (k + B) x).1
  have hu' := (cost_cellIndex_spec hb (k + B) x').1
  have hd : ∀ j, k - B ≤ j → digit a j (cellIndex a (k + B) x') = digit a j (cellIndex a (k + B) x) := fun j hj => by
    by_cases hj2 : j < k + B
    · rw [← cost_circDigit_eq hb hj2, hx' j hj hj2]
    · rw [cost_digit_ge hb hu' (by omega), cost_digit_ge hb hu (by omega)]
  have hup := costk_upper_eq hb hu' hu hd
  have hP := costk_prefix_le hb (k - B) (cellIndex a (k + B) x)
  have hP' := costk_prefix_le hb (k - B) (cellIndex a (k + B) x')
  have hPl := cost_prefixVal_lt hb (k - B) (cellIndex a (k + B) x)
  have hPl' := cost_prefixVal_lt hb (k - B) (cellIndex a (k + B) x')
  obtain ⟨n, ε, hε, hxd⟩ := costk_decomp hb (k + B) x
  obtain ⟨n', ε', hε', hxd'⟩ := costk_decomp hb (k + B) x'
  have hg : |(((cellIndex a (k + B) x') : ℤ) - (cellIndex a (k + B) x))| < (q a (k - B) : ℤ) := by rw [abs_lt]; constructor <;> omega
  have hε2 : |ε' - ε| ≤ 2 / q a (k + B) := by
    refine (abs_sub _ _).trans ?_
    rw [show (2 : ℝ) / q a (k + B) = 1 / q a (k + B) + 1 / q a (k + B) by ring]
    exact add_le_add hε' hε
  have hδ : (0 : ℝ) ≤ 2 / q a (k + B) := by have := cost_q_pos_real hb (k + B); positivity
  have := (costk_reg_shift hb hU hUk hR hg hε2 hδ (n' - n)).2.2
  convert this using 1
  push_cast; linear_combination hxd' - hxd

/-- Paper: c:ostrowski-cube. The Haar measure of the bad cells at a center. -/
theorem costk_bad_vol (hb : Bounded a A) {k U D B s : ℕ} (hU : 1 ≤ U) (hUk : U + 1 ≤ k)
    (hq4 : 4 ≤ q a (k + B)) :
    volume {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ cellIndex a (k + B) x ∈ costkBad a k U D B s} ≤
      ENNReal.ofReal (4 * ((q a (k - D) + 3 * q a (k - B) : ℕ) : ℝ) / qPrev a (k - U) +
        2 * (4 / q a (k + B)) * q a (k + U) + 4 * (q a k + 1) / qPrev a (k + U - 1) +
        2 * t a k * q a (k - U + 1)) := by
  refine (measure_mono (costk_bad_sub hb hU hUk)).trans ?_
  rw [costk_vol_translate (P := fun w => ¬ costkReg a k U _ _ w)
    (costk_reg_measurable hb _ _ _ _).compl
    (fun w => not_congr (costk_reg_periodic hb _ _ _ _ w))]
  have hq : (4 : ℝ) ≤ q a (k + B) := by exact_mod_cast hq4
  have hδ0 : (0 : ℝ) ≤ 2 / q a (k + B) + 2 / q a (k + B) := by positivity
  have hδ1 : 2 / (q a (k + B) : ℝ) + 2 / q a (k + B) ≤ 1 := by
    rw [← add_div, div_le_one (by linarith)]; linarith
  refine (costk_reg_fail hb hU hUk hδ0 hδ1).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  push_cast; ring

/-! ### The uniform bound -/

lemma costk_q_gap (hb : Bounded a A) {j j' e : ℕ} (h : j + 2 * e ≤ j') :
    (2 : ℝ) ^ e * q a j ≤ q a j' := by
  have h1 := cost_q_two_pow hb j e
  have h2 : q a (j + 2 * e) ≤ q a j' := cost_q_mono hb h
  exact_mod_cast h1.trans h2

lemma costk_q_four (hb : Bounded a A) {j : ℕ} (hj : 4 ≤ j) : 4 ≤ q a j := by
  have h := costk_q_gap hb (j := 0) (e := 2) (j' := j) (by omega)
  have h0 : q a 0 = 1 := rfl
  rw [h0] at h
  have : (4 : ℝ) ≤ q a j := by norm_num at h; exact_mod_cast h
  exact_mod_cast this

lemma costk_ratio_le (hb : Bounded a A) {j j' e : ℕ} (h : j + 2 * e ≤ j') :
    (q a j : ℝ) / q a j' ≤ 1 / 2 ^ e := by
  have h1 := costk_q_gap hb h
  have h2 := cost_q_pos_real hb j'
  rw [div_le_div_iff₀ h2 (by positivity)]
  linarith

/-- Paper: c:ostrowski-cube. For `U = 2e+4`, `D = 2U+1`, `B = 4U` the Haar measure of the bad
cells at every center is at most `34 / 2^e`. -/
theorem costk_tau_le (hb : Bounded a A) {k e : ℕ} (hk : 4 * (2 * e + 4) + 2 ≤ k) :
    4 * ((q a (k - (2 * (2 * e + 4) + 1)) + 3 * q a (k - 4 * (2 * e + 4)) : ℕ) : ℝ) /
        qPrev a (k - (2 * e + 4)) +
      2 * (4 / q a (k + 4 * (2 * e + 4))) * q a (k + (2 * e + 4)) +
      4 * (q a k + 1) / qPrev a (k + (2 * e + 4) - 1) +
      2 * t a k * q a (k - (2 * e + 4) + 1) ≤ 34 / 2 ^ e := by
  set U := 2 * e + 4
  have hp1 : qPrev a (k - U) = q a (k - U - 1) := by
    obtain ⟨m, hm⟩ : ∃ m, k - U = m + 1 := ⟨k - U - 1, by omega⟩
    rw [hm, qPrev_succ, Nat.add_sub_cancel]
  have hp2 : qPrev a (k + U - 1) = q a (k + U - 2) := by
    obtain ⟨m, hm⟩ : ∃ m, k + U - 1 = m + 1 := ⟨k + U - 2, by omega⟩
    rw [hm, qPrev_succ, show k + U - 2 = m by omega]
  rw [hp1, hp2]
  have r1 := costk_ratio_le hb (j := k - (2 * U + 1)) (j' := k - U - 1) (e := e) (by omega)
  have r2 := costk_ratio_le hb (j := k - 4 * U) (j' := k - U - 1) (e := e) (by omega)
  have r3 := costk_ratio_le hb (j := k + U) (j' := k + 4 * U) (e := e) (by omega)
  have r4 := costk_ratio_le hb (j := k) (j' := k + U - 2) (e := e) (by omega)
  have r5 := costk_ratio_le hb (j := k - U + 1) (j' := k) (e := e) (by omega)
  have ht := cost_t_le_inv_q hb k
  have ht0 := cost_t_pos hb k
  have hqk := cost_q_pos_real hb k
  have hqk1 : (1 : ℝ) ≤ q a k := by exact_mod_cast cost_q_pos hb k
  have q1 := cost_q_pos_real hb (k - U - 1)
  have q3 := cost_q_pos_real hb (k + 4 * U)
  have q4 := cost_q_pos_real hb (k + U - 2)
  have q5 := cost_q_pos_real hb (k - U + 1)
  have he : (0 : ℝ) < 2 ^ e := by positivity
  push_cast
  have t1 : 4 * ((q a (k - (2 * U + 1)) : ℝ) + 3 * q a (k - 4 * U)) / q a (k - U - 1) ≤
      16 / 2 ^ e := by
    rw [mul_div_assoc, add_div, mul_div_assoc]
    calc 4 * ((q a (k - (2 * U + 1)) : ℝ) / q a (k - U - 1) +
          3 * (q a (k - 4 * U) / q a (k - U - 1))) ≤ 4 * (1 / 2 ^ e + 3 * (1 / 2 ^ e)) := by
          gcongr
      _ = 16 / 2 ^ e := by ring
  have t2 : 2 * (4 / (q a (k + 4 * U) : ℝ)) * q a (k + U) ≤ 8 / 2 ^ e := by
    calc 2 * (4 / (q a (k + 4 * U) : ℝ)) * q a (k + U) =
        8 * (q a (k + U) / q a (k + 4 * U)) := by ring
      _ ≤ 8 * (1 / 2 ^ e) := by gcongr
      _ = 8 / 2 ^ e := by ring
  have t3 : 4 * ((q a k : ℝ) + 1) / q a (k + U - 2) ≤ 8 / 2 ^ e := by
    calc 4 * ((q a k : ℝ) + 1) / q a (k + U - 2) ≤ 8 * (q a k / q a (k + U - 2)) := by
          rw [mul_div_assoc', div_le_div_iff₀ q4 q4]; nlinarith
      _ ≤ 8 * (1 / 2 ^ e) := by gcongr
      _ = 8 / 2 ^ e := by ring
  have t4 : 2 * t a k * q a (k - U + 1) ≤ 2 / 2 ^ e := by
    calc 2 * t a k * q a (k - U + 1) ≤ 2 * (1 / q a k) * q a (k - U + 1) := by gcongr
      _ = 2 * (q a (k - U + 1) / q a k) := by ring
      _ ≤ 2 * (1 / 2 ^ e) := by gcongr
      _ = 2 / 2 ^ e := by ring
  have : (34 : ℝ) / 2 ^ e = 16 / 2 ^ e + 8 / 2 ^ e + 8 / 2 ^ e + 2 / 2 ^ e := by ring
  rw [this]
  linarith

end GelfondSarnak.PisotNumeration.COst
