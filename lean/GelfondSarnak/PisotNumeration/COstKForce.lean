import GelfondSarnak.PisotNumeration.COstKMove
import GelfondSarnak.PisotNumeration.COstKOneD
import GelfondSarnak.PisotNumeration.COstKReg

/-!
# Marked Ostrowski cube: forcing the domains

Paper, Appendix `pisot.tex`, proof of Lemma `c:ostrowski-cube`: "Force `y_0` near the model
`n_*` and `z` near `f = q_m`, `m = k - D`; then the reference vertices read the patterns
`(0, a_*-1, 0)` and `(0, 1, a_*-1, 0, 0)`, and every external vertex shares the window word of
`c_i + α m_k` when that point is regular."

The `y`-word on `[k-B-1, k+B)` is the digit `a_* - 1` at `k` and the maximal (telescoping) word
`∑_{i<p} a_{m+2i+2} q_{m+2i+1} = q_{k-1} - q_m` (`D = 2p+1`); its value is
`m_k = (a_*-1) q_k + q_{k-1} - q_m`. The `z`-word is the digit `1` at `m`.

* `costkTel`, `costkWy`, `costkM`: the words and the model;
* `costk_wy_blk`, `costk_wz_blk`: they are block words;
* `costk_force_fw`: forcing and regular external offsets give the forward domain.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset MeasureTheory

variable {a : ℕ → ℕ} {A : ℕ}

/-- The maximal word with digits `a_{j+1}` at `j = m+1, m+3, …, m+2p-1`. -/
def costkTel (a : ℕ → ℕ) (m p : ℕ) (j : ℕ) : ℕ :=
  if m < j ∧ j < m + 2 * p ∧ (j - m) % 2 = 1 then a (j + 1) else 0

lemma costk_tel_value (m : ℕ) : ∀ p N, m + 2 * p ≤ N →
    ∑ j ∈ range N, costkTel a m p j * q a j + q a m = q a (m + 2 * p)
  | 0, N, _ => by
    rw [sum_eq_zero fun j _ => by unfold costkTel; rw [ite_eq_right (by omega), zero_mul]]
    simp
  | p + 1, N, hN => by
    have ih := costk_tel_value m p N (by omega)
    have hsucc : ∀ j, costkTel a m (p + 1) j * q a j =
        costkTel a m p j * q a j + if j = m + 2 * p + 1 then a (j + 1) * q a j else 0 := by
      intro j
      unfold costkTel
      by_cases hj : j = m + 2 * p + 1
      · subst hj
        rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left rfl]; ring
      · rw [ite_eq_right hj]
        by_cases h1 : m < j ∧ j < m + 2 * p ∧ (j - m) % 2 = 1
        · rw [ite_eq_left h1, ite_eq_left (by omega)]; ring
        · rw [ite_eq_right h1, ite_eq_right (by omega)]; simp
    rw [sum_congr rfl fun j _ => hsucc j, sum_add_distrib, sum_ite_eq',
      ite_eq_left (mem_range.mpr (by omega))]
    have e := q_succ (a := a) (m + 2 * p + 1)
    rw [qPrev_succ] at e
    rw [show m + 2 * (p + 1) = m + 2 * p + 1 + 1 by ring, e]
    omega

/-- The forcing word of the reference vertex `y_0`. -/
def costkWy (a : ℕ → ℕ) (k D s : ℕ) (j : ℕ) : ℕ :=
  costkTel a (k - D) ((D - 1) / 2) j + costkSingle k (s - 1) j

/-- The model `m_k = (a_* - 1) q_k + q_{k-1} - q_{k-D}`. -/
def costkM (a : ℕ → ℕ) (k D s : ℕ) : ℕ := (s - 1) * q a k + (q a (k - 1) - q a (k - D))

lemma costk_wy_zero {k D s j : ℕ} (hD : 1 ≤ D) (hDk : D ≤ k) (hj : j < k - D + 1 ∨ k + 1 ≤ j) :
    costkWy a k D s j = 0 := by
  unfold costkWy costkTel costkSingle
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

lemma costk_wy_k {k D s : ℕ} (hD : 1 ≤ D) (hDk : D ≤ k) : costkWy a k D s k = s - 1 := by
  unfold costkWy costkTel costkSingle
  rw [ite_eq_right (by omega), ite_eq_left rfl, zero_add]

lemma costk_wy_km1 {k D s : ℕ} (hD : 1 ≤ D) (hDk : D ≤ k) : costkWy a k D s (k - 1) = 0 := by
  unfold costkWy costkTel costkSingle
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

lemma costk_wy_value (hb : Bounded a A) {k D s N : ℕ} (hD : D % 2 = 1) (hDk : D ≤ k)
    (hN : k + 1 ≤ N) : value a (costkWy a k D s) N = costkM a k D s := by
  unfold value costkWy costkM
  simp only [add_mul, sum_add_distrib]
  have h1 := costk_tel_value (a := a) (k - D) ((D - 1) / 2) N (by omega)
  rw [show k - D + 2 * ((D - 1) / 2) = k - 1 by omega] at h1
  have h2 : ∑ j ∈ range N, costkSingle k (s - 1) j * q a j = (s - 1) * q a k := by
    unfold costkSingle
    simp only [ite_mul, zero_mul]
    rw [sum_ite_eq', ite_eq_left (mem_range.mpr (by omega))]
  have h3 : q a (k - D) ≤ q a (k - 1) := cost_q_mono hb (by omega)
  omega

lemma costk_wy_adm (hb : Bounded a A) {k D s : ℕ} (hD : 1 ≤ D) (hDk : D + 1 ≤ k)
    (hs : a (k + 1) = s) : Admissible a (costkWy a k D s) := by
  refine ⟨?_, fun j hj => ?_⟩
  · have : costkWy a k D s 0 = 0 := by
      unfold costkWy costkTel costkSingle
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [this]; exact hb.pos 1 le_rfl
  · have hpos := hb.pos (j + 1) (by omega)
    by_cases hjk : j = k
    · subst hjk
      have e1 : costkWy a j D s j = s - 1 := by
        unfold costkWy costkTel costkSingle
        rw [ite_eq_right (by omega), ite_eq_left rfl, zero_add]
      rw [e1, hs]
      exact ⟨Nat.sub_le _ _, fun h => by omega⟩
    · unfold costkWy costkTel costkSingle
      rw [ite_eq_right hjk, add_zero]
      by_cases h1 : k - D < j ∧ j < k - D + 2 * ((D - 1) / 2) ∧ (j - (k - D)) % 2 = 1
      · rw [ite_eq_left h1, ite_eq_right (show j - 1 ≠ k by omega), add_zero,
          ite_eq_right (by omega)]
        exact ⟨le_rfl, fun _ => rfl⟩
      · rw [ite_eq_right h1]
        exact ⟨Nat.zero_le _, fun h => by omega⟩

/-- The `y`-word is a block word on `[k-B-1, k+B)`. -/
lemma costk_wy_blk (hb : Bounded a A) {k D s B : ℕ} (hs : a (k + 1) = s) (hs1 : 1 ≤ s)
    (hD : 1 ≤ D) (hDB : D + 1 ≤ B) (hBk : B + 2 ≤ k) :
    CostkBlkWord a (k - B - 1) (k + B) (costkWy a k D s) :=
  ⟨by omega, by omega, costk_wy_adm hb (by omega) (by omega) hs,
    fun j hj => costk_wy_zero (by omega) (by omega) (by omega),
    costk_wy_zero (by omega) (by omega) (by omega)⟩

/-- The `z`-word is a block word on `[k-B-1, k+B)`. -/
lemma costk_wz_blk (hb : Bounded a A) {k D B : ℕ} (hDB : D + 1 ≤ B) (hBk : B + 2 ≤ k) :
    CostkBlkWord a (k - B - 1) (k + B) (costkSingle (k - D) 1) := by
  refine ⟨by omega, by omega, costk_single_adm hb (by omega) (hb.pos _ (by omega)),
    fun j hj => ?_, ?_⟩
  · unfold costkSingle; rw [ite_eq_right (by omega)]
  · unfold costkSingle; rw [ite_eq_right (by omega)]

/-! ### Values of forced points -/

lemma costk_split_block (hb : Bounded a A) {lo hi : ℕ} (hlh : lo ≤ hi) {Y : ℕ} (hY : Y < q a hi)
    {W : ℕ → ℕ} (hW0 : ∀ j < lo, W j = 0) (hd : ∀ j, lo ≤ j → j < hi → digit a j Y = W j) :
    Y = prefixVal a lo Y + value a W hi := by
  have h1 := cost_value_digit hb hY
  unfold value at h1 ⊢
  unfold prefixVal value
  rw [← sum_range_add_sum_Ico _ hlh] at h1 ⊢
  have h2 : ∑ j ∈ range lo, W j * q a j = 0 :=
    sum_eq_zero fun j hj => by rw [hW0 j (mem_range.mp hj), zero_mul]
  have h3 : ∑ j ∈ Ico lo hi, digit a j Y * q a j = ∑ j ∈ Ico lo hi, W j * q a j :=
    sum_congr rfl fun j hj => by
      rw [hd j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2]
  rw [h2, zero_add, ← h3]
  exact h1.symm

lemma costk_decomp (hb : Bounded a A) (N : ℕ) (x : ℝ) :
    ∃ n : ℤ, ∃ ε : ℝ, |ε| ≤ 1 / q a N ∧ x = alpha a * cellIndex a N x + ε + n := by
  obtain ⟨n, hn⟩ := costk_cell_decomp hb N x
  exact ⟨n, _, costk_mem_J_abs hb (cost_cflag_le _ _) hn, by ring⟩

lemma costk_mem_J0 (hb : Bounded a A) (L : ℕ) {ε : ℝ} (h : |ε| < t a L) : ε ∈ J a L 0 := by
  have h1 := cost_t_le_tPrev hb L
  rw [abs_lt] at h
  unfold J Jleft Jright
  split_ifs <;> constructor <;> push_cast <;> linarith

/-- A forced point: its level-`(k+B)` cell is `P + value W`, with `P < q_{k-B-1}`. -/
lemma costk_forced_value (hb : Bounded a A) {lo hi : ℕ} {W : ℕ → ℕ} (hW : CostkBlkWord a lo hi W)
    {x : ℝ} (hx : costkBlk a lo hi W x) :
    cellIndex a hi x = prefixVal a lo (cellIndex a hi x) + value a W hi ∧
      prefixVal a lo (cellIndex a hi x) < q a lo := by
  refine ⟨costk_split_block hb hW.2.1.le (cost_cellIndex_spec hb hi x).1
    (fun j hj => hW.2.2.2.1 j (Or.inl hj)) fun j h1 h2 => ?_, cost_prefixVal_lt hb _ _⟩
  rw [← cost_circDigit_eq hb h2]; exact hx j h1 h2

lemma costk_single_value {m N : ℕ} (hmN : m < N) :
    value a (costkSingle m 1) N = q a m := by
  unfold value costkSingle
  simp only [ite_mul, one_mul, zero_mul]
  rw [sum_ite_eq', ite_eq_left (mem_range.mpr hmN)]

lemma costk_eight_q (hb : Bounded a A) {k B : ℕ} (hB : 10 ≤ B) :
    2 / (q a (k + B) : ℝ) < t a (k + 3) := by
  have h1 : 1 / (2 * (q a (k + 4) : ℝ)) ≤ t a (k + 3) := cost_tPrev_ge hb (k + 4)
  have h2 := cost_q_two_pow hb (k + 4) 3
  have h3 : q a (k + 4 + 2 * 3) ≤ q a (k + B) := cost_q_mono hb (by omega)
  have h4 : (8 : ℝ) * q a (k + 4) ≤ q a (k + B) := by
    have : 2 ^ 3 * q a (k + 4) ≤ q a (k + B) := h2.trans h3
    norm_num at this; exact_mod_cast this
  have h5 := cost_q_pos_real hb (k + 4)
  have h6 := cost_q_pos_real hb (k + B)
  refine lt_of_lt_of_le ?_ h1
  rw [div_lt_div_iff₀ h6 (by positivity)]
  nlinarith

/-- Paper: c:ostrowski-cube. Forcing `y` and `z` on the block `[k-B-1, k+B)`, with regular
external points `c_i + α m_k`, gives the forward domain at the center `k`. -/
theorem costk_force_fw {ι : Type*} [Fintype ι] [DecidableEq ι] (hb : Bounded a A)
    {k s U D B : ℕ} (hU : 1 ≤ U) (hUk : U + 1 ≤ k) (hD1 : 1 ≤ D) (hD : D % 2 = 1)
    (hDB : D + 1 ≤ B) (hB : 10 ≤ B) (hBk : B + 2 ≤ k) (hs : a (k + 1) = s) (hs1 : 1 ≤ s)
    {i₀ : ι} {c : ι → ℝ} {y z : ℝ} (hc0 : c i₀ = 0)
    (hy : costkBlk a (k - B - 1) (k + B) (costkWy a k D s) y)
    (hz : costkBlk a (k - B - 1) (k + B) (costkSingle (k - D) 1) z)
    (hreg : ∀ i, i ≠ i₀ → costkReg a k U (q a (k - D) + 2 * q a (k - B)) (2 / q a (k + B))
      (c i + alpha a * costkM a k D s)) :
    costkFwPred a i₀ k s U (costkDig a z c y) := by
  obtain ⟨hYv, hΛ⟩ := costk_forced_value hb (costk_wy_blk hb hs hs1 hD1 hDB hBk) hy
  obtain ⟨hZv, hLz⟩ := costk_forced_value hb (costk_wz_blk hb hDB hBk) hz
  rw [costk_wy_value hb hD (by omega) (by omega)] at hYv
  rw [costk_single_value (by omega)] at hZv
  set Y := cellIndex a (k + B) y
  set Z := cellIndex a (k + B) z
  set Λ := prefixVal a (k - B - 1) Y
  set L := prefixVal a (k - B - 1) Z
  obtain ⟨ny, εy, hεy, hyd⟩ := costk_decomp hb (k + B) y
  obtain ⟨nz, εz, hεz, hzd⟩ := costk_decomp hb (k + B) z
  have hq2 : 2 * q a (k - B - 1) ≤ q a (k - 2) := by
    have h1 := cost_q_two_pow hb (k - B - 1) 1
    have h2 : q a (k - B - 1 + 2 * 1) ≤ q a (k - 2) := cost_q_mono hb (by omega)
    simpa using h1.trans h2
  have hqB : q a (k - B - 1) ≤ q a (k - B) := cost_q_mono hb (by omega)
  have hqD : q a (k - D) ≤ q a (k - 1) := cost_q_mono hb (by omega)
  have hv0 : costkVert z c i₀ false y = y := by unfold costkVert; simp [hc0]
  have hv1 : costkVert z c i₀ true y = y + z := by unfold costkVert; simp [hc0]
  have hqpos := cost_q_pos_real hb (k + B)
  refine ⟨⟨?_, ?_, ?_⟩, ?_, fun i hi => ?_⟩
  · simp only [costkDig]; rw [hv0, hy _ (by omega) (by omega), costk_wy_km1 hD1 (by omega)]
  · simp only [costkDig]; rw [hv0, hy _ (by omega) (by omega), costk_wy_k hD1 (by omega)]
  · simp only [costkDig]
    rw [hv0, hy _ (by omega) (by omega), costk_wy_zero hD1 (by omega) (by omega)]
  · -- the full reference vertex
    obtain ⟨hV, d1, d2, d3, d4, d5⟩ := costk_pat_full hb (show 2 ≤ k by omega) hs hs1
      (P := Λ + L) (by omega)
    set V := Λ + L + 1 * q a (k - 1) + (s - 1) * q a k
    have hYZ : Y + Z = V := by
      simp only [V]; unfold costkM at hYv; omega
    have hV3 : V < q a (k + 3) := lt_of_lt_of_le hV (cost_q_mono hb (by omega))
    have hcf : cflag a (k + 3) V = 0 := by
      unfold cflag; rw [ite_eq_right (by omega), ite_eq_left (by rw [show k + 3 - 1 = k + 2 by omega]; exact d5)]
    have hcell : cellIndex a (k + 3) (y + z) = V := by
      refine cost_cellIndex_eq hb hV3 ⟨ny + nz, ?_⟩
      rw [hcf]
      refine costk_mem_J0 hb _ ?_
      have hε : |εy + εz| ≤ 2 / q a (k + B) := by
        refine (abs_add_le _ _).trans ?_
        rw [show (2 : ℝ) / q a (k + B) = 1 / q a (k + B) + 1 / q a (k + B) by ring]
        exact add_le_add hεy hεz
      have e : y + z - alpha a * V - ((ny + nz : ℤ) : ℝ) = εy + εz := by
        have : (V : ℝ) = Y + Z := by exact_mod_cast hYZ.symm
        rw [this]; push_cast; rw [hyd, hzd]; ring
      rw [e]
      exact lt_of_le_of_lt hε (costk_eight_q hb hB)
    have hdz : ∀ j, j < k + 3 → costkDig a z c y i₀ true j = digit a j V := fun j hj => by
      simp only [costkDig]; rw [hv1, cost_circDigit_eq hb hj, hcell]
    exact ⟨by rw [hdz _ (by omega), d1], by rw [hdz _ (by omega), d2],
      by rw [hdz _ (by omega), d3], by rw [hdz _ (by omega), d4], by rw [hdz _ (by omega), d5]⟩
  · -- the external vertices
    set w := c i + alpha a * costkM a k D s
    have hR : costkReg a k U (0 + (q a (k - D) + 2 * q a (k - B))) (0 + 2 / q a (k + B)) w := by
      rw [zero_add, zero_add]; exact hreg i hi
    have hx0 : costkVert z c i false y = w + alpha a * ((Λ : ℤ) : ℝ) + εy + ny := by
      unfold costkVert; simp only [Bool.false_eq_true, ite_false, add_zero, w]
      rw [hyd]
      have : (Y : ℝ) = Λ + costkM a k D s := by exact_mod_cast hYv
      rw [this]; push_cast; ring
    have hx1 : costkVert z c i true y =
        w + alpha a * (((Λ + L + q a (k - D) : ℕ) : ℤ) : ℝ) + (εy + εz) + ((ny + nz : ℤ) : ℝ) := by
      unfold costkVert; simp only [ite_true, w]
      rw [hyd, hzd]
      have h1 : (Y : ℝ) = Λ + costkM a k D s := by exact_mod_cast hYv
      have h2 : (Z : ℝ) = L + q a (k - D) := by exact_mod_cast hZv
      rw [h1, h2]; push_cast; ring
    have hg0 : |((Λ : ℤ))| < ((q a (k - D) + 2 * q a (k - B) : ℕ) : ℤ) := by
      rw [abs_of_nonneg (by positivity)]; push_cast; omega
    have hg1 : |(((Λ + L + q a (k - D) : ℕ) : ℤ))| < ((q a (k - D) + 2 * q a (k - B) : ℕ) : ℤ) := by
      rw [abs_of_nonneg (by positivity)]; push_cast; omega
    have hε1 : |εy + εz| ≤ 2 / q a (k + B) := by
      refine (abs_add_le _ _).trans ?_
      rw [show (2 : ℝ) / q a (k + B) = 1 / q a (k + B) + 1 / q a (k + B) by ring]
      exact add_le_add hεy hεz
    have hε0 : |εy| ≤ 2 / q a (k + B) := hεy.trans (by
      rw [div_le_div_iff₀ hqpos hqpos]; linarith)
    have hw0 : ∀ j, k - U ≤ j → j < k + U →
        costkDig a z c y i false j = digit a j (cellIndex a (k + U) w) := fun j h1 h2 => by
      simp only [costkDig]; rw [hx0]
      exact costk_reg_window hb hU hUk hR (by exact_mod_cast hg0) hε0 le_rfl ny h1 h2
    have hw1 : ∀ j, k - U ≤ j → j < k + U →
        costkDig a z c y i true j = digit a j (cellIndex a (k + U) w) := fun j h1 h2 => by
      simp only [costkDig]; rw [hx1]
      exact costk_reg_window hb hU hUk hR (by exact_mod_cast hg1) hε1 le_rfl (ny + nz) h1 h2
    refine ⟨fun j h1 h2 => by rw [hw0 j h1 h2, hw1 j h1 h2], ?_⟩
    obtain ⟨W, hW⟩ := (hreg i hi).2.2.2
    exact ⟨W, (costk_adm_congr (by omega) fun j h1 h2 => hw0 j h1 h2).mpr hW⟩

end GelfondSarnak.PisotNumeration.COst
