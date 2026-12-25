import GelfondSarnak.PisotNumeration.COstKCount
import GelfondSarnak.PisotNumeration.COstKCirc
import GelfondSarnak.PisotNumeration.COstKOrbit

/-!
# Marked Ostrowski cube: regular external offsets

Paper, Appendix `pisot.tex`, proof of Lemma `c:ostrowski-cube`: "At an external stream use one
common admissible word and change at every vertex." An external point `w` is *regular* at the
center `k` (window `[k-U, k+U)`) if its prefix below the window has room `S` on both sides, it
lies at distance `δ` inside its cell, and its window word admits the change `+q_k`. Then every
point `w + α g + ε` (`|g| < S`, `|ε| ≤ δ`) has the same window word.

* `costkMargin`, `costkReg`;
* `costk_reg_shift`: regularity is robust;
* `costk_margin_fail`, `costk_reg_fail`: the Haar measure of non-regular points;
* `costk_vol_translate`: Haar measure of periodic sets is translation invariant.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset MeasureTheory

variable {a : ℕ → ℕ} {A : ℕ}

/-- `w` lies at distance at least `δ` inside its level-`L` cell. -/
def costkMargin (a : ℕ → ℕ) (L : ℕ) (δ w : ℝ) : Prop :=
  ∃ n : ℤ, w - alpha a * cellIndex a L w - n ∈
    Set.Ico (Jleft a L (cflag a L (cellIndex a L w)) + δ)
      (Jright a L (cflag a L (cellIndex a L w)) - δ)

/-- Paper: c:ostrowski-cube. Regularity of an external point at the center `k`. -/
def costkReg (a : ℕ → ℕ) (k U S : ℕ) (δ w : ℝ) : Prop :=
  S ≤ prefixVal a (k - U) (cellIndex a (k + U) w) ∧
    prefixVal a (k - U) (cellIndex a (k + U) w) + S ≤
      lowerCount a (k - U) (cellIndex a (k + U) w) ∧
    costkMargin a (k + U) δ w ∧
    ∃ W, costkAdm a k (k - U) (k + U) (fun j => digit a j (cellIndex a (k + U) w)) W

/-- Paper: c:ostrowski-cube. Regularity is robust: `w' = w + α g + ε + m` with `|g| < S'`,
`|ε| ≤ δ'` lies in the cell `v + g`, has the window word of `w`, and is regular with `(S, δ)`. -/
lemma costk_reg_shift (hb : Bounded a A) {k U S S' : ℕ} {δ δ' : ℝ} (hU : 1 ≤ U) (hk : U + 1 ≤ k)
    {w : ℝ} (hR : costkReg a k U (S + S') (δ + δ') w) {g : ℤ} (hg : |g| < S') {ε : ℝ}
    (hε : |ε| ≤ δ') (hδ : 0 ≤ δ) (m : ℤ) :
    ((cellIndex a (k + U) (w + alpha a * g + ε + m) : ℤ) = cellIndex a (k + U) w + g) ∧
    (∀ j, k - U ≤ j → digit a j (cellIndex a (k + U) (w + alpha a * g + ε + m)) =
      digit a j (cellIndex a (k + U) w)) ∧
    costkReg a k U S δ (w + alpha a * g + ε + m) := by
  obtain ⟨hR1, hR2, ⟨n, hn1, hn2⟩, W, hW⟩ := hR
  set v := cellIndex a (k + U) w with hvdef
  set P := prefixVal a (k - U) v
  have hv : v < q a (k + U) := (cost_cellIndex_spec hb _ w).1
  have hPv : P ≤ v := costk_prefix_le hb _ v
  have hg' : -(S' : ℤ) < g ∧ g < S' := abs_lt.mp hg
  set L : ℕ := (((P : ℤ) + g).toNat)
  have hL : (L : ℤ) = P + g := Int.toNat_of_nonneg (by omega)
  have hLR : L < lowerCount a (k - U) v := by omega
  obtain ⟨hv'1, hv'2⟩ := costk_fiber hb (show 1 ≤ k - U by omega) (show k - U ≤ k + U by omega)
    hv hLR
  have hpre' := costk_fiber_prefix hb (show 1 ≤ k - U by omega) (show k - U ≤ k + U by omega)
    hv hLR
  set v' := v - P + L
  have hv'z : (v' : ℤ) = v + g := by
    simp only [v']; push_cast [Nat.cast_sub hPv]; omega
  have hdig : ∀ j, k - U ≤ j → digit a j v' = digit a j v := fun j hj => by
    rw [hv'2 j, ite_eq_right (by omega)]
  have hcf : cflag a (k + U) v' = cflag a (k + U) v :=
    costk_cflag_eq_of_digit (hdig _ (by omega))
  have hcell : cellIndex a (k + U) (w + alpha a * g + ε + m) = v' := by
    refine costk_cell_shift hb hv'1 hcf (x := w) (n := n) (m := m) (δ := δ') ⟨by linarith, by linarith⟩ hε ?_
    have : ((v' : ℝ) - v) = g := by exact_mod_cast (by omega : (v' : ℤ) - v = g)
    rw [this]
  refine ⟨by rw [hcell, hv'z], fun j hj => by rw [hcell, hdig j hj], ?_⟩
  rw [costkReg, hcell, hpre', costk_lowerCount_congr (hdig _ le_rfl)]
  refine ⟨by omega, by omega, ⟨n + m, ?_⟩, W, ?_⟩
  · rw [hcell, hcf]
    have : alpha a * (v' : ℝ) = alpha a * v + alpha a * g := by
      rw [← mul_add]; congr 1; exact_mod_cast hv'z
    rw [this, abs_le] at *
    constructor <;> push_cast <;> linarith [hε.1, hε.2]
  · exact (costk_adm_congr (by omega) fun j h1 _ => hdig j h1).mpr hW

/-- The window circle digits of a shifted regular point are those of `w`. -/
lemma costk_reg_window (hb : Bounded a A) {k U S S' : ℕ} {δ δ' : ℝ} (hU : 1 ≤ U) (hk : U + 1 ≤ k)
    {w : ℝ} (hR : costkReg a k U (S + S') (δ + δ') w) {g : ℤ} (hg : |g| < S') {ε : ℝ}
    (hε : |ε| ≤ δ') (hδ : 0 ≤ δ) (m : ℤ) {j : ℕ} (hj1 : k - U ≤ j) (hj2 : j < k + U) :
    circDigit a j (w + alpha a * g + ε + m) = digit a j (cellIndex a (k + U) w) := by
  rw [cost_circDigit_eq hb hj2, (costk_reg_shift hb hU hk hR hg hε hδ m).2.1 j hj1]

/-! ### Failure measures -/

/-- Paper: c:ostrowski-cube. Points within `δ` of an end of their level-`L` cell have Haar
measure at most `2 δ q_L`. -/
lemma costk_margin_fail (hb : Bounded a A) (L : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    volume {w | w ∈ Set.Ico (0 : ℝ) 1 ∧ ¬ costkMargin a L δ w} ≤
      ENNReal.ofReal (2 * δ * q a L) := by
  set Per : ℝ → ℝ → ℝ → Set ℝ := fun c l r =>
    {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ n : ℤ, x - c - n ∈ Set.Ico l r}
  have hsub : {w | w ∈ Set.Ico (0 : ℝ) 1 ∧ ¬ costkMargin a L δ w} ⊆
      ⋃ u ∈ range (q a L), (Per (alpha a * u) (Jleft a L (cflag a L u))
        (Jleft a L (cflag a L u) + δ) ∪
        Per (alpha a * u) (Jright a L (cflag a L u) - δ) (Jright a L (cflag a L u))) := by
    rintro w ⟨hw0, hw⟩
    obtain ⟨hu, n, hn1, hn2⟩ := cost_cellIndex_spec hb L w
    simp only [Set.mem_iUnion, mem_range, exists_prop]
    refine ⟨_, hu, ?_⟩
    by_cases h1 : w - alpha a * cellIndex a L w - n < Jleft a L (cflag a L (cellIndex a L w)) + δ
    · exact Or.inl ⟨hw0, n, hn1, h1⟩
    · refine Or.inr ⟨hw0, n, ?_, hn2⟩
      by_contra h2
      exact hw ⟨n, by push Not at h1; exact h1, by push Not at h2; exact h2⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have hJ : ∀ u, Jright a L (cflag a L u) - Jleft a L (cflag a L u) ≤ 1 := fun u =>
    cost_J_len hb L u
  calc ∑ u ∈ range (q a L), volume (Per (alpha a * u) (Jleft a L (cflag a L u))
        (Jleft a L (cflag a L u) + δ) ∪
        Per (alpha a * u) (Jright a L (cflag a L u) - δ) (Jright a L (cflag a L u)))
      ≤ ∑ u ∈ range (q a L), ENNReal.ofReal (2 * δ) := by
        refine sum_le_sum fun u _ => (measure_union_le _ _).trans ?_
        rw [cost_periodic_Ico_volume _ _ _ (by linarith) (by linarith),
          cost_periodic_Ico_volume _ _ _ (by linarith) (by linarith),
          ← ENNReal.ofReal_add (by linarith) (by linarith)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    _ = ENNReal.ofReal (2 * δ * q a L) := by
        rw [sum_const, card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

lemma costk_abs_e (hb : Bounded a A) (k : ℕ) : |e a k| = t a k := by
  have h : |t a k| = |e a k| := by
    unfold t; rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [← h, abs_of_pos (cost_t_pos hb k)]

lemma costk_alpha_q (k : ℕ) : alpha a * q a k = e a k + (p a k : ℤ) := by
  unfold e; push_cast; ring

/-- Paper: c:ostrowski-cube. The window word admits `+q_k` if the prefix below `k+U-1` has room
`q_k` and the point lies at distance `t_k` inside its level-`(k-U+1)` cell. -/
lemma costk_adm_of_room (hb : Bounded a A) {k U : ℕ} (hU : 1 ≤ U) (hk : U + 1 ≤ k) {w : ℝ}
    (h1 : prefixVal a (k + U - 1) (cellIndex a (k + U) w) + q a k <
      lowerCount a (k + U - 1) (cellIndex a (k + U) w))
    (h2 : costkMargin a (k - U + 1) (t a k) w) :
    ∃ W, costkAdm a k (k - U) (k + U) (fun j => digit a j (cellIndex a (k + U) w)) W := by
  have hpw := costk_cellIndex_prefix' hb (show k - U + 1 ≤ k + U by omega) w
  obtain ⟨hv, n, hn⟩ := cost_cellIndex_spec hb (k + U) w
  generalize hvdef : cellIndex a (k + U) w = v at hv hn h1 hpw ⊢
  obtain ⟨hv1, hv2⟩ := costk_room hb (show 1 ≤ k + U - 1 by omega) (show k + U - 1 ≤ k + U by omega)
    hv h1
  have hcf : cflag a (k + U) (v + q a k) = cflag a (k + U) v :=
    costk_cflag_eq_of_digit (hv2 _ le_rfl)
  have hcell : cellIndex a (k + U) (w + alpha a * q a k) = v + q a k := by
    refine costk_cell_shift hb hv1 hcf (x := w) (n := n) (m := 0) (δ := 0) (ε := 0)
      ⟨by simpa using hn.1, by simpa using hn.2⟩ (by simp) (by push_cast; ring)
  have hlo : cellIndex a (k - U + 1) (w + alpha a * q a k) = cellIndex a (k - U + 1) w := by
    obtain ⟨n', hn'⟩ := h2
    refine costk_cell_shift hb (cost_cellIndex_spec hb _ w).1 rfl (x := w) (n := n')
      (m := (p a k : ℤ)) (δ := t a k) (ε := e a k) hn' (costk_abs_e hb k).le ?_
    rw [costk_alpha_q]; ring
  have hpre : prefixVal a (k - U + 1) (v + q a k) = prefixVal a (k - U + 1) v := by
    rw [← hcell, ← costk_cellIndex_prefix' hb (show k - U + 1 ≤ k + U by omega), hlo, hpw]
  have hlow : ∀ j, j < k - U + 1 → digit a j (v + q a k) = digit a j v := fun j hj => by
    have e1 := cost_digit_prefixVal hb (k - U + 1) (v + q a k) j
    have e2 := cost_digit_prefixVal hb (k - U + 1) v j
    rw [ite_eq_left hj] at e1 e2
    rw [← e1, ← e2, hpre]
  refine ⟨fun j => digit a j (v + q a k), cost_digit_adm hb _, hlow _ (by omega),
    hv2 _ (by omega), ?_⟩
  have s1 := cost_value_digit hb hv1
  have s2 := cost_value_digit hb hv
  unfold value at s1 s2
  rw [← sum_range_add_sum_Ico _ (show k - U ≤ k + U by omega)] at s1 s2
  have s3 : ∑ j ∈ range (k - U), digit a j (v + q a k) * q a j =
      ∑ j ∈ range (k - U), digit a j v * q a j :=
    sum_congr rfl fun j hj => by rw [hlow j (by simp at hj; omega)]
  beta_reduce at s1 s2 ⊢
  omega

/-- Paper: c:ostrowski-cube. The Haar measure of non-regular points. -/
theorem costk_reg_fail (hb : Bounded a A) {k U S : ℕ} {δ : ℝ} (hU : 1 ≤ U) (hk : U + 1 ≤ k)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    volume {w | w ∈ Set.Ico (0 : ℝ) 1 ∧ ¬ costkReg a k U S δ w} ≤
      ENNReal.ofReal (4 * S / qPrev a (k - U) + 2 * δ * q a (k + U) +
        4 * (q a k + 1) / qPrev a (k + U - 1) + 2 * t a k * q a (k - U + 1)) := by
  set 𝒱₁ := (range (q a (k + U))).filter fun u => prefixVal a (k - U) u < S ∨
    lowerCount a (k - U) u < prefixVal a (k - U) u + S
  set 𝒱₃ := (range (q a (k + U))).filter fun u => prefixVal a ((k + U) - 1) u < q a k + 1 ∨
    lowerCount a ((k + U) - 1) u < prefixVal a ((k + U) - 1) u + (q a k + 1)
  set A₁ := {w | w ∈ Set.Ico (0 : ℝ) 1 ∧ cellIndex a (k + U) w ∈ 𝒱₁}
  set A₂ := {w | w ∈ Set.Ico (0 : ℝ) 1 ∧ ¬ costkMargin a (k + U) δ w}
  set A₃ := {w | w ∈ Set.Ico (0 : ℝ) 1 ∧ cellIndex a (k + U) w ∈ 𝒱₃}
  set A₄ := {w | w ∈ Set.Ico (0 : ℝ) 1 ∧ ¬ costkMargin a (k - U + 1) (t a k) w}
  have hsub : {w | w ∈ Set.Ico (0 : ℝ) 1 ∧ ¬ costkReg a k U S δ w} ⊆ A₁ ∪ A₂ ∪ A₃ ∪ A₄ := by
    rintro w ⟨hw0, hw⟩
    have hv := (cost_cellIndex_spec hb (k + U) w).1
    by_contra hc
    simp only [Set.mem_union, not_or, A₁, A₂, A₃, A₄, Set.mem_ofPred_eq, 𝒱₁, 𝒱₃, mem_filter,
      mem_range, not_and, not_not] at hc
    obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
    have r1 := c1 hw0 hv
    have r3 := c3 hw0 hv
    push Not at r1 r3
    exact hw ⟨r1.1, r1.2, c2 hw0, costk_adm_of_room hb hU hk (by omega) (c4 hw0)⟩
  have hqH := cost_q_pos_real hb (k + U)
  have hp1 : (1 : ℝ) ≤ qPrev a (k - U) := by exact_mod_cast costk_qPrev_pos hb (by omega)
  have hp3 : (1 : ℝ) ≤ qPrev a ((k + U) - 1) := by exact_mod_cast costk_qPrev_pos hb (by omega)
  have hvol : ∀ (m S' : ℕ), 1 ≤ m → m ≤ (k + U) → (1 : ℝ) ≤ qPrev a m →
      volume {w | w ∈ Set.Ico (0 : ℝ) 1 ∧ cellIndex a (k + U) w ∈ (range (q a (k + U))).filter fun u =>
        prefixVal a m u < S' ∨ lowerCount a m u < prefixVal a m u + S'} ≤
        ENNReal.ofReal (4 * S' / qPrev a m) := by
    intro m S' hm hmH hpm
    refine (costk_vol_cells_le hb (k + U) _).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [filter_true_of_mem fun u hu => mem_range.mp (mem_filter.mp hu).1]
    have hc := costk_room_fail_card hb hm hmH S'
    have hc' : (((range (q a (k + U))).filter fun u => prefixVal a m u < S' ∨
        lowerCount a m u < prefixVal a m u + S').card : ℝ) * qPrev a m ≤ 2 * S' * q a (k + U) := by
      exact_mod_cast hc
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hqH (by linarith)]
    nlinarith
  have h1 : volume A₁ ≤ ENNReal.ofReal (4 * S / qPrev a (k - U)) :=
    hvol (k - U) S (by omega) (by omega) hp1
  have h3 : volume A₃ ≤ ENNReal.ofReal (4 * (q a k + 1) / qPrev a ((k + U) - 1)) := by
    have := hvol ((k + U) - 1) (q a k + 1) (by omega) (by omega) hp3
    push_cast at this; exact this
  have h2 : volume A₂ ≤ ENNReal.ofReal (2 * δ * q a (k + U)) := costk_margin_fail hb (k + U) hδ0 hδ1
  have ht := cost_t_pos hb k
  have ht1 : t a k ≤ 1 := (cost_t_le_inv_q hb k).trans (by
    rw [div_le_one (cost_q_pos_real hb k)]; exact_mod_cast cost_q_pos hb k)
  have h4 : volume A₄ ≤ ENNReal.ofReal (2 * t a k * q a (k - U + 1)) :=
    costk_margin_fail hb _ ht.le ht1
  refine (measure_mono hsub).trans ?_
  refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add h1 h2)) h3)) h4) |>.trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-! ### Translation invariance -/

/-- Paper: c:ostrowski-cube. Haar measure of `1`-periodic sets is translation invariant. -/
lemma costk_vol_translate {P : ℝ → Prop} (hP : MeasurableSet {x | P x})
    (hper : ∀ x, P (x + 1) ↔ P x) (s : ℝ) :
    volume {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ P (x + s)} = volume {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ P x} := by
  have hfin : ∀ T : Set ℝ, volume (T ∩ Set.Ico (0 : ℝ) 1) ≠ ⊤ := fun T =>
    ((measure_mono Set.inter_subset_right).trans_lt
      (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)).ne
  have hPs : MeasurableSet {x | P (x + s)} := hP.preimage (measurable_add_const s)
  have hf : ∀ x, Set.indicator {x | P x} (1 : ℝ → ℝ) (x + 1) =
      Set.indicator {x | P x} 1 x := fun x => by
    by_cases h : P x
    · rw [Set.indicator_of_mem (show x + 1 ∈ {x | P x} from (hper x).mpr h),
        Set.indicator_of_mem (show x ∈ {x | P x} from h)]; rfl
    · rw [Set.indicator_of_notMem (show x + 1 ∉ {x | P x} from mt (hper x).mp h),
        Set.indicator_of_notMem (show x ∉ {x | P x} from h)]
  have hg : ∀ x, Set.indicator {x | P x} (1 : ℝ → ℝ) (x + 1 + s) =
      Set.indicator {x | P x} 1 (x + s) := fun x => by
    rw [show x + 1 + s = x + s + 1 by ring, hf]
  have hind : ∀ x, Set.indicator {x | P x} (1 : ℝ → ℝ) (x + s) =
      Set.indicator {x | P (x + s)} 1 x := fun x => by
    by_cases h : P (x + s)
    · rw [Set.indicator_of_mem (show x + s ∈ {x | P x} from h),
        Set.indicator_of_mem (show x ∈ {x | P (x + s)} from h)]; rfl
    · rw [Set.indicator_of_notMem (show x + s ∉ {x | P x} from h),
        Set.indicator_of_notMem (show x ∉ {x | P (x + s)} from h)]
  have e1 : ∫ x in Set.Ico (0 : ℝ) 1, Set.indicator {x | P x} (1 : ℝ → ℝ) (x + s) =
      (volume ({x | P (x + s)} ∩ Set.Ico (0 : ℝ) 1)).toReal := by
    simp_rw [hind]
    rw [integral_indicator_one hPs, Measure.real, Measure.restrict_apply hPs]
  have e2 : ∫ x in Set.Ico (0 : ℝ) 1, Set.indicator {x | P x} (1 : ℝ → ℝ) x =
      (volume ({x | P x} ∩ Set.Ico (0 : ℝ) 1)).toReal := by
    rw [integral_indicator_one hP, Measure.real, Measure.restrict_apply hP]
  have e3 : ∫ x in Set.Ico (0 : ℝ) 1, Set.indicator {x | P x} (1 : ℝ → ℝ) (x + s) =
      ∫ x in Set.Ico (0 : ℝ) 1, Set.indicator {x | P x} (1 : ℝ → ℝ) x := by
    rw [← costk_integral_lift_real (f := fun x => Set.indicator {x | P x} (1 : ℝ → ℝ) (x + s)) hg,
      ← costk_integral_lift_real hf,
      ← integral_add_right_eq_self (μ := volume) (costkLift (Set.indicator {x | P x} 1))
        (s : UnitAddCircle)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    simp only
    rw [costk_lift_add hf]; rfl
  have s1 : {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ P (x + s)} = {x | P (x + s)} ∩ Set.Ico (0 : ℝ) 1 :=
    Set.ext fun x => and_comm
  have s2 : {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ P x} = {x | P x} ∩ Set.Ico (0 : ℝ) 1 :=
    Set.ext fun x => and_comm
  rw [s1, s2, ← ENNReal.toReal_eq_toReal_iff' (hfin _) (hfin _), ← e1, ← e2, e3]

end GelfondSarnak.PisotNumeration.COst
