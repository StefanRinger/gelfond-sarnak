import GelfondSarnak.PisotNumeration.COstLStatement
import GelfondSarnak.PisotNumeration.COstKRed
import GelfondSarnak.PisotNumeration.COstCDirMain

/-!
# Ostrowski local estimate: circle cells and their endpoints

Paper, c:ostrowski-local (proof): "For a first window, cover its `O(Q)` endpoints by arcs of
length `O(Δ)`", and "boxes meeting a retained prefix endpoint cost `O(QΔ)`".

* `costlEnds a h`: the (at most `2 q_h`) endpoints of the level-`h` circle cells;
* `costl_cell_const`: if no endpoint lies (modulo one) in `(x, x']`, then `x` and `x'` have the
  same level-`h` cell; `costl_cell_ne`: different cells force an endpoint within `|x' − x|`;
* `costl_word_of_cell`, `costl_Z_of_cell`: words below `h` and `Z_h` are functions of the cell;
* `costl_count_near`: the proportion of `t ∈ [1, T]` with `y + t v` within `δ` of an endpoint is
  at most `#E (3δ + D)` for a flow of arc discrepancy `D`;
* `costl_vol_near`: the Haar measure of the `y` with an endpoint in `(y + s, y + s']` is at most
  `#E (s' − s)`;
* the indices `h_r`: `costl_h_zero`, `costl_h_spec`, `costl_h_lt`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset MeasureTheory

variable {a : ℕ → ℕ} {A : ℕ}

/-! ### Endpoints -/

/-- The endpoints `α u + J^±_{h, c(u)}`, `u < q_h`, of the level-`h` circle cells. -/
def costlEnds (a : ℕ → ℕ) (h : ℕ) : Finset ℝ :=
  (range (q a h)).image (fun u : ℕ => alpha a * u + Jleft a h (cflag a h u)) ∪
    (range (q a h)).image (fun u : ℕ => alpha a * u + Jright a h (cflag a h u))

lemma costl_ends_card (h : ℕ) : (costlEnds a h).card ≤ 2 * q a h := by
  unfold costlEnds
  refine (card_union_le _ _).trans ?_
  have h1 := card_image_le (s := range (q a h))
    (f := fun u : ℕ => alpha a * u + Jleft a h (cflag a h u))
  have h2 := card_image_le (s := range (q a h))
    (f := fun u : ℕ => alpha a * u + Jright a h (cflag a h u))
  rw [card_range] at h1 h2
  omega

/-- No endpoint of `E` lies (modulo one) in `(x, x']`. -/
def costlNoEnd (E : Finset ℝ) (x x' : ℝ) : Prop :=
  ∀ e ∈ E, ∀ n : ℤ, ¬ (x < e + n ∧ e + n ≤ x')

/-- Paper, c:ostrowski-detection: the cell is constant between consecutive endpoints. -/
lemma costl_cell_const (hb : Bounded a A) {h : ℕ} {x x' : ℝ} (hxx : x ≤ x')
    (hno : costlNoEnd (costlEnds a h) x x') : cellIndex a h x' = cellIndex a h x := by
  obtain ⟨hu, n, hn⟩ := cost_cellIndex_spec hb h x
  set u := cellIndex a h x with hudef
  refine cost_cellIndex_eq hb hu ⟨n, ?_⟩
  rw [J, Set.mem_Ico] at hn ⊢
  refine ⟨by linarith [hn.1], ?_⟩
  by_contra hc
  push Not at hc
  have hmem : alpha a * u + Jright a h (cflag a h u) ∈ costlEnds a h := by
    unfold costlEnds
    exact mem_union_right _ (mem_image.2 ⟨u, mem_range.2 hu, rfl⟩)
  exact hno _ hmem n ⟨by linarith [hn.2], by linarith⟩

/-- Different cells force an endpoint within `|x' − x|` of `x`. -/
lemma costl_cell_ne (hb : Bounded a A) {h : ℕ} {x x' : ℝ}
    (hne : cellIndex a h x' ≠ cellIndex a h x) :
    ∃ e ∈ costlEnds a h, ∃ n : ℤ, |x - (e + n)| ≤ |x' - x| := by
  rcases le_total x x' with hxx | hxx
  · have : ¬ costlNoEnd (costlEnds a h) x x' := fun hno => hne (costl_cell_const hb hxx hno)
    unfold costlNoEnd at this
    push Not at this
    obtain ⟨e, he, n, h1, h2⟩ := this
    refine ⟨e, he, n, ?_⟩
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · have : ¬ costlNoEnd (costlEnds a h) x' x := fun hno => hne (costl_cell_const hb hxx hno).symm
    unfold costlNoEnd at this
    push Not at this
    obtain ⟨e, he, n, h1, h2⟩ := this
    refine ⟨e, he, n, ?_⟩
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    linarith

/-! ### Words and digit sums as functions of the cell -/

lemma costl_word_of_cell (hb : Bounded a A) {lo hi h : ℕ} (hh : hi ≤ h) {x x' : ℝ}
    (hc : cellIndex a h x = cellIndex a h x') : costlWord a lo hi x = costlWord a lo hi x' := by
  unfold costlWord
  refine List.map_congr_left fun j hj => ?_
  rw [List.mem_range] at hj
  rw [cost_circDigit_eq hb (show lo + j < h by omega), cost_circDigit_eq hb
    (show lo + j < h by omega), hc]

lemma costl_Z_of_cell (hb : Bounded a A) {h : ℕ} {x x' : ℝ}
    (hc : cellIndex a h x = cellIndex a h x') : costcZ a h x = costcZ a h x' := by
  rw [costk_Z_eq hb, costk_Z_eq hb, hc]

/-! ### Points near endpoints along a flow and on the circle -/

open Classical in
/-- Points within `δ` of an endpoint, along a flow with arc discrepancy `D`. -/
lemma costl_count_near {T : ℕ} (hT : 0 < T) {v D δ : ℝ} (hδ0 : 0 < δ) (hδ : 3 * δ ≤ 1)
    (hdisc : ∀ b ℓ : ℝ, 0 ≤ ℓ → ℓ ≤ 1 →
      |(((Icc 1 T).filter (fun t : ℕ => Int.fract ((t : ℝ) * v - b) < ℓ)).card : ℝ) / T - ℓ| ≤
        D)
    (E : Finset ℝ) (y : ℝ) :
    (((Icc 1 T).filter (fun t : ℕ => ∃ e ∈ E, ∃ n : ℤ, |y + t * v - (e + n)| ≤ δ)).card : ℝ) /
      T ≤ E.card * (3 * δ + D) := by
  classical
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hsub : (Icc 1 T).filter (fun t : ℕ => ∃ e ∈ E, ∃ n : ℤ, |y + t * v - (e + n)| ≤ δ) ⊆
      E.biUnion fun e => (Icc 1 T).filter
        (fun t : ℕ => Int.fract ((t : ℝ) * v - (e - δ - y)) < 3 * δ) := by
    intro t ht
    obtain ⟨ht1, e, he, n, hn⟩ := mem_filter.1 ht
    refine mem_biUnion.2 ⟨e, he, mem_filter.2 ⟨ht1, ?_⟩⟩
    have hf : Int.fract ((t : ℝ) * v - (e - δ - y)) = y + t * v - (e + n) + δ := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith [(abs_le.1 hn).1], by linarith [(abs_le.1 hn).2], n, by ring⟩
    rw [hf]; linarith [(abs_le.1 hn).2]
  have hcard := (card_le_card hsub).trans card_biUnion_le
  have hcardR : (((Icc 1 T).filter (fun t : ℕ => ∃ e ∈ E, ∃ n : ℤ,
      |y + t * v - (e + n)| ≤ δ)).card : ℝ) ≤ ∑ e ∈ E, (((Icc 1 T).filter
        (fun t : ℕ => Int.fract ((t : ℝ) * v - (e - δ - y)) < 3 * δ)).card : ℝ) := by
    exact_mod_cast hcard
  rw [div_le_iff₀ hT0]
  refine hcardR.trans ?_
  have hterm : ∀ e ∈ E, (((Icc 1 T).filter
      (fun t : ℕ => Int.fract ((t : ℝ) * v - (e - δ - y)) < 3 * δ)).card : ℝ) ≤
        (3 * δ + D) * T := by
    intro e _
    have := hdisc (e - δ - y) (3 * δ) (by linarith) hδ
    rw [← div_le_iff₀ hT0]
    linarith [(abs_le.1 this).2]
  refine (sum_le_sum hterm).trans (le_of_eq ?_)
  rw [sum_const, nsmul_eq_mul]
  ring

/-- The Haar measure of the `y ∈ [0,1)` with an endpoint (modulo one) in `(y + s, y + s']`. -/
lemma costl_vol_near (E : Finset ℝ) {s s' : ℝ} (hss : s ≤ s') (h1 : s' - s ≤ 1) :
    volume {y : ℝ | y ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ e ∈ E, ∃ n : ℤ, y + s < e + n ∧ e + n ≤ y + s'} ≤
      E.card * ENNReal.ofReal (s' - s) := by
  classical
  have hsub : {y : ℝ | y ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ e ∈ E, ∃ n : ℤ, y + s < e + n ∧ e + n ≤ y + s'}
      ⊆ ⋃ e ∈ E, {y : ℝ | y ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ n : ℤ, y - (e - s') - n ∈ Set.Ico 0 (s' - s)} := by
    rintro y ⟨hy, e, he, n, h1, h2⟩
    refine Set.mem_biUnion he ⟨hy, n, ?_, ?_⟩ <;> linarith
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have hterm : ∀ e ∈ E, volume {y : ℝ | y ∈ Set.Ico (0 : ℝ) 1 ∧
      ∃ n : ℤ, y - (e - s') - n ∈ Set.Ico 0 (s' - s)} = ENNReal.ofReal (s' - s) := by
    intro e _
    rw [cost_periodic_Ico_volume (e - s') 0 (s' - s) (by linarith) (by linarith), sub_zero]
  rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]

/-- The Haar measure of the `y ∈ [0,1)` whose cells at `y + s` and `y + s'` differ. -/
lemma costl_vol_cell_ne (hb : Bounded a A) (h : ℕ) {s s' : ℝ} (hss : s ≤ s') (h1 : s' - s ≤ 1) :
    volume {y : ℝ | y ∈ Set.Ico (0 : ℝ) 1 ∧ cellIndex a h (y + s') ≠ cellIndex a h (y + s)} ≤
      (2 * q a h : ℕ) * ENNReal.ofReal (s' - s) := by
  refine le_trans (measure_mono ?_) ((costl_vol_near (costlEnds a h) hss h1).trans ?_)
  · rintro y ⟨hy, hne⟩
    refine ⟨hy, ?_⟩
    have : ¬ costlNoEnd (costlEnds a h) (y + s) (y + s') := fun hno =>
      hne (costl_cell_const hb (by linarith) hno)
    unfold costlNoEnd at this
    push Not at this
    exact this
  · gcongr
    exact_mod_cast costl_ends_card h

/-! ### The indices `h_r` -/

lemma costl_first_one : costcFirst a 1 = 0 := by
  classical
  have hex : ∃ h, (1 : ℝ) ≤ (q a h : ℝ) := ⟨0, by simp [q]⟩
  unfold costcFirst
  rw [dif_pos hex, Nat.find_eq_zero]
  simp [q]

lemma costl_h_zero (ε N : ℝ) : costlh a ε N 0 = 0 := by
  unfold costlh; rw [pow_zero]; exact costl_first_one

lemma costl_h_one (ε N : ℝ) : costlh a ε N 1 = costcFirst a (costlQ ε N) := by
  unfold costlh; rw [pow_one]

/-- For `X > 1`: `1 ≤ h`, `X ≤ q_h ≤ (A+1) X` at `h = costcFirst a X`. -/
lemma costl_first_bounds (hb : Bounded a A) {X : ℝ} (hX : 1 < X) :
    1 ≤ costcFirst a X ∧ X ≤ q a (costcFirst a X) ∧ (q a (costcFirst a X) : ℝ) ≤ (A + 1) * X := by
  obtain ⟨j, hj, h1, h2⟩ := costc_first_spec hb hX
  refine ⟨by omega, by rw [hj]; exact h1, ?_⟩
  rw [hj]
  have h3 : (q a (j + 1) : ℝ) ≤ (A + 1) * q a j := by exact_mod_cast cost_q_succ_le hb j
  have hA : (0 : ℝ) ≤ A + 1 := by positivity
  nlinarith

/-- The first index is monotone in the threshold. -/
lemma costl_first_mono (hb : Bounded a A) {X Y : ℝ} (hX : 1 < X) (hXY : X ≤ Y) :
    costcFirst a X ≤ costcFirst a Y := by
  classical
  have hexX : ∃ h, X ≤ (q a h : ℝ) := ⟨costcFirst a X, (costl_first_bounds hb hX).2.1⟩
  have hY : 1 < Y := lt_of_lt_of_le hX hXY
  have hexY : ∃ h, Y ≤ (q a h : ℝ) := ⟨costcFirst a Y, (costl_first_bounds hb hY).2.1⟩
  unfold costcFirst
  rw [dif_pos hexX, dif_pos hexY]
  exact Nat.find_mono fun n hn => le_trans hXY hn

/-- For `Q > A + 1`, `r ≥ 1`: `h_{r−1} < h_r`, and `q_{h_r}/q_{h_{r−1}} ≤ (A+1) Q`. -/
lemma costl_h_lt (hb : Bounded a A) {ε N : ℝ} (hQ : (A : ℝ) + 1 < costlQ ε N) {r : ℕ}
    (hr : 1 ≤ r) :
    costlh a ε N (r - 1) < costlh a ε N r ∧
      (q a (costlh a ε N r) : ℝ) ≤ (A + 1) * costlQ ε N * q a (costlh a ε N (r - 1)) := by
  set Q := costlQ ε N with hQdef
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hQ1 : 1 < Q := by linarith
  have hQr : 1 < Q ^ r := one_lt_pow₀ hQ1 (by omega)
  obtain ⟨-, hr1, hr2⟩ := costl_first_bounds hb hQr
  have hqm : (Q ^ (r - 1) : ℝ) ≤ q a (costlh a ε N (r - 1)) := by
    rcases Nat.eq_zero_or_pos (r - 1) with h0 | h0
    · rw [h0, pow_zero, costl_h_zero]; simp [q]
    · exact (costl_first_bounds hb (one_lt_pow₀ hQ1 (by omega))).2.1
  have hQpow : Q ^ r = Q * Q ^ (r - 1) := by
    rw [← pow_succ']; congr 1; omega
  refine ⟨?_, ?_⟩
  · by_contra hc
    push Not at hc
    have hmono : q a (costlh a ε N r) ≤ q a (costlh a ε N (r - 1)) := cost_q_mono hb hc
    have hm1 : (q a (costlh a ε N (r - 1)) : ℝ) ≤ (A + 1) * Q ^ (r - 1) := by
      rcases Nat.eq_zero_or_pos (r - 1) with h0 | h0
      · rw [h0, costl_h_zero, pow_zero]; simp [q]
      · exact (costl_first_bounds hb (one_lt_pow₀ hQ1 (by omega))).2.2
    have hmR : (q a (costlh a ε N r) : ℝ) ≤ q a (costlh a ε N (r - 1)) := by exact_mod_cast hmono
    have hpos : 0 < Q ^ (r - 1) := pow_pos (by linarith) _
    have : Q ^ r ≤ (A + 1) * Q ^ (r - 1) := hr1.trans (hmR.trans hm1)
    rw [hQpow] at this
    nlinarith
  · calc (q a (costlh a ε N r) : ℝ) ≤ (A + 1) * Q ^ r := hr2
      _ = (A + 1) * Q * Q ^ (r - 1) := by rw [hQpow]; ring
      _ ≤ (A + 1) * Q * q a (costlh a ε N (r - 1)) :=
          mul_le_mul_of_nonneg_left hqm (by positivity)

end GelfondSarnak.PisotNumeration.COst
