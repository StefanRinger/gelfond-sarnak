import GelfondSarnak.PisotNumeration.CRankDisp
import GelfondSarnak.PisotNumeration.CTermTerminal
import GelfondSarnak.PisotNumeration.CTermHyper
import GelfondSarnak.Pisot.LowDigits
import GelfondSarnak.Pisot.TrialCut

/-!
# Exact rank reading (Lemma `c:rank-reading`)

Paper, Appendix `pisot.tex`, Lemma `c:rank-reading` ("Exact rank reading from one marker") and
the paragraph after it, for a single input. Under (c:rank-trace), for all large `l`: whenever the
real remainder `r_l = r_l(v/c)` lies in `(v₀/2, 2v₀)` (as forced by a marker, `2v₀ < c_min`),

* the rank object of `v` has the same high word at the places `i ≥ l` as the real expansion of
  `v/c` (`crank_digits_shift` with the displacement `|Y(v) − v/c| ≤ C`);
* the remaining object is the length-`l` object of rank `u_l = v − Tr(cβ^l Y_l)` from cap one
  (`crank_agree`), and `u_l` is the nearest integer to `cβ^l r_l` (the stable trace is
  `O(max_σ |β_σ|^l)`, "the nearest integer to the affine value `u_l`");
* hence `z_G(v) − z_+(v/c) = ψ_l(r_l)` (`crank_read`) with the finite reading
  `ψ_l(r) = z_G^{low}(round(cβ^l r)) − ∑_{i<l} e_i(r)` of `r` (`crankPsi`), the latter digits read
  from `r` by the half-open greedy rule.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Filter Topology

variable {β : ℝ}

/-- The score of the object of rank `u` of length `l` from the cap one (default outside the rank
range). -/
def crankLowScore (β : ℝ) (m : ℝ → ℕ) (bstar : ℝ → ℕ → ℤ) (l u : ℕ) : ℤ :=
  crankObjScore bstar ((crankObjs β m 1 l).getD u ([], 1, 0))

/-- Paper: c:rank-reading. The finite reading `ψ_l(r)` of the remainder `r`: the score of the
low object of rank `round(cβ^l r)` minus the real digit sum below `l` read from `r`. -/
def crankPsi (β : ℝ) (m : ℝ → ℕ) (bstar : ℝ → ℕ → ℤ) (c : ℝ) (l : ℕ) (r : ℝ) : ℤ :=
  crankLowScore β m bstar l (round (c * β ^ l * r)).toNat -
    ∑ i ∈ Finset.range l, (dg β r (l - 1 - i) : ℤ)

/-! ### Greedy facts -/

/-- An increment `δ` (of either sign) with `0 ≤ r_l(x) + δβ^{−l} < c_min` keeps the digits at the
places `≥ l` and moves only the remainder. -/
theorem crank_digits_shift (hβ : 1 < β) {x δ cmin : ℝ} (hx : 0 ≤ x) (hxd : 0 ≤ x + δ) {l : ℕ}
    (hcmin : ∀ a ∈ caps β, cmin ≤ a) (h0 : 0 ≤ rh β x l + δ / β ^ l)
    (h : rh β x l + δ / β ^ l < cmin) :
    (∀ i, l ≤ i → digitAt β (x + δ) i = digitAt β x i) ∧
      rh β (x + δ) l = rh β x l + δ / β ^ l := by
  have hβ0 : 0 < β := by linarith
  have hdig : ∀ i, l ≤ i → digitAt β (x + δ) i = digitAt β x i := by
    intro i hi
    set H' := topPlace β (x + δ) + topPlace β x + l + 1 with hH'
    have hxH : x < β ^ (H' - 1 + 1) :=
      (lt_pow_topPlace hβ x).trans_le (pow_le_pow_right₀ hβ.le (by omega))
    have hxdH : x + δ < β ^ (H' - 1 + 1) :=
      (lt_pow_topPlace hβ (x + δ)).trans_le (pow_le_pow_right₀ hβ.le (by omega))
    by_cases hiH : H' ≤ i
    · rw [digitAt_eq_zero hβ (by omega), digitAt_eq_zero hβ (by omega)]
    push Not at hiH
    have hH1 : H' - 1 + 1 = H' := by omega
    rw [hH1] at hxH hxdH
    set s := x / β ^ H' with hs
    set s' := (x + δ) / β ^ H' with hs'
    have hpH : 0 < β ^ H' := pow_pos hβ0 _
    have hs0 : 0 ≤ s := div_nonneg hx hpH.le
    have hs1 : s < 1 := (div_lt_one hpH).2 hxH
    have hs'0 : 0 ≤ s' := div_nonneg hxd hpH.le
    set n := H' - l with hn
    set wd := (List.range n).map (dg β s) with hwd
    have hleg : LegalFrom β 1 wd := legalFrom_greedy hβ n s 1 hs0 hs1 le_rfl
    have hcap : capAfter β 1 wd ∈ caps β := ⟨wd, hleg, rfl⟩
    have hpre := pre_add_iterate hβ0.le hs0 hs1 n
    have hrh : rh β x l = (betaMap β)^[n] s := by
      rw [rh_eq_iterate' hβ hx (K := H' - 1) (by rw [hH1]; exact hxH) (by omega), hH1]
    have hlen : wd.length = n := by simp [hwd]
    have hpow : β ^ H' = β ^ n * β ^ l := by rw [← pow_add]; congr 1; omega
    have hval : β ^ wd.length * s' - hornerR β wd = rh β x l + δ / β ^ l := by
      rw [hlen, hrh]
      have e1 : hornerR β wd = pre β n s := rfl
      rw [e1]
      have e2 : β ^ n * s' = β ^ n * s + δ / β ^ l := by
        rw [hs', hs, hpow]
        have : β ^ l ≠ 0 := pow_ne_zero _ hβ0.ne'
        have : β ^ n ≠ 0 := pow_ne_zero _ hβ0.ne'
        field_simp
      rw [e2]
      linarith
    have hg := greedy_of_legal hβ wd 1 s' hs'0 le_rfl hleg
      (by rw [hval]; exact h0) (by rw [hval]; exact h.trans_le (hcmin _ hcap))
    have hk : H' - 1 - i < wd.length := by rw [hlen]; omega
    have hdg := hg.1 (H' - 1 - i) hk
    simp only [List.get_eq_getElem, hwd, List.getElem_map, List.getElem_range] at hdg
    have e3 := digitAt_eq hβ hxd (show i ≤ H' - 1 by omega) (by rw [hH1]; exact hxdH)
    have e4 := digitAt_eq hβ hx (show i ≤ H' - 1 by omega) (by rw [hH1]; exact hxH)
    rw [← e3, ← e4, hH1]
    exact hdg
  refine ⟨hdig, ?_⟩
  have hY := Yh_eq_of_digits hβ hxd hx hdig
  unfold rh
  rw [hY]
  have : β ^ l ≠ 0 := pow_ne_zero _ hβ0.ne'
  field_simp
  ring

/-- A word legal from the cap one is the greedy expansion of its value. -/
theorem crank_word_greedy (hβ : 1 < β) {w : List ℕ} (hw : LegalFrom β 1 w) {K : ℕ}
    (hK : w.length = K + 1) :
    0 ≤ hornerR β w ∧ hornerR β w < β ^ (K + 1) ∧
      ∀ k < K + 1, digitAt β (hornerR β w) (K - k) = w.getD k 0 := by
  have hβ0 : 0 < β := by linarith
  have hY0 := hornerR_nonneg hβ0.le w
  have hcyl := hornerR_add_capAfter_le hβ0.le w 1 hw
  have hC := capAfter_mem w 1 one_pos le_rfl hw
  rw [hK, mul_one] at hcyl
  have hYlt : hornerR β w < β ^ (K + 1) := by linarith [hC.1]
  refine ⟨hY0, hYlt, fun k hk => ?_⟩
  have hp : 0 < β ^ (K + 1) := pow_pos hβ0 _
  set s := hornerR β w / β ^ (K + 1) with hs
  have hbs : β ^ w.length * s - hornerR β w = 0 := by
    rw [hK, hs]; field_simp; ring
  have hg := greedy_of_legal hβ w 1 s (div_nonneg hY0 hp.le) le_rfl hw (by rw [hbs])
    (by rw [hbs]; exact hC.1)
  have hk' : k < w.length := by omega
  have h1 := hg.1 k hk'
  have h2 := digitAt_eq hβ hY0 (show K - k ≤ K by omega) hYlt
  rw [show K - (K - k) = k by omega] at h2
  rw [← h2, List.getD_eq_getElem _ _ hk']
  exact h1

/-- The remainder of the value of a legal word after its first `n` digits. -/
theorem crank_word_rh (hβ : 1 < β) {w : List ℕ} (hw : LegalFrom β 1 w) {K n : ℕ}
    (hK : w.length = K + 1) (hn : n ≤ K + 1) :
    rh β (hornerR β w) (K + 1 - n) = hornerR β (w.drop n) / β ^ (K + 1 - n) := by
  have hβ0 : 0 < β := by linarith
  obtain ⟨hY0, hYlt, -⟩ := crank_word_greedy hβ hw hK
  rw [rh_eq_iterate' hβ hY0 hYlt (by omega), show K + 1 - (K + 1 - n) = n by omega]
  have hleg : LegalFrom β 1 (w.take n ++ w.drop n) := by rw [List.take_append_drop]; exact hw
  rw [legalFrom_append] at hleg
  have hlt : (w.take n).length = n := by rw [List.length_take]; omega
  have hld : (w.drop n).length = K + 1 - n := by rw [List.length_drop]; omega
  have hsplit : hornerR β w = hornerR β (w.take n) * β ^ (K + 1 - n) + hornerR β (w.drop n) := by
    conv_lhs => rw [← List.take_append_drop n w]
    rw [hornerR_append', hld]
  have hp : 0 < β ^ (K + 1) := pow_pos hβ0 _
  have hpn : 0 < β ^ (K + 1 - n) := pow_pos hβ0 _
  have hpow : β ^ (K + 1) = β ^ n * β ^ (K + 1 - n) := by rw [← pow_add]; congr 1; omega
  have hval : β ^ (w.take n).length * (hornerR β w / β ^ (K + 1)) - hornerR β (w.take n) =
      hornerR β (w.drop n) / β ^ (K + 1 - n) := by
    rw [hlt, hsplit, hpow]
    field_simp
    ring
  have hcap := capAfter_mem (w.take n) 1 one_pos le_rfl hleg.1
  have hcyl := hornerR_add_capAfter_le hβ0.le (w.drop n) _ hleg.2
  have hC2 := capAfter_mem (w.drop n) _ hcap.1 hcap.2 hleg.2
  rw [hld] at hcyl
  have hlt2 : hornerR β (w.drop n) / β ^ (K + 1 - n) < capAfter β 1 (w.take n) := by
    rw [div_lt_iff₀ hpn]; linarith [hC2.1]
  have hg := greedy_of_legal hβ (w.take n) 1 (hornerR β w / β ^ (K + 1))
    (div_nonneg hY0 hp.le) le_rfl hleg.1
    (by rw [hval]; exact div_nonneg (hornerR_nonneg hβ0.le _) hpn.le) (by rw [hval]; exact hlt2)
  rw [← hval, ← hg.2, hlt]

theorem crank_list_sum (w : List ℕ) :
    (w.sum : ℤ) = ∑ k ∈ Finset.range w.length, (w.getD k 0 : ℤ) := by
  induction w with
  | nil => simp
  | cons j w ih =>
    rw [List.sum_cons, Nat.cast_add, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

/-- The digit sum of the first `n` digits of a legal word is the digit sum of its value at the
places `K + 1 − n, …, K`. -/
theorem crank_take_sum (hβ : 1 < β) {w : List ℕ} (hw : LegalFrom β 1 w) {K n : ℕ}
    (hK : w.length = K + 1) (hn : n ≤ K + 1) :
    ((w.take n).sum : ℤ) = ∑ i ∈ Finset.range n, (digitAt β (hornerR β w) (K + 1 - n + i) : ℤ) := by
  obtain ⟨-, -, hdig⟩ := crank_word_greedy hβ hw hK
  rw [crank_list_sum, List.length_take, show min n w.length = n by omega]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  have h1 : (w.take n).getD (n - 1 - i) 0 = w.getD (n - 1 - i) 0 := by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_take]; omega),
      List.getD_eq_getElem _ _ (by omega), List.getElem_take]
  rw [h1, ← hdig (n - 1 - i) (by omega), show K - (n - 1 - i) = K + 1 - n + i by omega]

/-- The positive digit sum of `x < β^{l+n}` split at the place `l`. -/
theorem crank_posDigitSum_split (hβ : 1 < β) {x : ℝ} {l n : ℕ} (hx : x < β ^ (l + n)) :
    (posDigitSum β x : ℤ) = ∑ i ∈ Finset.range l, (digitAt β x i : ℤ) +
      ∑ i ∈ Finset.range n, (digitAt β x (l + i) : ℤ) := by
  have htop : topPlace β x ≤ l + n := Nat.sInf_le hx
  rw [← Finset.sum_range_add, posDigitSum]
  push_cast
  refine Finset.sum_subset (Finset.range_subset_range.2 htop) fun i hi hni => ?_
  rw [Finset.mem_range, not_lt] at hni
  rw [digitAt_eq_zero hβ hni]; simp

/-! ### The reading -/

variable [Fact (IsIntegral ℤ β)] {m : ℝ → ℕ}

set_option maxHeartbeats 1600000 in
/-- Paper: c:rank-reading (with c:rank-displacement, c:high-lift and the nearest-integer
reading of `u_l`). Under (c:rank-trace) there is `l₁` such that for every `v ≥ 0` and `l ≥ l₁`
with `v₀/2 < r_l(v/c) < 2v₀` (`2v₀ < c_min`), `z_G(v) − z_+(v/c) = ψ_l(r_l(v/c))`. -/
theorem crank_read (hP : IsPisot β) (hm : ∀ a ∈ caps β, 0 < m a) (bstar : ℝ → ℕ → ℤ)
    (c : Fld β) (hc : 0 < (c : ℝ)) (htr : CRankTrace β m c) {cmin v₀ : ℝ}
    (hcmin : ∀ a ∈ caps β, cmin ≤ a) (hv₀ : 0 < v₀) (hv₀c : 2 * v₀ < cmin) :
    ∃ l₁ : ℕ, ∀ v l : ℕ, l₁ ≤ l → v₀ / 2 < rh β ((v : ℝ) / c) l →
      rh β ((v : ℝ) / c) l < 2 * v₀ →
      crankScore β m bstar v - (pisotScore β c v : ℤ) =
        crankPsi β m bstar c l (rh β ((v : ℝ) / c) l) := by
  classical
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  obtain ⟨i₀, htr'⟩ := htr
  obtain ⟨Cd, hCd0, hCd⟩ := crank_disp (m := m) hP c htr'
  have hcm1 : cmin ≤ 1 := hcmin 1 (one_mem_caps β)
  set η := min (v₀ / 2) (cmin - 2 * v₀) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by linarith)
  have hpow := tendsto_pow_atTop_atTop_of_one_lt hβ
  have ev1 := hpow.eventually_gt_atTop (Cd / c / η)
  have ev2 := hpow.eventually_gt_atTop (((1 / 2 + Cd) / c + 1) / (cmin - 2 * v₀))
  have ev3 := hpow.eventually_gt_atTop (1 / ((c : ℝ) * (1 - 2 * v₀)))
  have ev4 := (crank_E_tendsto hP c).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  obtain ⟨l₁, hl₁⟩ := Filter.eventually_atTop.1 (((ev1.and ev2).and ev3).and ev4)
  refine ⟨max l₁ i₀, fun v l hl hr1 hr2 => ?_⟩
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hl₁ l (le_of_max_le_left hl)
  have hil : i₀ ≤ l := le_of_max_le_right hl
  have hpl : 0 < β ^ l := pow_pos hβ0 l
  set x : ℝ := (v : ℝ) / c with hxdef
  have hx0 : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) hc.le
  set r := rh β x l with hrdef
  -- the rank object at the length `L = (v + 1) + l`
  set n := v + 1 with hn
  obtain ⟨o, ho, hos⟩ := crank_obj_pad hβ hm bstar v (n + l) (by omega)
  obtain ⟨hlen, hleg, -, -⟩ := crank_mem (n + l) 1 o (List.mem_of_getElem? ho)
  have hlen' : o.1.length = (n + l - 1) + 1 := by omega
  obtain ⟨hY0, hYlt, -⟩ := crank_word_greedy hβ hleg hlen'
  set Y := hornerR β o.1 with hYdef
  -- the displacement
  have hdisp := hCd 1 (one_mem_caps β) (n + l) v o ho
  set δ := Y - x with hδ
  have hδb : |δ| ≤ Cd / c := by
    rw [le_div_iff₀ hc]
    have e : (v : ℝ) - (c : ℝ) * Y = -(δ * c) := by rw [hδ, hxdef]; field_simp; ring
    rw [e, abs_neg, abs_mul, abs_of_pos hc] at hdisp
    exact hdisp
  have hδl : |δ / β ^ l| < η := by
    rw [abs_div, abs_of_pos hpl, div_lt_iff₀ hpl]
    have : Cd / c < η * β ^ l := by
      rw [div_lt_iff₀ hη0] at h1; linarith
    linarith
  have hη1 : η ≤ v₀ / 2 := min_le_left _ _
  have hη2 : η ≤ cmin - 2 * v₀ := min_le_right _ _
  have hxd : x + δ = Y := by rw [hδ]; ring
  obtain ⟨hdig, hrhY⟩ := crank_digits_shift hβ hx0 (by rw [hxd]; exact hY0) hcmin
    (by linarith [(abs_lt.1 hδl).1]) (by linarith [(abs_lt.1 hδl).2])
  rw [hxd] at hdig hrhY
  -- the split of the rank object
  obtain ⟨u', hu', hv⟩ := crank_split n l 1 v o ho
  have hleg2 : LegalFrom β 1 (o.1.take n ++ o.1.drop n) := by rw [List.take_append_drop]; exact hleg
  rw [legalFrom_append] at hleg2
  set ah := capAfter β 1 (o.1.take n) with hah
  have hahc : ah ∈ caps β := capAfter_mem_caps (one_mem_caps β) hleg2.1
  have hah' := caps_mem hahc
  have hdl : (o.1.drop n).length = l := by rw [List.length_drop]; omega
  set H := hornerR β (o.1.take n) with hH
  have hR : rh β Y l = hornerR β (o.1.drop n) / β ^ l := by
    have := crank_word_rh hβ hleg hlen' (n := n) (by omega)
    rwa [show n + l - 1 + 1 - n = l by omega] at this
  have hYsplit : Y = H * β ^ l + hornerR β (o.1.drop n) := by
    rw [hYdef]
    conv_lhs => rw [← List.take_append_drop n o.1]
    rw [hornerR_append', hdl]
  have hnear := crank_HR_near hP c htr' hil (crank_digits_le hβ one_pos le_rfl hleg2.1) (m := m)
  -- `cβ^l r = v − cβ^l H`
  have hcr : (c : ℝ) * β ^ l * r = v - (c : ℝ) * β ^ l * H := by
    have e1 : hornerR β (o.1.drop n) = β ^ l * (r + δ / β ^ l) := by
      rw [← hrhY, hR]; field_simp
    have e2 : β ^ l * (r + δ / β ^ l) = β ^ l * r + δ := by field_simp
    have e3 : (v : ℝ) = c * x := by rw [hxdef]; field_simp
    rw [e3]
    have : Y = H * β ^ l + β ^ l * r + δ := by rw [hYsplit, e1, e2]; ring
    rw [hδ] at this
    nlinarith
  have hv' : (u' : ℝ) = v - crankHR β m (o.1.take n) l := by rw [hv]; push_cast; ring
  have hu'r : |(u' : ℝ) - (c : ℝ) * β ^ l * r| < 1 / 2 := by
    rw [hv', hcr]
    have : (v : ℝ) - (crankHR β m (o.1.take n) l : ℝ) - (v - (c : ℝ) * β ^ l * H) =
        -((crankHR β m (o.1.take n) l : ℝ) - (c : ℝ) * β ^ l * H) := by ring
    rw [this, abs_neg]
    exact lt_of_le_of_lt hnear h4
  have hround : round ((c : ℝ) * β ^ l * r) = (u' : ℤ) := by
    rw [abs_lt] at hu'r
    exact cterm_round_eq_of_bounds (by push_cast; linarith) (by push_cast; linarith)
  -- `u' < G_l`
  have hGl := crank_G_lower (m := m) hP c htr' hil
  have hr0 : 0 ≤ r := (rh_mem hβ hx0 l).1
  have hu'G : u' < crankG β m l := by
    have h5 : (u' : ℝ) < (c : ℝ) * β ^ l * r + 1 / 2 := by linarith [(abs_lt.1 hu'r).2]
    have h6 : (c : ℝ) * β ^ l * r ≤ (c : ℝ) * β ^ l * (2 * v₀) := by
      have : 0 ≤ (c : ℝ) * β ^ l := by positivity
      exact mul_le_mul_of_nonneg_left hr2.le this
    have h7 : 1 < (c : ℝ) * (1 - 2 * v₀) * β ^ l := by
      have hpos : 0 < (c : ℝ) * (1 - 2 * v₀) := mul_pos hc (by linarith)
      rw [div_lt_iff₀ hpos] at h3; linarith
    have e : (c : ℝ) * (1 - 2 * v₀) * β ^ l = (c : ℝ) * β ^ l - (c : ℝ) * β ^ l * (2 * v₀) := by
      ring
    have : (u' : ℝ) < crankG β m l := by linarith
    exact_mod_cast this
  -- the low object from cap one
  obtain ⟨o', ho'⟩ : ∃ o', (crankObjs β m 1 l)[u']? = some o' :=
    ⟨_, List.getElem?_eq_getElem (by unfold crankG at hu'G; exact hu'G)⟩
  obtain ⟨-, hleg', hcap', -⟩ := crank_mem l 1 o' (List.mem_of_getElem? ho')
  have hC' := capAfter_mem o'.1 1 one_pos le_rfl hleg'
  have hdisp' := hCd 1 (one_mem_caps β) l u' o' ho'
  have hcond : hornerR β o'.1 + o'.2.1 ≤ β ^ l * ah := by
    rw [hcap']
    have h5 : (c : ℝ) * hornerR β o'.1 ≤ u' + Cd := by linarith [(abs_le.1 hdisp').1]
    have h6 : hornerR β o'.1 ≤ (u' + Cd) / c := by rw [le_div_iff₀ hc]; linarith
    have h7 : ((u' : ℝ) + Cd) / c < β ^ l * (2 * v₀) + (1 / 2 + Cd) / c := by
      have : (u' : ℝ) < (c : ℝ) * β ^ l * (2 * v₀) + 1 / 2 := by
        have : (c : ℝ) * β ^ l * r < (c : ℝ) * β ^ l * (2 * v₀) := by
          have : 0 < (c : ℝ) * β ^ l := by positivity
          exact mul_lt_mul_of_pos_left hr2 this
        linarith [(abs_lt.1 hu'r).2]
      rw [div_lt_iff₀ hc]
      have e : (β ^ l * (2 * v₀) + (1 / 2 + Cd) / c) * c =
          (c : ℝ) * β ^ l * (2 * v₀) + (1 / 2 + Cd) := by field_simp
      rw [e]; linarith
    have h8 : β ^ l * (2 * v₀) + (1 / 2 + Cd) / c + 1 ≤ β ^ l * cmin := by
      rw [div_lt_iff₀ (by linarith)] at h2
      have e : β ^ l * (cmin - 2 * v₀) = β ^ l * cmin - β ^ l * (2 * v₀) := by ring
      linarith
    have h9 : β ^ l * cmin ≤ β ^ l * ah := mul_le_mul_of_nonneg_left (hcmin ah hahc) hpl.le
    linarith [hC'.2]
  have hag := crank_agree hβ l 1 ah u' o' hah'.1 hah'.2 le_rfl ho' hcond
  rw [hu'] at hag
  have ho'eq : o' = (o.1.drop n, o.2) := (Option.some.inj hag).symm
  -- the scores
  have hYnl : Y < β ^ (n + l) := by
    have e : n + l = n + l - 1 + 1 := by omega
    rw [e]; exact hYlt
  have htopY : topPlace β Y ≤ n + l := Nat.sInf_le hYnl
  have hxL : x < β ^ (l + n) := by
    refine cterm_lt_pow_of_digits_zero hβ hx0 fun i hi => ?_
    rw [← hdig i (by omega)]
    exact digitAt_eq_zero hβ (htopY.trans (by omega))
  have hz : (pisotScore β c (v : ℤ) : ℤ) = ∑ i ∈ Finset.range l, (digitAt β x i : ℤ) +
      ∑ i ∈ Finset.range n, (digitAt β x (l + i) : ℤ) := by
    simp only [pisotScore, Int.natCast_nonneg, ↓reduceIte, Int.cast_natCast]
    exact crank_posDigitSum_split hβ hxL
  have htake : ((o.1.take n).sum : ℤ) = ∑ i ∈ Finset.range n, (digitAt β x (l + i) : ℤ) := by
    rw [crank_take_sum hβ hleg hlen' (n := n) (by omega)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show n + l - 1 + 1 - n + i = l + i by omega, hdig (l + i) (by omega)]
  have hlowdig : ∑ i ∈ Finset.range l, (digitAt β x i : ℤ) =
      ∑ i ∈ Finset.range l, (dg β r (l - 1 - i) : ℤ) :=
    Finset.sum_congr rfl fun i hi => by rw [digitAt_eq_dg hβ hx0 (Finset.mem_range.1 hi)]
  have hG : crankScore β m bstar (v : ℤ) = crankObjScore bstar o := by
    simp only [crankScore, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, hos]
  have hlow : crankLowScore β m bstar l (round ((c : ℝ) * β ^ l * r)).toNat =
      bstar o.2.1 o.2.2 + ((o.1.drop n).sum : ℤ) := by
    unfold crankLowScore
    rw [hround, Int.toNat_natCast, List.getD_eq_getElem?_getD, ho', ho'eq]
    rfl
  unfold crankPsi
  rw [hG, hz, hlow, ← hlowdig, crankObjScore, ← List.sum_take_add_sum_drop o.1 n, Nat.cast_add,
    htake]
  ring

end GelfondSarnak.PisotNumeration
