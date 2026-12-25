import GelfondSarnak.PisotNumeration.CRankRead

/-!
# The rank reading for finitely many translates

Paper, Lemma `c:rank-reading` (a), (b) and the integer readings of (c). Let `x = v/c`, and let the
height `l` be large with `v₀/2 < r_l(x) < 2v₀` (this is what a marker at `l` gives). Then there is an
integer `u_l` with

`u_l = v − Tr(cβ^l Y_l) = cβ^l r_l − ∑_{σ≠1} σ(c)σ(β)^l σ(Y_l) = round(cβ^l r_l)`,

and for every integer `j`, `|j| ≤ J`, `v + j ≥ 0`:

* (a) the rank object of `v + j` has at every place `i ≥ l` the digit `e_i(v/c)`;
* (b) `0 ≤ u_l + j < G_l`, and the rest of the object (its lowest `l` digits, its terminal cap and
  its copy number) is the length-`l` object of rank `u_l + j` from cap one;
* (c) `z_G(v + j) − z_+(v/c) = z_G^{low}(u_l + j) − ∑_{i<l} e_i`, a function of `(l, r_l)`.

The object of `v + j` is taken at any length `n + l` with enough places; the leading zeros do not
matter. The proof is that of `crank_read` with the displacement bound enlarged by `J`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Filter Topology

variable {β : ℝ}

/-- Paper: c:rank-reading (c). The reading of `z_G(v + j) − z_+(v/c)` from the marker height `l` and
the remainder `r`: the score of the low object of rank `round(cβ^l r) + j` minus the real digit sum
below `l`. -/
def crankPsiShift (β : ℝ) (m : ℝ → ℕ) (bstar : ℝ → ℕ → ℤ) (c : ℝ) (j : ℤ) (l : ℕ) (r : ℝ) : ℤ :=
  crankLowScore β m bstar l (round (c * β ^ l * r) + j).toNat -
    ∑ i ∈ Finset.range l, (dg β r (l - 1 - i) : ℤ)

theorem crankPsiShift_zero (m : ℝ → ℕ) (bstar : ℝ → ℕ → ℤ) (c : ℝ) (l : ℕ) (r : ℝ) :
    crankPsiShift β m bstar c 0 l r = crankPsi β m bstar c l r := by
  unfold crankPsiShift crankPsi; rw [add_zero]

variable [Fact (IsIntegral ℤ β)] {m : ℝ → ℕ}

open Classical in
set_option maxHeartbeats 1600000 in
/-- Paper: c:rank-reading, (a), (b) and the integer readings of (c), at one height `l` with
`v₀/2 < r_l(v/c) < 2v₀`, for all translates `|j| ≤ J`. -/
theorem crank_read_translates (hP : IsPisot β) (hm : ∀ a ∈ caps β, 0 < m a)
    (bstar : ℝ → ℕ → ℤ) (c : Fld β) (hc : 0 < (c : ℝ)) (htr : CRankTrace β m c) {cmin v₀ : ℝ}
    (hcmin : ∀ a ∈ caps β, cmin ≤ a) (hv₀ : 0 < v₀) (hv₀c : 2 * v₀ < cmin) (J : ℕ) :
    ∃ l₁ : ℕ, ∀ v l : ℕ, l₁ ≤ l → v₀ / 2 < rh β ((v : ℝ) / c) l →
      rh β ((v : ℝ) / c) l < 2 * v₀ →
      ∃ u : ℤ, u = round ((c : ℝ) * β ^ l * rh β ((v : ℝ) / c) l) ∧
        (u : ℝ) = v - ((Algebra.trace ℚ (Fld β)
          (c * gen β ^ l * hornerK β (highDigits β ((v : ℝ) / c) l)) : ℚ) : ℝ) ∧
        (u : ℂ) = (((c : ℝ) * β ^ l * rh β ((v : ℝ) / c) l : ℝ) : ℂ) -
          ∑ ψ ∈ (Finset.univ : Finset (Emb β)).erase (realEmb β),
            ψ c * ψ (gen β) ^ l * ψ (hornerK β (highDigits β ((v : ℝ) / c) l)) ∧
        ∀ j : ℤ, |j| ≤ J → 0 ≤ (v : ℤ) + j →
          (0 ≤ u + j ∧ u + j < crankG β m l) ∧
          (∀ (n : ℕ) (o : CRankObj), (crankObjs β m 1 (n + l))[((v : ℤ) + j).toNat]? = some o →
            (∀ i, l ≤ i → o.1.reverse.getD i 0 = digitAt β ((v : ℝ) / c) i) ∧
            (crankObjs β m 1 l)[(u + j).toNat]? = some (o.1.drop n, o.2)) ∧
          crankScore β m bstar ((v : ℤ) + j) - (pisotScore β c v : ℤ) =
            crankPsiShift β m bstar c j l (rh β ((v : ℝ) / c) l) := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  obtain ⟨i₀, htr'⟩ := htr
  obtain ⟨Cd, hCd0, hCd⟩ := crank_disp (m := m) hP c htr'
  have hcm1 : cmin ≤ 1 := hcmin 1 (one_mem_caps β)
  set η := min (v₀ / 2) (cmin - 2 * v₀) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by linarith)
  have hpow := tendsto_pow_atTop_atTop_of_one_lt hβ
  have ev1 := hpow.eventually_gt_atTop ((Cd + J) / c / η)
  have ev2 := hpow.eventually_gt_atTop (((1 / 2 + J + Cd) / c + 1) / (cmin - 2 * v₀))
  have ev3 := hpow.eventually_gt_atTop ((1 + J) / ((c : ℝ) * (1 - 2 * v₀)))
  have ev4 := (crank_E_tendsto hP c).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  obtain ⟨l₁, hl₁⟩ := Filter.eventually_atTop.1 (((ev1.and ev2).and ev3).and ev4)
  refine ⟨max (max l₁ i₀) 1, fun v l hl hr1 hr2 => ?_⟩
  have hl0 : 1 ≤ l := le_of_max_le_right hl
  replace hl := le_of_max_le_left hl
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hl₁ l (le_of_max_le_left hl)
  have hil : i₀ ≤ l := le_of_max_le_right hl
  have hpl : 0 < β ^ l := pow_pos hβ0 l
  set x : ℝ := (v : ℝ) / c with hxdef
  have hx0 : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) hc.le
  have hcx : (c : ℝ) * x = v := by rw [hxdef]; field_simp
  set r := rh β x l with hrdef
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  -- the integer `u_l`
  set w₀ := highDigits β x l with hw₀
  have hT := crank_HR_trace (m := m) c htr' hil w₀
  have hnear := crank_HR_near hP c htr' hil (highDigits_le hβ hx0 l) (m := m)
  rw [← hw₀] at hnear
  set u : ℤ := (v : ℤ) - (crankHR β m w₀ l : ℤ) with hu
  have huR : (u : ℝ) = v - (crankHR β m w₀ l : ℝ) := by rw [hu]; push_cast; ring
  have hcr : (c : ℝ) * β ^ l * r = v - (c : ℝ) * β ^ l * hornerR β w₀ := by
    have e : β ^ l * r = x - β ^ l * hornerR β w₀ := by
      rw [hrdef, hw₀]; unfold rh Yh; field_simp
    rw [mul_assoc, e, mul_sub, hcx]; ring
  have hur : |(u : ℝ) - (c : ℝ) * β ^ l * r| < 1 / 2 := by
    rw [huR, hcr]
    have : (v : ℝ) - (crankHR β m w₀ l : ℝ) - (v - (c : ℝ) * β ^ l * hornerR β w₀) =
        -((crankHR β m w₀ l : ℝ) - (c : ℝ) * β ^ l * hornerR β w₀) := by ring
    rw [this, abs_neg]
    exact lt_of_le_of_lt hnear h4
  have hround : round ((c : ℝ) * β ^ l * r) = u := by
    have := abs_lt.1 hur
    exact cterm_round_eq_of_bounds (by linarith) (by linarith)
  have hur2 : (u : ℝ) < (c : ℝ) * β ^ l * (2 * v₀) + 1 / 2 := by
    have h5 := (abs_lt.1 hur).2
    have h6 : (c : ℝ) * β ^ l * r ≤ (c : ℝ) * β ^ l * (2 * v₀) :=
      mul_le_mul_of_nonneg_left hr2.le (by positivity)
    linarith
  refine ⟨u, hround.symm, by rw [huR, hT], ?_, fun j hj hvj => ?_⟩
  · -- the stable form
    have h := trace_eq_real_add (c * gen β ^ l * hornerK β w₀)
    have hTC : (((Algebra.trace ℚ (Fld β) (c * gen β ^ l * hornerK β w₀) : ℚ)) : ℂ) =
        ((crankHR β m w₀ l : ℝ) : ℂ) := by rw [hT]; push_cast; rfl
    have e1 : ((c * gen β ^ l * hornerK β w₀ : Fld β) : ℝ) = (c : ℝ) * β ^ l * hornerR β w₀ := by
      push_cast; rw [coe_gen, coe_hornerK]
    rw [hTC, e1] at h
    have e2 : (u : ℂ) = ((u : ℝ) : ℂ) := by push_cast; rfl
    rw [e2, huR, Complex.ofReal_sub, h, hcr, Complex.ofReal_sub]
    simp only [map_mul, map_pow]
    ring
  -- the translate
  set t : ℕ := ((v : ℤ) + j).toNat with ht
  have htZ : (t : ℤ) = (v : ℤ) + j := Int.toNat_of_nonneg hvj
  have htR : (t : ℝ) = v + j := by exact_mod_cast htZ
  have hjR : |(j : ℝ)| ≤ J := by exact_mod_cast hj
  -- the analysis of one padded object
  have key : ∀ (n : ℕ) (o : CRankObj), (crankObjs β m 1 (n + l))[t]? = some o →
      (∀ i, l ≤ i → digitAt β (hornerR β o.1) i = digitAt β x i) ∧
      (0 ≤ u + j ∧ u + j < crankG β m l) ∧
      (crankObjs β m 1 l)[(u + j).toNat]? = some (o.1.drop n, o.2) := by
    intro n o ho
    obtain ⟨hlen, hleg, -, -⟩ := crank_mem (n + l) 1 o (List.mem_of_getElem? ho)
    have hlen' : o.1.length = (n + l - 1) + 1 := by omega
    obtain ⟨hY0, hYlt, -⟩ := crank_word_greedy hβ hleg hlen'
    set Y := hornerR β o.1 with hYdef
    have hdisp := hCd 1 (one_mem_caps β) (n + l) t o ho
    set δ := Y - x with hδ
    have hδb : |δ| ≤ (Cd + J) / c := by
      rw [le_div_iff₀ hc]
      have e : δ * c = -((t : ℝ) - (c : ℝ) * Y) + j := by rw [hδ, htR, ← hcx]; ring
      have e0 : |δ| * c = |δ * c| := by rw [abs_mul, abs_of_pos hc]
      rw [e0, e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
      exact add_le_add hdisp hjR
    have hδl : |δ / β ^ l| < η := by
      rw [abs_div, abs_of_pos hpl, div_lt_iff₀ hpl]
      have : (Cd + J) / c < η * β ^ l := by
        rw [div_lt_iff₀ hη0] at h1; linarith
      linarith
    have hη1 : η ≤ v₀ / 2 := min_le_left _ _
    have hη2 : η ≤ cmin - 2 * v₀ := min_le_right _ _
    have hxd : x + δ = Y := by rw [hδ]; ring
    obtain ⟨hdig, -⟩ := crank_digits_shift hβ hx0 (by rw [hxd]; exact hY0) hcmin
      (by linarith [(abs_lt.1 hδl).1]) (by linarith [(abs_lt.1 hδl).2])
    rw [hxd] at hdig
    obtain ⟨u', hu', hv⟩ := crank_split n l 1 t o ho
    have hleg2 : LegalFrom β 1 (o.1.take n ++ o.1.drop n) := by rw [List.take_append_drop]; exact hleg
    rw [legalFrom_append] at hleg2
    set ah := capAfter β 1 (o.1.take n) with hah
    have hahc : ah ∈ caps β := capAfter_mem_caps (one_mem_caps β) hleg2.1
    have hah' := caps_mem hahc
    have hdl : (o.1.drop n).length = l := by rw [List.length_drop]; omega
    -- the high word has the value `Y_l(x)`
    have hR : rh β Y l = hornerR β (o.1.drop n) / β ^ l := by
      have := crank_word_rh hβ hleg hlen' (n := n) (by omega)
      rwa [show n + l - 1 + 1 - n = l by omega] at this
    have hYsplit : Y = hornerR β (o.1.take n) * β ^ l + hornerR β (o.1.drop n) := by
      rw [hYdef]
      conv_lhs => rw [← List.take_append_drop n o.1]
      rw [hornerR_append', hdl]
    have hH : hornerR β (o.1.take n) = hornerR β w₀ := by
      have e1 : Yh β Y l = hornerR β (o.1.take n) := by
        have : Yh β Y l = Y / β ^ l - rh β Y l := by unfold rh; ring
        rw [this, hR, hYsplit]; field_simp; ring
      rw [← e1, Yh_eq_of_digits hβ hY0 hx0 hdig]; rfl
    have hHK : hornerK β (o.1.take n) = hornerK β w₀ := by
      apply Subtype.val_injective
      rw [coe_hornerK, coe_hornerK]; exact hH
    have hHR : crankHR β m (o.1.take n) l = crankHR β m w₀ l := by
      have e1 := crank_HR_trace (m := m) c htr' hil (o.1.take n)
      rw [hHK, ← hT] at e1
      exact_mod_cast e1
    have huj : u + j = (u' : ℤ) := by
      have : (t : ℤ) = (crankHR β m w₀ l : ℤ) + u' := by rw [hv, hHR]; push_cast; ring
      rw [hu]; omega
    have hujR : (u' : ℝ) = u + j := by exact_mod_cast huj.symm
    have hjle := (abs_le.1 hjR).2
    -- the range
    have hGl := crank_G_lower (m := m) hP c htr' hil
    have hu'G : u' < crankG β m l := by
      have h7 : 1 + (J : ℝ) < (c : ℝ) * (1 - 2 * v₀) * β ^ l := by
        have hpos : 0 < (c : ℝ) * (1 - 2 * v₀) := mul_pos hc (by linarith)
        rw [div_lt_iff₀ hpos] at h3; linarith
      have e : (c : ℝ) * (1 - 2 * v₀) * β ^ l =
          (c : ℝ) * β ^ l - (c : ℝ) * β ^ l * (2 * v₀) := by ring
      have : (u' : ℝ) < crankG β m l := by linarith
      exact_mod_cast this
    refine ⟨hdig, ⟨by omega, by omega⟩, ?_⟩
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
      have h7 : ((u' : ℝ) + Cd) / c < β ^ l * (2 * v₀) + (1 / 2 + J + Cd) / c := by
        rw [div_lt_iff₀ hc]
        have e : (β ^ l * (2 * v₀) + (1 / 2 + J + Cd) / c) * c =
            (c : ℝ) * β ^ l * (2 * v₀) + (1 / 2 + J + Cd) := by field_simp
        rw [e]; linarith
      have h8 : β ^ l * (2 * v₀) + (1 / 2 + J + Cd) / c + 1 ≤ β ^ l * cmin := by
        rw [div_lt_iff₀ (by linarith)] at h2
        have e : β ^ l * (cmin - 2 * v₀) = β ^ l * cmin - β ^ l * (2 * v₀) := by ring
        linarith
      have h9 : β ^ l * cmin ≤ β ^ l * ah := mul_le_mul_of_nonneg_left (hcmin ah hahc) hpl.le
      linarith [hC'.2]
    have hag := crank_agree hβ l 1 ah u' o' hah'.1 hah'.2 le_rfl ho' hcond
    rw [hu'] at hag
    rw [huj, Int.toNat_natCast, ho', ← hag]
  -- the padded object of `v + j`
  obtain ⟨o, ho, hos⟩ := crank_obj_pad hβ hm bstar t (t + 1 + l) (by omega)
  obtain ⟨hdig, hrange, hlowobj⟩ := key (t + 1) o ho
  refine ⟨hrange, fun n o ho => ?_, ?_⟩
  · -- (a) and (b)
    obtain ⟨hd, -, hlow⟩ := key n o ho
    refine ⟨fun i hi => ?_, hlow⟩
    obtain ⟨hlen, hleg, -, -⟩ := crank_mem (n + l) 1 o (List.mem_of_getElem? ho)
    have hlen' : o.1.length = (n + l - 1) + 1 := by omega
    obtain ⟨hY0, hYlt, hg⟩ := crank_word_greedy hβ hleg hlen'
    rw [← hd i hi]
    by_cases hin : i < n + l
    · have h5 := hg (n + l - 1 - i) (by omega)
      rw [show n + l - 1 - (n + l - 1 - i) = i by omega] at h5
      rw [h5, List.getD_eq_getElem _ _ (by rw [List.length_reverse]; omega),
        List.getD_eq_getElem _ _ (by omega), List.getElem_reverse]
      congr 1
      omega
    · rw [List.getD_eq_default _ _ (by rw [List.length_reverse]; omega)]
      exact (digitAt_eq_zero hβ ((Nat.sInf_le hYlt).trans (by omega))).symm
  · -- (c) the score
    set n := t + 1 with hn
    obtain ⟨hlen, hleg, -, -⟩ := crank_mem (n + l) 1 o (List.mem_of_getElem? ho)
    have hlen' : o.1.length = (n + l - 1) + 1 := by omega
    obtain ⟨hY0, hYlt, -⟩ := crank_word_greedy hβ hleg hlen'
    set Y := hornerR β o.1 with hYdef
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
    have hG : crankScore β m bstar ((v : ℤ) + j) = crankObjScore bstar o := by
      simp only [crankScore, hvj, ↓reduceIte, ← ht, hos]
    have hlow : crankLowScore β m bstar l (u + j).toNat =
        bstar o.2.1 o.2.2 + ((o.1.drop n).sum : ℤ) := by
      unfold crankLowScore
      rw [List.getD_eq_getElem?_getD, hlowobj]
      rfl
    unfold crankPsiShift
    rw [hround, hG, hz, hlow, ← hlowdig, crankObjScore, ← List.sum_take_add_sum_drop o.1 n,
      Nat.cast_add, htake]
    ring

end GelfondSarnak.PisotNumeration
