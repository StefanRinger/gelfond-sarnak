import GelfondSarnak.PisotNumeration.CTermStatement

/-!
# The setup of Section `c:terminal` (proof of `CTermTerminal`)

Paper, Appendix C, Section `c:terminal`:

"Every marker is tested by `D₀A^{R−l−J₀}x_v ∈ U₀`. The upper marker reads all needed digits
below it by the half-open rule. At the lower one, `r_ℓ + jβ^{−ℓ}/c < c_min` for the fixed `j`,
when `w` is large. Hence their high words agree and their lower words are read exactly,
including inputs on greedy cuts."

* `cterm_digits_add`: an increment `δ` with `r_l(x) + δβ^{−l}` below every cap does not change
  the digits at the places `≥ l` (greedy uniqueness, `Pisot.greedy_of_legal`);
* `cterm_marker_read`: at a passed marker the chart of the torus point gives the lift and the
  remainder, hence every digit below the marker;
* `cterm_cyl_eq`: on the common-high-word event the product machine is the actual cylinder;
* `cTermTerminal_holds : CTermTerminal`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata

variable {β : ℝ}

/-- A number with vanishing digits at all places `≥ W` is below `β^W`. -/
theorem cterm_lt_pow_of_digits_zero (hβ : 1 < β) {y : ℝ} (hy : 0 ≤ y) {W : ℕ}
    (h0 : ∀ i, W ≤ i → digitAt β y i = 0) : y < β ^ W := by
  by_contra h
  push Not at h
  have htop : W < topPlace β y := by
    by_contra h'
    push Not at h'
    exact absurd ((lt_pow_topPlace hβ y).trans_le (pow_le_pow_right₀ hβ.le h')) (not_lt.2 h)
  have hpos := digitAt_pos hβ hy (i := topPlace β y - 1) (by omega)
  rw [h0 _ (by omega)] at hpos
  exact lt_irrefl 0 hpos

/-- Paper: c:terminal. If `r_l(x) + δβ^{−l}` stays below every cap, then `x + δ` has the same
digits as `x` at every place `≥ l`, and `r_l(x + δ) = r_l(x) + δβ^{−l}`. -/
theorem cterm_digits_add (hβ : 1 < β) {x δ cmin : ℝ} (hx : 0 ≤ x) (hδ : 0 ≤ δ) {l : ℕ}
    (hcmin : ∀ a ∈ caps β, cmin ≤ a) (h : rh β x l + δ / β ^ l < cmin) :
    (∀ i, l ≤ i → digitAt β (x + δ) i = digitAt β x i) ∧
      rh β (x + δ) l = rh β x l + δ / β ^ l := by
  have hβ0 : 0 < β := by linarith
  have hxd : 0 ≤ x + δ := by linarith
  refine ⟨fun i hi => ?_, ?_⟩
  · set H' := topPlace β (x + δ) + topPlace β x + l + 1 with hH'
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
    have hr0 := (rh_mem hβ hx l).1
    have hg := greedy_of_legal hβ wd 1 s' hs'0 le_rfl hleg
      (by rw [hval]; positivity) (by rw [hval]; exact h.trans_le (hcmin _ hcap))
    have hk : H' - 1 - i < wd.length := by rw [hlen]; omega
    have hdg := hg.1 (H' - 1 - i) hk
    simp only [List.get_eq_getElem, hwd, List.getElem_map, List.getElem_range] at hdg
    have e3 := digitAt_eq hβ hxd (show i ≤ H' - 1 by omega) (by rw [hH1]; exact hxdH)
    have e4 := digitAt_eq hβ hx (show i ≤ H' - 1 by omega) (by rw [hH1]; exact hxH)
    rw [← e3, ← e4, hH1]
    exact hdg
  · refine rh_add hβ hx hδ l ?_
    have hcap : capAfter β 1 (highDigits β x l) ∈ caps β := ⟨_, legal_highDigits hβ hx l, rfl⟩
    exact h.trans_le (hcmin _ hcap)

variable [Fact (IsIntegral ℤ β)]

/-- The marker test point is the unscaled ray point at the level `l + J₀`. -/
theorem cterm_chartPt_eq (hβ : 1 < β) {c : ℝ} {D R l J₀ : ℕ} (hD : 0 < D) (hl : l + J₀ ≤ R)
    (v : ℝ) (k : Fin (dimP β)) :
    (D : ℝ) * (Amul^[R - l - J₀] (cTermPt β c D R v)) k =
      physPoint β (-((v / c) / β ^ (l + J₀))) k := by
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [physPoint_level_scaled hβ (v / c) hD' hl, Nat.sub_sub]
  rfl

/-- Paper: c:terminal and c:quotient-lift. At a passed marker the chart of the torus point
gives the lift `Y_l`, the remainder `r_l` and every digit below `l`. -/
theorem cterm_marker_read (hβ : 1 < β) {J₀ : ℕ} {t v₀ ε η : ℝ}
    (hmk : ∀ x : ℝ, 0 ≤ x → ∀ h : ℕ, J₀ ≤ h → ∀ c : Fin (dimP β) → ℤ,
      (∀ k, |physPoint β (-(x / β ^ h)) k - physPoint β (-(t + v₀ / β ^ J₀)) k - c k| < ε) →
      Yh β x (h - J₀) = β ^ J₀ * (t - ∑ k, (c k : ℝ) * β ^ (k : ℕ)) ∧
      v₀ - η < rh β x (h - J₀) ∧ rh β x (h - J₀) < v₀ + η)
    {c : ℝ} (hc : 0 < c) {D R l : ℕ} (hD : 0 < D) (hl : l + J₀ ≤ R) (v : ℕ)
    (hbox : boxTest D (physPoint β (-(t + v₀ / β ^ J₀))) ε
      (Amul^[R - l - J₀] (cTermPt β c D R v))) :
    Yh β ((v : ℝ) / c) l = β ^ J₀ * (t - ∑ k, (boxVec D (physPoint β (-(t + v₀ / β ^ J₀)))
        (Amul^[R - l - J₀] (cTermPt β c D R v)) k : ℝ) * β ^ (k : ℕ)) ∧
      rh β ((v : ℝ) / c) l = chartRem β D (physPoint β (-(t + v₀ / β ^ J₀))) J₀ t
        (Amul^[R - l - J₀] (cTermPt β c D R v)) ∧
      v₀ - η < rh β ((v : ℝ) / c) l ∧ rh β ((v : ℝ) / c) l < v₀ + η ∧
      ∀ i < l, digitAt β ((v : ℝ) / c) i = dg β (chartRem β D (physPoint β (-(t + v₀ / β ^ J₀)))
        J₀ t (Amul^[R - l - J₀] (cTermPt β c D R v))) (l - 1 - i) := by
  have hβ0 : 0 < β := by linarith
  set x : ℝ := (v : ℝ) / c with hxdef
  have hx : 0 ≤ x := div_nonneg (Nat.cast_nonneg v) hc.le
  set P := physPoint β (-(t + v₀ / β ^ J₀)) with hPdef
  set y := Amul^[R - l - J₀] (cTermPt β c D R v) with hy
  set cv := boxVec D P y with hcv
  have hDy : ∀ k, (D : ℝ) * y k = physPoint β (-(x / β ^ (l + J₀))) k :=
    fun k => cterm_chartPt_eq hβ hD hl (v : ℝ) k
  have hbox' : ∀ k, |physPoint β (-(x / β ^ (l + J₀))) k - P k - cv k| < ε := by
    intro k
    rw [← hDy]
    exact hbox k
  obtain ⟨hY, hr1, hr2⟩ := hmk x hx (l + J₀) (Nat.le_add_left _ _) cv hbox'
  rw [Nat.add_sub_cancel] at hY hr1 hr2
  have hrc : rh β x l = chartRem β D P J₀ t y := by
    unfold chartRem
    have e : (fun k => (D : ℝ) * y k - (boxVec D P y k : ℝ)) =
        fun k => physPoint β (-(x / β ^ (l + J₀))) k - (cv k : ℝ) := by
      funext k; rw [hDy]
    rw [e, phys_sub_fun, phys_physPoint, phys_intVec]
    unfold rh
    rw [hY]
    have h1 : β ^ l ≠ 0 := pow_ne_zero _ hβ0.ne'
    have h2 : β ^ J₀ ≠ 0 := pow_ne_zero _ hβ0.ne'
    rw [pow_add]
    field_simp
    ring
  refine ⟨hY, hrc, hr1, hr2, fun i hi => ?_⟩
  rw [digitAt_eq_dg hβ hx hi, hrc]

omit [Fact (IsIntegral ℤ β)] in
/-- Paper: c:terminal. On the common-high-word event the product machine (lower words of
`(v + j)/c` separately, then the common high word of `v/c`) is the actual cylinder of a
high-first automaton reading the greedy digits and ignoring high zeros. -/
theorem cterm_cyl_eq (hβ : 1 < β) {S : Type} [Fintype S] [DecidableEq S] {h₀ : ℕ}
    (M : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ) (Φ : (Fin h₀ → ℂ) → ℂ) {c : ℝ} (hc : 0 < c)
    (word : ℕ → ℂ)
    (hw : ∀ u K : ℕ, (u : ℝ) / c < β ^ (K + 1) →
      word u = o (M.run (toLetters β (greedyDigitsAt β ((u : ℝ) / c) K)) M.initial))
    {v L W₁ : ℕ} (hW1 : 1 ≤ W₁) (hLW : L ≤ W₁) (htop : topPlace β ((v : ℝ) / c) ≤ W₁)
    (hag : ∀ j : Fin h₀, ∀ i, L ≤ i →
      digitAt β (((v + (j : ℕ) : ℕ) : ℝ) / c) i = digitAt β ((v : ℝ) / c) i) :
    Φ (fun j => word (v + j)) = cTermFinal M (cylTable M o Φ) c L W₁ v := by
  unfold cTermFinal cylTable
  congr 1
  funext j
  have hx : (0 : ℝ) ≤ (v : ℝ) / c := div_nonneg (Nat.cast_nonneg _) hc.le
  have hy : (0 : ℝ) ≤ (((v + (j : ℕ) : ℕ) : ℝ) / c) := div_nonneg (Nat.cast_nonneg _) hc.le
  -- both inputs are below `β^{W₁}`
  have hlt : (((v + (j : ℕ) : ℕ) : ℝ) / c) < β ^ W₁ := by
    refine cterm_lt_pow_of_digits_zero hβ hy fun i hi => ?_
    by_cases hLi : L ≤ i
    · rw [hag j i hLi, digitAt_eq_zero hβ (htop.trans hi)]
    · omega
  have hK : W₁ - 1 + 1 = W₁ := by omega
  have hlt' : (((v + (j : ℕ) : ℕ) : ℝ) / c) < β ^ (W₁ - 1 + 1) := by rw [hK]; exact hlt
  rw [hw (v + j) (W₁ - 1) hlt', greedyDigitsAt_split (L := L) hβ hy (by omega) hlt']
  have hup : digitsFromTo β (((v + (j : ℕ) : ℕ) : ℝ) / c) (W₁ - 1) L =
      digitsFromTo β ((v : ℝ) / c) (W₁ - 1) L := by
    unfold digitsFromTo
    apply List.map_congr_left
    intro i hi
    have := List.mem_range.mp hi
    exact hag j _ (by omega)
  rw [hup, toLetters, List.map_append, Automaton.run_append, lowFirst_run, List.reverse_reverse]
  rfl


theorem cTermA3_pos (β : ℝ) [Fact (IsIntegral ℤ β)] (s : ℕ) : 1 ≤ cTermA3 β s := by
  unfold cTermA3
  have : 0 < 2 ^ s := pow_pos (by norm_num) s
  have : 0 < (dimP β + 1) * (s + 1) := by positivity
  nlinarith

/-- Paper: c:terminal (setup of Section `c:terminal`), proved from weak finiteness through
Lemma `c:marker`. -/
theorem cTermTerminal_holds : CTermTerminal := by
  intro hW β _ hP c hc
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  obtain ⟨cmin, hcmin0, hcmin⟩ := exists_cmin hP
  set v₀ := cmin / 4 with hv₀
  have hv0 : 0 < v₀ := by positivity
  have hvc : ∀ a ∈ caps β, 2 * v₀ < a := fun a ha => by have := hcmin a ha; linarith
  obtain ⟨J₀, t, ε, -, hε, htZ, hmk⟩ := marker' hW hP v₀ hv0 hvc (v₀ / 2) (by positivity)
  refine ⟨⟨J₀, physPoint β (-(t + v₀ / β ^ J₀)), ε⟩, t, v₀, cmin, hε, hv0, htZ, rfl, hcmin,
    by linarith, ?_⟩
  intro h₀
  obtain ⟨w₁, hw₁⟩ := pow_unbounded_of_one_lt (2 * h₀ / (c * cmin)) hβ
  refine ⟨w₁ + 2 * J₀ + 1, fun s w hw D hD v => ?_⟩
  have hA3 := cTermA3_pos β s
  have hR : cTermR β s w = cTermA3 β s * w + w := by unfold cTermR; ring
  have hx : (0 : ℝ) ≤ (v : ℝ) / c := div_nonneg (Nat.cast_nonneg v) hc.le
  -- part 1: every passed marker reads through its chart
  have part1 : ∀ l : ℕ, l + J₀ ≤ cTermR β s w →
      boxTest D (physPoint β (-(t + v₀ / β ^ J₀))) ε
        (Amul^[cTermR β s w - l - J₀] (cTermPt β c D (cTermR β s w) v)) →
      Yh β ((v : ℝ) / c) l = β ^ J₀ * (t - ∑ k, (boxVec D (physPoint β (-(t + v₀ / β ^ J₀)))
          (Amul^[cTermR β s w - l - J₀] (cTermPt β c D (cTermR β s w) v)) k : ℝ) *
            β ^ (k : ℕ)) ∧
        rh β ((v : ℝ) / c) l = chartRem β D (physPoint β (-(t + v₀ / β ^ J₀))) J₀ t
          (Amul^[cTermR β s w - l - J₀] (cTermPt β c D (cTermR β s w) v)) ∧
        v₀ / 2 < rh β ((v : ℝ) / c) l ∧ rh β ((v : ℝ) / c) l < 2 * v₀ ∧
        ∀ i < l, digitAt β ((v : ℝ) / c) i = dg β (chartRem β D (physPoint β
          (-(t + v₀ / β ^ J₀))) J₀ t
            (Amul^[cTermR β s w - l - J₀] (cTermPt β c D (cTermR β s w) v))) (l - 1 - i) := by
    intro l hl hbox
    obtain ⟨h1, h2, h3, h4, h5⟩ := cterm_marker_read hβ hmk hc hD hl v hbox
    exact ⟨h1, h2, by linarith, by linarith, h5⟩
  -- part 2: lower band
  have part2 : ∀ l ∈ cTermLowerBand β s w,
      boxTest D (physPoint β (-(t + v₀ / β ^ J₀))) ε
        (Amul^[cTermR β s w - l - J₀] (cTermPt β c D (cTermR β s w) v)) →
      ∀ j < h₀, rh β ((v : ℝ) / c) l + (j : ℝ) / (c * β ^ l) < cmin ∧
        (∀ i, l ≤ i → digitAt β (((v + j : ℕ) : ℝ) / c) i = digitAt β ((v : ℝ) / c) i) ∧
        rh β (((v + j : ℕ) : ℝ) / c) l = rh β ((v : ℝ) / c) l + (j : ℝ) / (c * β ^ l) := by
    intro l hlb hbox j hj
    rw [cTermLowerBand, Finset.mem_Icc] at hlb
    have hl : l + J₀ ≤ cTermR β s w := by rw [hR]; omega
    obtain ⟨-, -, -, hr2, -⟩ := part1 l hl hbox
    have hwl : w₁ ≤ l := by nlinarith
    have hpow : 2 * h₀ / (c * cmin) < β ^ l := hw₁.trans_le (pow_le_pow_right₀ hβ.le hwl)
    have hpl : 0 < β ^ l := pow_pos hβ0 _
    have hjs : (j : ℝ) / (c * β ^ l) < cmin / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ (by positivity)] at hpow
      have : (j : ℝ) ≤ h₀ := by exact_mod_cast hj.le
      nlinarith
    have hsum : rh β ((v : ℝ) / c) l + (j : ℝ) / (c * β ^ l) < cmin := by
      rw [hv₀] at hr2; linarith
    have hδ : (0 : ℝ) ≤ (j : ℝ) / c := div_nonneg (Nat.cast_nonneg _) hc.le
    have e1 : (j : ℝ) / c / β ^ l = (j : ℝ) / (c * β ^ l) := by rw [div_div]
    have e2 : (v : ℝ) / c + (j : ℝ) / c = (((v + j : ℕ) : ℝ) / c) := by push_cast; ring
    obtain ⟨hd, hr⟩ := cterm_digits_add hβ hx hδ hcmin (l := l) (by rw [e1]; exact hsum)
    rw [e2] at hd
    rw [e2, e1] at hr
    exact ⟨hsum, hd, hr⟩
  refine ⟨part1, part2, ?_⟩
  -- part 3: the cylinder
  intro S _ _ M o Φ word hword W₁ hLW htop hlow
  obtain ⟨l, hlb, hbox⟩ := hlow
  have hlb' := hlb
  rw [cTermLowerBand, Finset.mem_Icc] at hlb'
  have hL1 : 1 ≤ cTermL β s w := by
    have h1 : 1 ≤ w := by omega
    have := Nat.mul_le_mul hA3 h1
    unfold cTermL; omega
  refine cterm_cyl_eq hβ M o Φ hc word hword (hL1.trans hLW) hLW htop fun j i hi => ?_
  have hli : l ≤ i := by
    have : l ≤ cTermL β s w := by unfold cTermL; omega
    omega
  exact (part2 l hlb hbox j j.2).2.1 i hli

end GelfondSarnak.PisotNumeration
