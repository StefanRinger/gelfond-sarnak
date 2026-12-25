import GelfondSarnak.PisotNumeration.CQNegKVec
import GelfondSarnak.PisotNumeration.CCubeLRef

/-!
# Witness paired changes of `c:quadratic-cube` from markers

Paper, Appendix `pisot.tex`, proof of Lemma `c:quadratic-cube`: the witnesses `t = 1` and
`t = a + β` (`a ≥ 2`), `t = 3` and `t = 2 + β` (`a = 1`), "at `z = (−t, 0)` perturbed by
`(−ε₁, ε₂)`". The first reading sees `t`, the second reading sees the conjugate `t'`.

`cqnk_marker_rob`: below a marker the coding of a chart point whose forced remainder lies in
`ctx + (t, t + β^A)β^{−K'}` contains the window of the legal word `l` of `t`
(`ccubeL_marker_reads`); this is a robust change of value `1` replacing `l` by the legal word `l'`
of `t + 1`.

`cqnk_witness`: for an integer vector `v` with embeddings `t₂ = phys v`, `t₁ = cqnC v` and
legal certificates of `t₁, t₁ + 1, t₂, t₂ + 1`, the centre `z = π(L)` with
`phys L = −(t₁ + η)`, `cqnC L = η` (`η > 0` tiny) has a paired change of cost
`(∑l₁' − ∑l₁) + (∑l₂' − ∑l₂)`. In the second reading `𝓡L − v` has embeddings
`(−(t₂ + η), η)`, so both readings are marker windows of the same shape.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory Matrix

variable (q : CQuadData)

set_option maxHeartbeats 1000000 in
/-- Paper: c:quadratic-cube (a marker window is a robust change). -/
theorem cqnk_marker_rob {J₀ : ℕ} {am : Fin (dimP q.β) → ℝ} {ε : ℝ} {c₀ : Fin (dimP q.β) → ℤ}
    (hmark : CCubeKMarker q.β J₀ am ε c₀) {w : List ℕ} (hw : Legal q.β w) {H : ℕ} {A : ℤ}
    {l l' : List ℕ} (hl : Legal q.β l) (hl' : Legal q.β l')
    (hH : A + g0 q.β + l.length ≤ H) (hH' : A + g0 q.β + l'.length ≤ H) {t : ℝ}
    (ht : t = hornerR q.β l * q.β ^ (A + (g0 q.β : ℤ)))
    (ht1 : t + 1 = hornerR q.β l' * q.β ^ (A + (g0 q.β : ℤ)))
    {X : Fin (dimP q.β) → ℝ} {y : ℝ} (hX : ∀ i, |X i - am i| < ε / 2)
    (hrem : ccubeKRem q.β J₀ c₀ X =
      hornerR q.β w / q.β ^ w.length + y / q.β ^ (w.length + g0 q.β + H))
    (hy : t < y) (hy' : y < t + q.β ^ A) (z : CTorV q.β) {k : ℕ}
    (hk : k = J₀ + (w.length + g0 q.β + H)) (hz : cqnkInv q k z = ctorProj X) :
    ∃ σ : ℝ, CQNegKRob q z k (J₀ + w.length + (ccubeLWin q.β H A l).length)
      (J₀ + w.length, ccubeLWin q.β H A l, ccubeLWin q.β H A l') σ := by
  have hP := q.isPisot
  have hβ : 1 < q.β := q.one_lt
  have hβ0 := q.beta_pos
  obtain ⟨hlen', hdelta⟩ := ccubeL_win_delta (J₀ := J₀) hβ hH hH' ht ht1 w
  set K' := w.length + g0 q.β + H with hK'
  have hpK : 0 < q.β ^ K' := pow_pos hβ0 _
  set Clip : ℝ := q.β ^ J₀ * (∑ k : Fin (dimP q.β), q.β ^ (k : ℕ)) with hClip
  have hClip0 : 0 ≤ Clip := by positivity
  set g : ℝ := min (y - t) (t + q.β ^ A - y) / q.β ^ K' with hg
  have hg0 : 0 < g := div_pos (lt_min (by linarith) (by linarith)) hpK
  set σ : ℝ := min (ε / 2) (g / (2 * (Clip + 1))) with hσ
  have hε : 0 < ε := by
    have := hX (cqnI0 q)
    have := abs_nonneg (X (cqnI0 q) - am (cqnI0 q))
    linarith
  have hσ0 : 0 < σ := lt_min (by positivity) (by positivity)
  have hσε : σ ≤ ε / 2 := min_le_left _ _
  have hσg : Clip * σ < g := by
    have h1 : σ ≤ g / (2 * (Clip + 1)) := min_le_right _ _
    have h2 : Clip * σ ≤ Clip * (g / (2 * (Clip + 1))) := mul_le_mul_of_nonneg_left h1 hClip0
    have h3 : Clip * (g / (2 * (Clip + 1))) < g := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  refine ⟨σ, ⟨⟨ccubeL_win_guarded hβ hl H A, ccubeL_win_guarded hβ hl' H A, hlen', le_rfl⟩,
    by rw [hk]; exact hdelta, hσ0, ?_⟩⟩
  intro p' hp' wd hwd
  rw [hz] at hp'
  obtain ⟨yy, rfl, hyy⟩ := cqnk_lift p' X hp'
  have hyybox : yy ∈ ctorBox am ε := by
    intro i
    have h1 := hyy i
    have h2 := hX i
    calc |yy i - am i| ≤ |yy i - X i| + |X i - am i| := by
          rw [show yy i - am i = (yy i - X i) + (X i - am i) by ring]; exact abs_add_le _ _
      _ < ε := by linarith
  have hlip := ccubeL_rem_lip hP J₀ c₀ yy X (r := σ) (fun k => (hyy k).le)
  rw [hrem] at hlip
  have hlo := ccubeL_win_lo hβ hH w
  have hhi := ccubeL_win_hi hβ hH w
  rw [← ht] at hlo hhi
  have hu : Legal q.β (w ++ ccubeLWin q.β H A l) := by
    unfold Legal
    rw [legalFrom_append]
    exact ⟨hw, (ccube_guarded_cap hP (ccubeL_win_guarded hβ hl H A)
      (capAfter_mem_caps (one_mem_caps q.β) hw)).1⟩
  have hcap : capAfter q.β 1 (w ++ ccubeLWin q.β H A l) = 1 := by
    rw [capAfter_append]
    exact (ccube_guarded_cap hP (ccubeL_win_guarded hβ hl H A)
      (capAfter_mem_caps (one_mem_caps q.β) hw)).2
  have hg1 : g ≤ (y - t) / q.β ^ K' := div_le_div_of_nonneg_right (min_le_left _ _) hpK.le
  have hg2 : g ≤ (t + q.β ^ A - y) / q.β ^ K' :=
    div_le_div_of_nonneg_right (min_le_right _ _) hpK.le
  have h0 : hornerR q.β (w ++ ccubeLWin q.β H A l) / q.β ^ (w ++ ccubeLWin q.β H A l).length <
      ccubeKRem q.β J₀ c₀ yy := by
    rw [hlo]
    have e1 : (y - t) / q.β ^ K' = y / q.β ^ K' - t / q.β ^ K' := sub_div _ _ _
    have := (abs_le.1 hlip).1
    linarith
  have h1 : ccubeKRem q.β J₀ c₀ yy <
      (hornerR q.β (w ++ ccubeLWin q.β H A l) + 1) / q.β ^ (w ++ ccubeLWin q.β H A l).length := by
    rw [hhi]
    have e1 : (t + q.β ^ A - y) / q.β ^ K' = (t + q.β ^ A) / q.β ^ K' - y / q.β ^ K' := sub_div _ _ _
    have := (abs_le.1 hlip).2
    linarith
  have hn : 0 + J₀ + (w ++ ccubeLWin q.β H A l).length ≤
      J₀ + w.length + (ccubeLWin q.β H A l).length := by
    rw [List.length_append]; omega
  have := ccubeL_has_right (ccubeL_marker_reads hP hmark hyybox (m := 0) (by simp) hu hcap h0 h1
    hn wd hwd)
  simpa using this

set_option maxHeartbeats 4000000 in
/-- Paper: c:quadratic-cube (a witness paired change). For an integer vector `v` with
embeddings `t₂ = phys v`, `t₁ = cqnC v` and legal certificates `t_r = l_r β^{E_r}`,
`t_r + 1 = l_r' β^{E_r}`, some centre point has a paired change of cost
`(∑l₁' − ∑l₁) + (∑l₂' − ∑l₂)`. -/
theorem cqnk_witness (hq : q.σ = -1) {J₀ : ℕ} {am : Fin (dimP q.β) → ℝ} {ε : ℝ}
    {c₀ : Fin (dimP q.β) → ℤ} (hmark : CCubeKMarker q.β J₀ am ε c₀) (hε : 0 < ε)
    (vZ : Fin (dimP q.β) → ℤ) {E₁ E₂ : ℤ} {l₁ l₁' l₂ l₂' : List ℕ}
    (hl₁ : Legal q.β l₁) (hl₁' : Legal q.β l₁') (hl₂ : Legal q.β l₂) (hl₂' : Legal q.β l₂')
    (h₁ : cqnC q (fun i => (vZ i : ℝ)) = hornerR q.β l₁ * q.β ^ E₁)
    (h₁' : cqnC q (fun i => (vZ i : ℝ)) + 1 = hornerR q.β l₁' * q.β ^ E₁)
    (h₂ : phys q.β (fun i => (vZ i : ℝ)) = hornerR q.β l₂ * q.β ^ E₂)
    (h₂' : phys q.β (fun i => (vZ i : ℝ)) + 1 = hornerR q.β l₂' * q.β ^ E₂) :
    ∃ z : CTorV q.β, CQNegKPair q z (((l₁'.sum : ℤ) - l₁.sum) + ((l₂'.sum : ℤ) - l₂.sum)) := by
  classical
  have hP := q.isPisot
  have hβ : 1 < q.β := q.one_lt
  have hβ0 := q.beta_pos
  obtain ⟨-, -, -, hg1, hg0⟩ := q.neg_range hq
  have hgam : q.γ = -1 / q.β := q.neg_gamma hq
  set vR : Fin (dimP q.β) → ℝ := fun i => (vZ i : ℝ) with hvR
  set t₁ := cqnC q vR with ht₁
  set t₂ := phys q.β vR with ht₂
  -- the marker point and the context
  have ha : am ∈ ctorBox am ε := fun k => by simp [hε]
  obtain ⟨hρa0, hρa1⟩ := ccubeK_rem_lt_one hmark ha
  set ρa := ccubeKRem q.β J₀ c₀ am with hρa
  obtain ⟨nw, hnw⟩ := ccubeL_exists_pow_gt hβ (16 / ε)
  set w := ccubeGreedy q.β nw ρa with hw
  have hwlen : w.length = nw := ccube_length_greedy nw ρa
  have hwleg : Legal q.β w := legalFrom_greedy hβ nw ρa 1 hρa0.le hρa1 le_rfl
  set ctx := hornerR q.β w / q.β ^ nw with hctx
  have hpre : hornerR q.β w + (betaMap q.β)^[nw] ρa = q.β ^ nw * ρa :=
    pre_add_iterate hβ0.le hρa0.le hρa1 nw
  have hpnw : 0 < q.β ^ nw := pow_pos hβ0 _
  have hctx1 : ctx ≤ ρa := by
    have : hornerR q.β w ≤ q.β ^ nw * ρa := by
      have h0 := (iterate_betaMap_mem (β := q.β) hρa0.le hρa1 nw).1
      linarith
    rw [hctx, div_le_iff₀ hpnw]; linarith
  have hctx2 : ρa - ctx < ε / 16 := by
    have h1 := (iterate_betaMap_mem (β := q.β) hρa0.le hρa1 nw).2
    have h2 : ρa - ctx < 1 / q.β ^ nw := by
      rw [hctx, sub_div' (hpnw.ne'), div_lt_div_iff_of_pos_right hpnw]
      linarith
    have h3 : 1 / q.β ^ nw < ε / 16 := by
      rw [div_lt_div_iff₀ hpnw (by positivity)]
      rw [div_lt_iff₀ hε] at hnw
      linarith
    linarith
  -- integer vectors
  set cvZ : Fin (dimP q.β) → ℤ := calgAinvN q.β ^ nw *ᵥ cqnkHV q w with hcvZ
  have hcv : phys q.β (fun i => (cvZ i : ℝ)) = ctx := by
    rw [hcvZ, ← cqnk_act_int, cqn_phys_Ainv_pow, cqnk_phys_HV]
  set μZ : Fin (dimP q.β) → ℤ := calgAinvN q.β ^ J₀ *ᵥ (-cvZ - c₀) with hμZ
  set μ : Fin (dimP q.β) → ℝ := fun i => (μZ i : ℝ) with hμ
  set Pc := phys q.β (fun i => (c₀ i : ℝ)) with hPc
  have hPμ : phys q.β μ = (-ctx - Pc) / q.β ^ J₀ := by
    rw [hμ, hμZ, ← cqnk_act_int, cqn_phys_Ainv_pow, cqnk_cast_sub, cqnk_cast_neg, cqnk_phys_sub,
      cqnk_phys_neg, hcv]
  have hPa : phys q.β am = (-ρa - Pc) / q.β ^ J₀ := by
    have : ρa = -(q.β ^ J₀ * phys q.β am + Pc) := by
      rw [hρa, ccubeKRem, phys_add, cqn_phys_Amul_iter]
    rw [this]; field_simp; ring
  have hpJ : 1 ≤ q.β ^ J₀ := one_le_pow₀ hβ.le
  have hdP : 0 ≤ phys q.β μ - phys q.β am ∧ phys q.β μ - phys q.β am ≤ ε / 16 := by
    rw [hPμ, hPa, div_sub_div_same]
    have e : (-ctx - Pc - (-ρa - Pc)) = ρa - ctx := by ring
    rw [e]
    refine ⟨div_nonneg (by linarith) (by positivity), ?_⟩
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  -- the stable coordinate
  set D₀ := cqnC q am - cqnC q μ with hD₀
  set θ : ℝ := if 0 ≤ D₀ then ε / 8 else -(ε / 8) with hθ
  set D := D₀ + θ with hD
  have hθabs : |θ| = ε / 8 := by
    rw [hθ]; split_ifs
    · exact abs_of_pos (by positivity)
    · rw [abs_neg]; exact abs_of_pos (by positivity)
  have hDne : D ≠ 0 := by
    rw [hD, hθ]; split_ifs with h
    · have : 0 < ε / 8 := by positivity
      linarith
    · push Not at h
      have : 0 < ε / 8 := by positivity
      linarith
  -- the heights
  set A₁ : ℤ := E₁ - g0 q.β with hA₁
  set A₂ : ℤ := E₂ - g0 q.β with hA₂
  obtain ⟨ND, hND⟩ := ccubeL_exists_pow_gt hβ |D|
  obtain ⟨HT, hHT⟩ := ccubeL_exists_pow_gt hβ (8 * (|t₁| + |t₂| + |D|) / ε)
  set H₀ : ℕ := (E₁ + l₁.length).toNat + (E₁ + l₁'.length).toNat + (E₂ + l₂.length).toNat +
    (E₂ + l₂'.length).toNat + ((ND : ℤ) - A₁).toNat + ((ND : ℤ) - A₂).toNat + HT with hH₀
  set par : ℕ := if 0 < (-1 : ℝ) ^ (J₀ + (nw + g0 q.β + H₀)) * D then 0 else 1 with hpar
  set H := H₀ + par with hH
  set k := J₀ + (nw + g0 q.β + H) with hk
  have hsign : 0 < (-1 : ℝ) ^ k * D := by
    rw [hk, hH, hpar]
    split_ifs with h
    · simpa using h
    · push Not at h
      have hne : (-1 : ℝ) ^ (J₀ + (nw + g0 q.β + H₀)) * D ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (by norm_num)) hDne
      have hlt := lt_of_le_of_ne h hne
      rw [show J₀ + (nw + g0 q.β + (H₀ + 1)) = (J₀ + (nw + g0 q.β + H₀)) + 1 by ring, pow_succ]
      linarith
  have hpk : 0 < q.β ^ k := pow_pos hβ0 _
  have hγk : q.γ ^ k = (-1) ^ k / q.β ^ k := by rw [hgam, div_pow]
  set η := q.γ ^ k * D with hη
  have hηβ : η * q.β ^ k = |D| := by
    have e : η * q.β ^ k = (-1) ^ k * D := by rw [hη, hγk]; field_simp
    rw [e, ← abs_of_pos hsign, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hη0 : 0 < η := by
    have : 0 < η * q.β ^ k := by rw [hηβ]; exact abs_pos.2 hDne
    exact pos_of_mul_pos_left this hpk.le
  have hkH : H₀ ≤ k := by omega
  have hηD : η ≤ |D| := by
    have : 1 ≤ q.β ^ k := one_le_pow₀ hβ.le
    nlinarith
  have hηA : ∀ A : ℤ, (ND : ℤ) - A ≤ H₀ → η < q.β ^ A := by
    intro A hA
    have h1 : (ND : ℤ) ≤ A + k := by omega
    have h2 : q.β ^ ND ≤ q.β ^ (A + (k : ℤ)) := by
      rw [ccubeL_pow_eq_zpow]; exact zpow_le_zpow_right₀ hβ.le h1
    rw [zpow_add₀ hβ0.ne', zpow_natCast] at h2
    have : η * q.β ^ k < q.β ^ A * q.β ^ k := by rw [hηβ]; linarith
    exact lt_of_mul_lt_mul_right this hpk.le
  have hyk : ∀ tr : ℝ, |tr| ≤ |t₁| + |t₂| → |tr + η| / q.β ^ k < ε / 8 := by
    intro tr htr
    have h1 : |tr + η| ≤ |t₁| + |t₂| + |D| := by
      have := abs_add_le tr η
      rw [abs_of_pos hη0] at this
      linarith
    have h2 : q.β ^ HT ≤ q.β ^ k := pow_le_pow_right₀ hβ.le (by omega)
    rw [div_lt_iff₀ hpk]
    rw [div_lt_iff₀ hε] at hHT
    nlinarith [abs_nonneg t₁, abs_nonneg t₂, abs_nonneg D]
  -- generic chart facts
  have hremgen : ∀ (X : Fin (dimP q.β) → ℝ) (y : ℝ), phys q.β X = -y / q.β ^ k + phys q.β μ →
      ccubeKRem q.β J₀ c₀ X = hornerR q.β w / q.β ^ w.length +
        y / q.β ^ (w.length + g0 q.β + H) := by
    intro X y hX
    rw [ccubeKRem, phys_add, cqn_phys_Amul_iter, hX, hPμ, hwlen, hk]
    rw [← hPc, hctx]
    field_simp
    ring
  have hboxgen : ∀ (X : Fin (dimP q.β) → ℝ) (y : ℝ), phys q.β X = -y / q.β ^ k + phys q.β μ →
      cqnC q X = D + cqnC q μ → |y| / q.β ^ k < ε / 8 → ∀ i, |X i - am i| < ε / 2 := by
    intro X y hX hCX hy i
    refine (cqnk_coord_le q hq (X - am) i).trans_lt ?_
    rw [cqnk_phys_sub, cqnC_sub, hX, hCX]
    have e1 : D + cqnC q μ - cqnC q am = θ := by rw [hD, hD₀]; ring
    rw [e1, hθabs]
    have e2 : -y / q.β ^ k + phys q.β μ - phys q.β am =
        -(y / q.β ^ k) + (phys q.β μ - phys q.β am) := by ring
    rw [e2]
    have h3 : |-(y / q.β ^ k) + (phys q.β μ - phys q.β am)| ≤ |y| / q.β ^ k + ε / 16 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_div, abs_of_pos hpk, abs_of_nonneg hdP.1]
      linarith [hdP.2]
    linarith
  have hHgen : ∀ (E : ℤ) (l : List ℕ), (E + l.length).toNat ≤ H₀ →
      E - g0 q.β + g0 q.β + l.length ≤ H := by
    intro E l hEl
    have := Int.self_le_toNat (E + l.length)
    omega
  have hcert : ∀ (E : ℤ) (l : List ℕ) (t : ℝ), t = hornerR q.β l * q.β ^ E →
      t = hornerR q.β l * q.β ^ (E - g0 q.β + (g0 q.β : ℤ)) := by
    intro E l t ht; rw [sub_add_cancel]; exact ht
  -- the centre
  set L := cqnkVec q (-(t₁ + η)) η with hL
  have hPL : phys q.β L = -(t₁ + η) := cqnk_phys_vec q hq _ _
  have hCL : cqnC q L = η := cqnk_C_vec q hq _ _
  set z : CTorV q.β := ctorProj L with hz
  have hγk0 : q.γ ^ k ≠ 0 := pow_ne_zero _ (cqn_gamma_ne q)
  -- the first reading
  set X₁ := cqnAct q (calgAinvN q.β ^ k) L + μ with hX₁
  have hz1 : cqnkInv q k z = ctorProj X₁ := by
    rw [hz, cqnkInv_proj, hX₁, hμ, ctorProj_add_intVec]
  have hPX₁ : phys q.β X₁ = -(t₁ + η) / q.β ^ k + phys q.β μ := by
    rw [hX₁, phys_add, cqn_phys_Ainv_pow, hPL]
  have hCX₁ : cqnC q X₁ = D + cqnC q μ := by
    rw [hX₁, cqnC_add, cqnC_Ainv_pow, hCL, hη, mul_div_cancel_left₀ _ hγk0]
  have ht1abs : |t₁| ≤ |t₁| + |t₂| := by linarith [abs_nonneg t₂]
  have ht2abs : |t₂| ≤ |t₁| + |t₂| := by linarith [abs_nonneg t₁]
  have hA₁H : (ND : ℤ) - A₁ ≤ H₀ := by
    have := Int.self_le_toNat ((ND : ℤ) - A₁); omega
  have hA₂H : (ND : ℤ) - A₂ ≤ H₀ := by
    have := Int.self_le_toNat ((ND : ℤ) - A₂); omega
  obtain ⟨σ₁, hrob₁⟩ := cqnk_marker_rob q hmark hwleg hl₁ hl₁'
    (hHgen E₁ l₁ (by omega)) (hHgen E₁ l₁' (by omega)) (hcert E₁ l₁ t₁ h₁)
    (hcert E₁ l₁' (t₁ + 1) h₁')
    (hboxgen X₁ (t₁ + η) hPX₁ hCX₁ (hyk t₁ ht1abs)) (hremgen X₁ (t₁ + η) hPX₁)
    (by linarith) (by linarith [hηA A₁ hA₁H]) z (by rw [hwlen]) hz1
  -- the second reading
  set X₂ := cqnAct q (calgAinvN q.β ^ k) (cqnAct q (cqnRefl q) L) +
    fun i => ((μZ - calgAinvN q.β ^ k *ᵥ vZ) i : ℝ) with hX₂
  have hvk : (fun i => ((calgAinvN q.β ^ k *ᵥ vZ) i : ℝ)) = cqnAct q (calgAinvN q.β ^ k) vR :=
    (cqnk_act_int q _ vZ).symm
  have hz2 : cqnkInv q k (cqnkR q z) = ctorProj X₂ := by
    rw [hz, cqnkR_proj, cqnkInv_proj, hX₂, ctorProj_add_intVec]
  have hPX₂ : phys q.β X₂ = -(t₂ + η) / q.β ^ k + phys q.β μ := by
    rw [hX₂, phys_add, cqn_phys_Ainv_pow, cqn_phys_refl, hCL, cqnk_cast_sub, cqnk_phys_sub, hvk,
      cqn_phys_Ainv_pow, ← ht₂]
    ring
  have hCX₂ : cqnC q X₂ = D + cqnC q μ := by
    rw [hX₂, cqnC_add, cqnC_Ainv_pow, cqnC_refl, hPL, cqnk_cast_sub, cqnC_sub, hvk,
      cqnC_Ainv_pow, ← ht₁]
    have : D = η / q.γ ^ k := by rw [hη, mul_div_cancel_left₀ _ hγk0]
    rw [this]
    field_simp
    ring
  obtain ⟨σ₂, hrob₂⟩ := cqnk_marker_rob q hmark hwleg hl₂ hl₂'
    (hHgen E₂ l₂ (by omega)) (hHgen E₂ l₂' (by omega)) (hcert E₂ l₂ t₂ h₂)
    (hcert E₂ l₂' (t₂ + 1) h₂')
    (hboxgen X₂ (t₂ + η) hPX₂ hCX₂ (hyk t₂ ht2abs)) (hremgen X₂ (t₂ + η) hPX₂)
    (by linarith) (by linarith [hηA A₂ hA₂H]) (cqnkR q z) (by rw [hwlen]) hz2
  refine ⟨z, _, _, _, σ₁, _, _, _, σ₂, hrob₁, hrob₂, ?_⟩
  simp only [cqnkCost, ccubeL_win_sum]

end GelfondSarnak.PisotNumeration
