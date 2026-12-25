import GelfondSarnak.LocalLaws.MixedLargeQLocF

/-!
# Mixed character bounds, case Q: the local estimate

Paper, Appendix `pisot-laws.tex`, Section `cllt:jointtree`, case Q (`MixedLocalStatementQ`):
Lemma `c:upper-tree` with the root congruence `R_0` and `ξ = 1/T_*` on the upper frame, the
integer-base lower selection on the cube vertices (`mixedQ_tree_lower`: Lemma `b:sp-lowerdraw`,
Lemma `a:grid-stability`, Lemma `b:lem-randomoffsets`) and Hölder over the bounded data mass
(Jensen). Assembly as in `PisotNumeration.COst.costm_local` and `mixedLocalZ_holds`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Polynomial

/-- The lower factors of case Q have modulus at most one. -/
theorem mixedQLower_norm_le (sh : MixedQShape) (ε N α : ℝ) (G : Fin sh.ng → ℝ → ℂ)
    (hG : MixedQZeckSmooth sh.s N G) (i : Fin sh.ng) (j : Fin 1) (y : ℝ) :
    ‖mixedQLower sh ε N α G i j y‖ ≤ 1 := by
  unfold mixedQLower
  obtain ⟨g, -, hg1, -, hGg⟩ := hG i
  rw [norm_mul, norm_prod, hGg]
  simp only [norm_digitWindow, Finset.prod_const_one, mul_one]
  exact hg1 _

set_option maxHeartbeats 4000000 in
/-- Paper: Section `cllt:jointtree`, case Q (`MixedLocalStatementQ`): Lemma `c:upper-tree`
(with `K_q = q`, `F_0 = 10001`, root congruence `R_0`, `α = 1/T_*`), the integer-base lower
selection `mixedQ_tree_lower` for every number `A ≤ A_max` of directions, and Hölder
`cloc_final` over the bounded data mass. -/
theorem mixedLocalQ_holds : MixedLocalStatementQ := by
  classical
  intro sh d₀
  have hq1 : (1 : ℝ) ≤ (sh.q : ℝ) := by exact_mod_cast (by have := sh.q_ge; omega : 1 ≤ sh.q)
  have hq0 : (0 : ℝ) < (sh.q : ℝ) := by linarith
  obtain ⟨εU, hεU, hU⟩ := upperTree_holds sh.s d₀ sh.ng 1 sh.cs.nfam 2 1 sh.cs.C₀ sh.cs.CA
    sh.cs.cgrid sh.cs.υ 10001 sh.cs.Lb (sh.q : ℝ) sh.s_pos (by norm_num) sh.cs.C₀_nonneg
    sh.cs.CA_nonneg sh.cs.cgrid_pos sh.cs.υ_pos sh.cs.υ_le (by norm_num) sh.cs.Lb_pos hq1
  refine ⟨min εU (1 / 100), lt_min hεU (by norm_num), fun ε hε hεlt => ?_⟩
  have hεU' : ε < εU := lt_of_lt_of_le hεlt (min_le_left _ _)
  have hε100 : ε ≤ 1 / 100 := (lt_of_lt_of_le hεlt (min_le_right _ _)).le
  obtain ⟨CU, cU, NU, Amax, hcU, hUε⟩ := hU ε hε hεU'
  set MB : ℝ := max sh.massBound 0 with hMB
  have hMB0 : 0 ≤ MB := le_max_right _ _
  set CU' : ℝ := max CU 0 with hCU'
  have hCU'0 : 0 ≤ CU' := le_max_right _ _
  set SB : ℝ := |sh.cs.slopeBound| with hSB
  obtain ⟨cL, KL, hcL, hKL, hTL⟩ :=
    mixedQ_tree_lower sh ε hε Amax MB CU' SB hMB0 hCU'0 (abs_nonneg _)
  -- the scale
  set X₀ : ℝ := max 4 ((mixedQAdisc sh ε Amax + 2 : ℕ) : ℝ) with hX₀
  obtain ⟨Ns, hNs⟩ := mixedQ_scale sh.q_ge hε X₀ (le_trans (by norm_num) (le_max_left _ _))
  set p : ℕ := 2 ^ Amax with hp
  have hp1 : 1 ≤ p := Nat.one_le_two_pow
  set c' : ℝ := min cL (min (4 * cU) 4) with hc'
  have hc'0 : 0 < c' := lt_min hcL (lt_min (by positivity) (by norm_num))
  set Ce : ℝ := MB * ((2 ^ Amax * sh.ng : ℕ) : ℝ) * 2 with hCe
  have hCe0 : 0 ≤ Ce := by positivity
  set K : ℝ := ((Amax : ℝ) + 1) * (KL + Ce) + MB * CU' with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨(MB ^ (p - 1) * K) ^ (1 / (p : ℝ)), c' / p, max NU Ns,
    div_pos hc'0 (by exact_mod_cast hp1), fun N hN => ?_⟩
  have hNU : NU ≤ N := le_trans (le_max_left _ _) hN
  obtain ⟨hN1, hQX, hqN⟩ := hNs N (le_trans (le_max_right _ _) hN)
  set Q := mixedQRadix sh.q ε N with hQdef
  have hQ4r : (4 : ℝ) ≤ Q := le_trans (le_max_left _ _) hQX
  have hQ4 : 4 ≤ Q := by exact_mod_cast hQ4r
  have hAQ : mixedQAdisc sh ε Amax + 2 ≤ Q := by
    have h := le_trans (le_max_right _ _) hQX
    exact_mod_cast h
  have hQr1 : (1 : ℝ) < Q := by linarith
  have hok : MixedQScaleOK sh.q ε N := mixedQ_scaleOK sh.q_ge hε hN1 hQr1 hqN
  have hQ1 : (1 : ℝ) ≤ Q := hQr1.le
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hQ2 : (2 : ℝ) ≤ Q := by linarith
  obtain ⟨hT1, hTQ⟩ := mixedQ_T_le hQ2
  have hQle := mixedQ_radix_le sh.q_ge hε hN1.le
  have hQge := mixedQ_radix_ge sh.q_ge hε hN1.le
  rw [← hQdef] at hQle hQge
  intro fr hfr data hyp tw htw f hf α G hG
  set Fl : Fin sh.ng → Fin 1 → ℝ → ℂ := mixedQLower sh ε N α G with hFldef
  have hFl : ∀ i j y, ‖Fl i j y‖ ≤ 1 := mixedQLower_norm_le sh ε N α G hG
  set Ts : ℝ := (mixedQTstar sh.q sh.s ε N : ℝ) with hTs
  have hR01 : 1 ≤ mixedQR0 sh.q sh.s ε N := by
    unfold mixedQR0
    split_ifs
    · exact le_rfl
    · exact Nat.one_le_pow _ _ (by omega)
  have hR0le := mixedQ_R0_le (s := sh.s) hε hε100 hok sh.q_ge
  -- the upper tree for every datum of positive mass
  have hUT : ∀ ι : Fin data.count, ∃ (A' B : ℕ), A' ≤ Amax ∧ (0 < data.mass ι →
      UpperTreeConclusion sh.s A' B N (Q : ℝ) CU cU (mixedQT sh.q ε N) (data.datum ι).step
        (mixedQR0 sh.q sh.s ε N) (tw ι) (data.datum ι).P fr.grp fr.v (f ι)
        (fun m => (data.datum ι).lead sh.g₀ * (fun _ : Fin 1 => 1 / Ts) m)) := by
    intro ι
    by_cases hm : 0 < data.mass ι
    swap
    · exact ⟨0, 0, Nat.zero_le _, fun h => absurd h hm⟩
    have hroot : ∀ b, CUpRootTest sh.s (mixedQR0 sh.q sh.s ε N) N sh.cs.υ
        (fun m => (data.datum ι).lead (fr.grp b) * fr.v b m)
        (fun m => (data.datum ι).lead sh.g₀ * (fun _ : Fin 1 => 1 / Ts) m) := by
      intro b
      have e : (fun m : Fin 1 => (data.datum ι).lead sh.g₀ * (fun _ : Fin 1 => 1 / Ts) m) =
          fun _ => (data.datum ι).lead sh.g₀ / Ts := by
        funext m; rw [mul_one_div]
      rw [e]
      exact hyp.root ι hm b
    obtain ⟨A', B, hA, hC⟩ := hUε N (Q : ℝ) hNU
      (by rw [div_le_iff₀ hq0] at hQge; linarith)
      (le_trans hQle (le_mul_of_one_le_left (Real.rpow_nonneg (by linarith) _) hq1))
      fr.L fr.grp fr.fam fr.ht fr.v fr.R (f ι)
      (data.datum ι).P (data.datum ι).lead (data.datum ι).step (mixedQR0 sh.q sh.s ε N)
      (mixedQT sh.q ε N) (tw ι) (fun _ : Fin 1 => 1 / Ts) sh.g₀ hfr.band hfr.card hfr.grid (hf ι)
      (fun i j => by
          have hd : ((data.datum ι).P i j).natDegree = sh.s := (data.datum ι).degree_eq i j
          exact ⟨hd.le, by rw [← hd]; exact (data.datum ι).lead_eq i j⟩)
      (data.datum ι).step_pos (htw ι) hR01 hR0le hroot hT1 hTQ
    exact ⟨A', B, hA, fun _ => hC⟩
  choose Aι Bι hAι hconc using hUT
  let good : Fin data.count → Prop := fun ι => 0 < data.mass ι
  let pA : Fin (Amax + 1) → Fin data.count → Prop := fun A' ι => A'.val = Aι ι ∧ good ι
  have hH : ∀ (A' : Fin (Amax + 1)) (ι : Fin data.count), ∃ (B' : ℕ) (h : CUpHistory A'.val B'),
      pA A' ι → ClocTreeGood sh.s A'.val B' N (Q : ℝ) CU cU (mixedQT sh.q ε N)
        (data.datum ι).step (mixedQR0 sh.q sh.s ε N) (tw ι) (data.datum ι).P fr.grp fr.v (f ι)
        (fun m => (data.datum ι).lead sh.g₀ * (fun _ : Fin 1 => 1 / Ts) m) h := by
    intro A' ι
    by_cases hpA : pA A' ι
    · have h := hconc ι hpA.2
      rw [← hpA.1] at h
      obtain ⟨hist, hg⟩ := h
      exact ⟨Bι ι, hist, fun _ => hg⟩
    · exact ⟨1, clocTrivHist A'.val, fun h => absurd h hpA⟩
  choose BH hist hgood using hH
  obtain ⟨bad, hbadm, hbad⟩ := hyp.slope
  have hbadm' : mixedQEventMass data N bad ≤ SB * (Q : ℝ)⁻¹ :=
    hbadm.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (inv_nonneg.2 hQ0.le))
  -- the defect
  set δ : ℝ := distZ (((sh.q : ℝ) - 1) * α) ^ 2 with hδ
  have hδ0 : 0 ≤ δ := sq_nonneg _
  have hδ4 : δ ≤ 1 / 4 := by
    have h1 : distZ (((sh.q : ℝ) - 1) * α) ≤ 1 / 2 := by
      unfold distZ; exact abs_sub_round _
    have h0 : 0 ≤ distZ (((sh.q : ℝ) - 1) * α) := abs_nonneg _
    rw [hδ]; nlinarith
  have hc'δ : c' * δ ≤ 1 := by
    have : c' ≤ 4 := (min_le_right _ _).trans (min_le_right _ _)
    nlinarith
  -- `N^{-A_*} ≤ Q^{-c'δ}`
  have hNQ : N ^ (-mixedAstar sh.s) ≤ (Q : ℝ) ^ (-(c' * δ)) := by
    have hA1 : 1 ≤ mixedAstar sh.s := by
      unfold mixedAstar; have : (0 : ℝ) ≤ sh.s := Nat.cast_nonneg _; linarith
    have h1 : N ^ (-mixedAstar sh.s) ≤ N ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith)
    have hQN : (Q : ℝ) ≤ N := by
      refine hQle.trans ?_
      calc N ^ ε ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith)
        _ = N := Real.rpow_one N
    have h2 : N ^ (-(1 : ℝ)) ≤ (Q : ℝ) ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg_one, Real.rpow_neg_one]
      exact inv_anti₀ hQ0 hQN
    exact h1.trans (h2.trans (cloc_rpow_anti hQ1 hc'δ))
  have hSA : ∀ A' : Fin (Amax + 1),
      ∑ ι, (if pA A' ι then data.mass ι else 0) * (hist A' ι).mean (fun b pairs =>
        cupLowerMean (mixedQT sh.q ε N) (data.datum ι).step (data.datum ι).P Fl
          ((hist A' ι).point b pairs)) ≤ (KL + Ce) * (Q : ℝ) ^ (-(c' * δ)) := by
    intro A'
    have h := hTL N hok hAQ hQ4 data (hyp.mass_le.trans (le_max_left _ _)) hyp.zeck hyp.congr
      bad hbadm' hbad A'.val (Nat.lt_succ_iff.1 A'.2) (BH A') (hist A') (pA A')
      (fun ι h => h.2) (fun ι h => (hgood A' ι h).1) (fun ι h => (hgood A' ι h).2.2.1)
      (fun ι h => (hgood A' ι h).2.2.2.1)
      (fun ι h b hb k pre hpre a' ha' haQ H hHd hHc => ((hgood A' ι h).2.2.2.2.2.1 b hb k pre
        hpre a' ha' haQ H hHd hHc).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hQ0.le _))) α G hG
    refine h.trans ?_
    have h1 : KL * (Q : ℝ) ^ (-(cL * δ)) ≤ KL * (Q : ℝ) ^ (-(c' * δ)) :=
      mul_le_mul_of_nonneg_left (cloc_rpow_anti hQ1
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hδ0)) hKL.le
    have h2 : MB * (((2 ^ A'.val * sh.ng : ℕ) : ℝ) * (2 * N ^ (-mixedAstar sh.s))) ≤
        Ce * (Q : ℝ) ^ (-(c' * δ)) := by
      have hc2 : ((2 ^ A'.val * sh.ng : ℕ) : ℝ) ≤ ((2 ^ Amax * sh.ng : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.1 A'.2))
      have hNn : 0 ≤ N ^ (-mixedAstar sh.s) := Real.rpow_nonneg (by linarith) _
      calc MB * (((2 ^ A'.val * sh.ng : ℕ) : ℝ) * (2 * N ^ (-mixedAstar sh.s)))
          ≤ MB * (((2 ^ Amax * sh.ng : ℕ) : ℝ) * (2 * (Q : ℝ) ^ (-(c' * δ)))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul hc2 (by linarith) (by positivity)
              (Nat.cast_nonneg _)) hMB0
        _ = Ce * (Q : ℝ) ^ (-(c' * δ)) := by rw [hCe]; ring
    calc _ ≤ KL * (Q : ℝ) ^ (-(c' * δ)) + Ce * (Q : ℝ) ^ (-(c' * δ)) := add_le_add h1 h2
      _ = _ := by ring
  -- the per-datum bounds
  let A'' : Fin data.count → Fin (Amax + 1) := fun ι => ⟨Aι ι, Nat.lt_succ_of_le (hAι ι)⟩
  let lowerOf : Fin data.count → ℝ := fun ι => (hist (A'' ι) ι).mean (fun b pairs =>
    cupLowerMean (mixedQT sh.q ε N) (data.datum ι).step (data.datum ι).P Fl
      ((hist (A'' ι) ι).point b pairs))
  let X : Fin data.count → ℝ := fun ι => ‖cupOriginalMean ⌊N ^ 2⌋₊ (mixedQT sh.q ε N)
    (data.datum ι).step (tw ι) (data.datum ι).P fr.grp fr.v (f ι) Fl‖
  let Y : Fin data.count → ℝ := fun ι =>
    if good ι then lowerOf ι + CU' * (Q : ℝ) ^ (-cU) else 1
  have hX1 : ∀ ι, X ι ≤ 1 := fun ι => cloc_originalMean_norm_le _ _ _ _ _ _ _ (f ι)
    (fun b j y => (hf ι b j).2 y) Fl hFl
  have hXY : ∀ ι, 0 < data.mass ι → X ι ^ p ≤ Y ι := by
    intro ι hm
    have hg : good ι := hm
    simp only [Y, if_pos hg]
    have hpA : pA (A'' ι) ι := ⟨rfl, hg⟩
    have h7 := (hgood (A'' ι) ι hpA).2.2.2.2.2.2 Fl hFl
    refine (cloc_pow_two_mono (norm_nonneg _) (hX1 ι) (hAι ι)).trans (h7.trans ?_)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hQ0.le _))
  have hsumA : ∑ A' : Fin (Amax + 1), ∑ ι, (if pA A' ι then data.mass ι else 0) *
      (hist A' ι).mean (fun b pairs => cupLowerMean (mixedQT sh.q ε N) (data.datum ι).step
        (data.datum ι).P Fl ((hist A' ι).point b pairs)) =
      ∑ ι, (if good ι then data.mass ι * lowerOf ι else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ι _ => ?_
    have e : ∀ A' : Fin (Amax + 1), (if pA A' ι then data.mass ι else 0) *
        (hist A' ι).mean (fun b pairs => cupLowerMean (mixedQT sh.q ε N) (data.datum ι).step
          (data.datum ι).P Fl ((hist A' ι).point b pairs)) =
        if A' = A'' ι then (if good ι then data.mass ι * (hist A' ι).mean (fun b pairs =>
          cupLowerMean (mixedQT sh.q ε N) (data.datum ι).step (data.datum ι).P Fl
            ((hist A' ι).point b pairs)) else 0) else 0 := by
      intro A'
      by_cases hA : A' = A'' ι
      · subst hA
        rw [if_pos rfl]
        by_cases hg : good ι
        · rw [if_pos (⟨rfl, hg⟩ : pA (A'' ι) ι), if_pos hg]
        · rw [if_neg (fun h : pA (A'' ι) ι => hg h.2), if_neg hg, zero_mul]
      · rw [if_neg hA]
        have : ¬ pA A' ι := fun h => hA (Fin.ext h.1)
        rw [if_neg this, zero_mul]
    simp_rw [e]
    rw [Finset.sum_ite_eq']
    simp [lowerOf]
  have hY : ∑ ι, data.mass ι * Y ι ≤ K * (Q : ℝ) ^ (-(c' * δ)) := by
    have hQc : 0 ≤ CU' * (Q : ℝ) ^ (-cU) := mul_nonneg hCU'0 (Real.rpow_nonneg hQ0.le _)
    have hsplit : ∀ ι, data.mass ι * Y ι ≤ (if good ι then data.mass ι * lowerOf ι else 0) +
        data.mass ι * (CU' * (Q : ℝ) ^ (-cU)) := by
      intro ι
      have hm0 := data.mass_nonneg ι
      by_cases hg : good ι
      · simp only [Y, if_pos hg]
        nlinarith
      · simp only [Y, if_neg hg, mul_one]
        have : data.mass ι = 0 := le_antisymm (not_lt.1 hg) hm0
        rw [this]
        simp
    refine (Finset.sum_le_sum fun ι _ => hsplit ι).trans ?_
    rw [Finset.sum_add_distrib, ← hsumA, ← Finset.sum_mul]
    have h1 : ∑ A' : Fin (Amax + 1), ∑ ι, (if pA A' ι then data.mass ι else 0) *
        (hist A' ι).mean (fun b pairs => cupLowerMean (mixedQT sh.q ε N) (data.datum ι).step
          (data.datum ι).P Fl ((hist A' ι).point b pairs)) ≤
        ((Amax : ℝ) + 1) * (KL + Ce) * (Q : ℝ) ^ (-(c' * δ)) := by
      refine (Finset.sum_le_sum fun A' _ => hSA A').trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    have h2 : (∑ ι, data.mass ι) * (CU' * (Q : ℝ) ^ (-cU)) ≤
        MB * CU' * (Q : ℝ) ^ (-(c' * δ)) := by
      have hm : ∑ ι, data.mass ι ≤ MB := hyp.mass_le.trans (le_max_left _ _)
      have hQa : (Q : ℝ) ^ (-cU) ≤ (Q : ℝ) ^ (-(c' * δ)) := cloc_rpow_anti hQ1 (by
        have : c' ≤ 4 * cU := (min_le_right _ _).trans (min_le_left _ _)
        have : 0 ≤ c' := hc'0.le
        nlinarith)
      calc (∑ ι, data.mass ι) * (CU' * (Q : ℝ) ^ (-cU)) ≤ MB * (CU' * (Q : ℝ) ^ (-(c' * δ))) :=
            mul_le_mul hm (mul_le_mul_of_nonneg_left hQa hCU'0) hQc hMB0
        _ = _ := by ring
    rw [hK]
    nlinarith
  -- Hölder and the root
  have hfin := cloc_final data.mass X Y data.mass_nonneg (fun ι => norm_nonneg _) hp1 hXY
    hMB0 (hyp.mass_le.trans (le_max_left _ _)) hK0 hQ0 hY
  refine hfin.trans (le_of_eq ?_)
  congr 2
  rw [hδ]
  ring

end GelfondSarnak.LocalLaws
