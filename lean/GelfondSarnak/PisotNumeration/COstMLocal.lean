import GelfondSarnak.PisotNumeration.COstMScale
import GelfondSarnak.PisotNumeration.CUpUTreeBody

/-!
# Ostrowski local estimate: Theorem c:ostrowski-local

Paper, c:ostrowski-local (proof): apply Lemma c:upper-tree to every datum (torus dimension two,
`α_* = α`, upper labels `(i, k)`, `r = H + 1 + k ∈ (H, m]`, coordinates `P_{h_r}(1) = b_{h_r}`,
one family, grids of denominator `⌈Q^5⌉`, root test with `R_0 = 1` = test 1), pay the
slope-failure mass of test 3, apply the lower elimination (`costl_lowerElim`) to the data of each
number `A ≤ A_max` of directions (`costm_tree_lowerHyp`: test 2, test 3, and the arc bounds of
the offsets from test 4 and the draw characters), and take Hölder over the bounded data mass with
the fixed root `2^{A_max}`.

`costm_local : COstLocalStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset

set_option maxHeartbeats 2000000 in
/-- Paper: c:ostrowski-local (Theorem "Four-test Ostrowski local estimate"). -/
theorem costm_local : COstLocalStatement := by
  classical
  intro a A hb hdens sh d₀
  have hng1 : 1 ≤ sh.ng := by have := sh.g₀.2; omega
  have hL2 := sh.Lstar_gt
  obtain ⟨CA, hCA, hband⟩ := costl_band A
  set Lb : ℝ := sh.ng * sh.Lstar + sh.ng with hLb
  have hLb0 : 0 < Lb := by
    have : (1 : ℝ) ≤ sh.ng := by exact_mod_cast hng1
    rw [hLb]; nlinarith
  obtain ⟨εU, hεU, hU⟩ := upperTree_holds sh.s d₀ sh.ng sh.nS 1 2 1 0 CA 1 sh.υ 10001 Lb 1
    sh.s_pos (by norm_num) le_rfl hCA one_pos sh.υ_pos sh.υ_le (by norm_num) hLb0 le_rfl
  obtain ⟨εL, hεL, hLow⟩ := costl_lowerElim a A hb hdens
  refine ⟨min εU (min εL 1), lt_min hεU (lt_min hεL one_pos), fun ε hε hεlt => ?_⟩
  have hεU' : ε < εU := lt_of_lt_of_le hεlt (min_le_left _ _)
  have hεL' : ε < εL := lt_of_lt_of_le hεlt ((min_le_right _ _).trans (min_le_left _ _))
  have hε1 : ε < 1 := lt_of_lt_of_le hεlt ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨CU, cU, NU, Amax, hcU, hUε⟩ := hU ε hε hεU'
  set MB : ℝ := max sh.massBound 0 with hMB
  have hMB0 : 0 ≤ MB := le_max_right _ _
  -- the lower elimination for every number `A' ≤ A_max` of directions
  have hLA := fun A' : Fin (Amax + 1) => hLow ε hε hεL' sh.ng sh.g₀ (costmCp A'.val sh)
    (fun κ => κ.2.1) (costmκ₀ A'.val sh) rfl sh.massBound (|sh.C₁| + 1 + 32 * MB)
  choose CLA cLA NLA hcLA hLA' using hLA
  have hne : (Finset.univ : Finset (Fin (Amax + 1))).Nonempty := Finset.univ_nonempty
  set cL : ℝ := Finset.univ.inf' hne cLA with hcL
  have hcL0 : 0 < cL := (Finset.lt_inf'_iff hne).2 fun A' _ => hcLA A'
  set CL : ℝ := ∑ A', max (CLA A') 0 with hCL
  set NL : ℝ := Finset.univ.sup' hne NLA with hNL
  set CU' : ℝ := max CU 0 with hCU'
  have hCU'0 : 0 ≤ CU' := le_max_right _ _
  -- the scale
  set X₀ : ℝ := max 2 (CU' * (MB + 1) + CU' + 1) with hX₀
  obtain ⟨Ns, hNs⟩ := costm_scale hε X₀ (le_trans (by norm_num) (le_max_left _ _))
  set p : ℕ := 2 ^ Amax with hp
  have hp1 : 1 ≤ p := Nat.one_le_two_pow
  set c' : ℝ := min cL (min (4 * cU) 4) with hc'
  have hc'0 : 0 < c' := lt_min hcL0 (lt_min (by positivity) (by norm_num))
  set K : ℝ := CL + MB * CU' + |sh.slopeBound| with hK
  have hCL0 : 0 ≤ CL := Finset.sum_nonneg fun A' _ => le_max_right _ _
  have hK0 : 0 ≤ K := by
    have : 0 ≤ MB * CU' := mul_nonneg hMB0 hCU'0
    positivity
  refine ⟨(MB ^ (p - 1) * K) ^ (1 / (p : ℝ)), c' / p, max (max NU NL) Ns,
    div_pos hc'0 (by exact_mod_cast hp1), fun N hN => ?_⟩
  have hNU : NU ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNL' : NL ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  obtain ⟨hN1, hQX⟩ := hNs N (le_trans (le_max_right _ _) hN)
  have hQ2 : 2 ≤ costlQ ε N := le_trans (le_max_left _ _) hQX
  have hQ1' : 1 < costlQ ε N := by linarith
  have hband' := hband a hb sh ε N Lb hε hQ1' hN1
    (fun k => costm_heights hε hε1.le sh hng1 k)
  obtain ⟨hT1, hTQ⟩ := costm_T_le hQ2
  set Q := costlQ ε N with hQdef
  have hQ1 : 1 ≤ Q := by linarith
  have hQ0 : 0 < Q := by linarith
  have hMQ : MB * CU' ≤ Q := by
    have hX := le_max_right (2 : ℝ) (CU' * (MB + 1) + CU' + 1)
    nlinarith
  intro data hyp tw htw f hf F hF
  have hFl : ∀ i j y, ‖costlLowerValue a sh.g₀ ε N i (F i j) y‖ ≤ 1 :=
    fun i j y => costm_lowerValue_norm_le a sh.g₀ ε N i (hF i j) y
  -- the upper tree for every datum of positive mass
  have hHm := costm_H_lt_M hε hε1.le hL2
  have hUT : ∀ ι : Fin data.count, ∃ (A' B : ℕ), A' ≤ Amax ∧ (0 < data.mass ι →
      UpperTreeConclusion sh.s A' B N Q CU cU (costlT ε N) (data.datum ι).step 1 (tw ι)
        (data.datum ι).P Prod.fst (costlUpperV a sh ε N) (f ι)
        (fun m => (data.datum ι).lead sh.g₀ * (fun _ : Fin 1 => alpha a) m)) := by
    intro ι
    by_cases hm : 0 < data.mass ι
    swap
    · exact ⟨0, 0, Nat.zero_le _, fun h => absurd h hm⟩
    have : Nonempty (Fin sh.ng × Fin (costlUpperCount sh ε)) :=
      ⟨(sh.g₀, ⟨0, by unfold costlUpperCount; omega⟩)⟩
    obtain ⟨A', B, hA, hC⟩ := hUε N Q hNU (by rw [one_mul]; exact le_of_eq rfl) (by rw [one_mul]; exact le_of_eq rfl)
      (Fin sh.ng × Fin (costlUpperCount sh ε)) Prod.fst (fun _ => (0 : Fin 1))
      (fun b => ε * ((costlH ε + 1 + b.2 : ℕ) : ℝ))
      (costlUpperV a sh ε N) (fun _ => ⌈Q ^ (5 : ℕ)⌉₊) (f ι) (data.datum ι).P
      (data.datum ι).lead (data.datum ι).step 1 (costlT ε N) (tw ι)
      (fun _ : Fin 1 => alpha a) sh.g₀ hband'
      (costm_card hε hε1.le sh)
      (fun _ => ⟨by
          rw [one_mul]
          calc Q ≤ Q ^ (5 : ℕ) := le_self_pow₀ hQ1 (by norm_num)
            _ ≤ _ := Nat.le_ceil _, by
          have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ Q ^ (5 : ℕ))
          have h5 : 1 ≤ Q ^ (5 : ℕ) := one_le_pow₀ hQ1
          have h10 : Q ^ (5 : ℕ) ≤ Q ^ (10 : ℕ) := pow_le_pow_right₀ hQ1 (by norm_num)
          linarith⟩)
      (hf ι)
      (fun i j => ⟨((data.datum ι).degree_eq i j).le, by
          rw [← (data.datum ι).degree_eq i j]; exact (data.datum ι).lead_eq i j⟩)
      (data.datum ι).step_pos (htw ι) le_rfl
      (by norm_num; exact Real.one_le_rpow hN1 (by norm_num))
      (fun b => hyp.root ι hm b.1 (costlH ε + 1 + b.2) (by omega)
        (by have := b.2.2; unfold costlUpperCount at this; omega))
      hT1 hTQ
    exact ⟨A', B, hA, fun _ => hC⟩
  choose Aι Bι hAι hconc using hUT
  obtain ⟨bad, hbadm, hbad⟩ := hyp.dir
  -- the data handled at `A'` directions, with their histories
  let good : Fin data.count → Prop := fun ι => 0 < data.mass ι ∧ ι ∉ bad
  let pA : Fin (Amax + 1) → Fin data.count → Prop := fun A' ι => A'.val = Aι ι ∧ good ι
  have hH : ∀ (A' : Fin (Amax + 1)) (ι : Fin data.count), ∃ (B' : ℕ) (h : CUpHistory A'.val B'),
      pA A' ι → ClocTreeGood sh.s A'.val B' N Q CU cU (costlT ε N) (data.datum ι).step 1
        (tw ι) (data.datum ι).P Prod.fst (costlUpperV a sh ε N) (f ι)
        (fun m => (data.datum ι).lead sh.g₀ * (fun _ : Fin 1 => alpha a) m) h := by
    intro A' ι
    by_cases hpA : pA A' ι
    · have h := hconc ι hpA.2.1
      rw [← hpA.1] at h
      obtain ⟨hist, hg⟩ := h
      exact ⟨Bι ι, hist, fun _ => hg⟩
    · exact ⟨1, clocTrivHist A'.val, fun h => absurd h hpA⟩
  choose BH hist hgood using hH
  -- the lower elimination at every `A'`
  set δ : ℝ := distZ ((dAlpha a A : ℝ) * (F sh.g₀ sh.jstar).θ) ^ 2 with hδ
  have hδ0 : 0 ≤ δ := sq_nonneg _
  have hδ4 : δ ≤ 1 / 4 := by
    have h1 : distZ ((dAlpha a A : ℝ) * (F sh.g₀ sh.jstar).θ) ≤ 1 / 2 := by
      unfold distZ; exact abs_sub_round _
    have h0 : 0 ≤ distZ ((dAlpha a A : ℝ) * (F sh.g₀ sh.jstar).θ) := abs_nonneg _
    rw [hδ]; nlinarith
  let Fl : Fin sh.ng → Fin sh.nS → ℝ → ℂ := fun i j => costlLowerValue a sh.g₀ ε N i (F i j)
  have hSA : ∀ A' : Fin (Amax + 1),
      ∑ ι, (if pA A' ι then data.mass ι else 0) * (hist A' ι).mean (fun b pairs =>
        cupLowerMean (costlT ε N) (data.datum ι).step (data.datum ι).P Fl
          ((hist A' ι).point b pairs)) ≤ max (CLA A') 0 * Q ^ (-(cL * δ)) := by
    intro A'
    rw [← costm_lowerMean_eq data (BH A') (hist A') (pA A') a ε N F]
    have hyp' := costm_tree_lowerHyp a sh ε N data (BH A') (hist A') (pA A') hyp bad hbad
      (fun ι h => h.2) hCU'0 hQ2 hMQ
      (fun ι h E => ((hgood A' ι h).2.1 E).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hQ0.le _)))
      (fun ι h => (hgood A' ι h).2.2.2.1)
      (fun ι h b hb k pre hpre a' ha' haQ H hHd hHc => ((hgood A' ι h).2.2.2.2.2.1 b hb k pre
        hpre a' ha' haQ H hHd hHc).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hQ0.le _)))
    have h := hLA' A' N (le_trans (Finset.le_sup' NLA (Finset.mem_univ A')) hNL') _ _ _ _
      hyp' (costlVertexF F) (fun κ => costl_vertexF_bounded hF κ)
    simp only [costmκ₀, costm_vertexF_zero] at h
    refine h.trans ?_
    rw [← hδ]
    calc CLA A' * Q ^ (-(cLA A' * δ)) ≤ max (CLA A') 0 * Q ^ (-(cLA A' * δ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hQ0.le _)
      _ ≤ max (CLA A') 0 * Q ^ (-(cL * δ)) := by
          refine mul_le_mul_of_nonneg_left (cloc_rpow_anti hQ1 ?_) (le_max_right _ _)
          exact mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ A')) hδ0
  -- the per-datum bounds
  let A'' : Fin data.count → Fin (Amax + 1) := fun ι => ⟨Aι ι, Nat.lt_succ_of_le (hAι ι)⟩
  let lowerOf : Fin data.count → ℝ := fun ι => (hist (A'' ι) ι).mean (fun b pairs =>
    cupLowerMean (costlT ε N) (data.datum ι).step (data.datum ι).P Fl
      ((hist (A'' ι) ι).point b pairs))
  let X : Fin data.count → ℝ := fun ι => ‖cupOriginalMean ⌊N ^ 2⌋₊ (costlT ε N)
    (data.datum ι).step (tw ι) (data.datum ι).P Prod.fst (costlUpperV a sh ε N) (f ι) Fl‖
  let Y : Fin data.count → ℝ := fun ι =>
    if good ι then lowerOf ι + CU' * Q ^ (-cU) else 1
  have hX1 : ∀ ι, X ι ≤ 1 := fun ι => cloc_originalMean_norm_le _ _ _ _ _ _ _ (f ι)
    (fun b j y => (hf ι b j).2 y) Fl hFl
  have hXY : ∀ ι, 0 < data.mass ι → X ι ^ p ≤ Y ι := by
    intro ι hm
    by_cases hg : good ι
    · simp only [Y, if_pos hg]
      have hpA : pA (A'' ι) ι := ⟨rfl, hg⟩
      have h7 := (hgood (A'' ι) ι hpA).2.2.2.2.2.2 Fl hFl
      refine (cloc_pow_two_mono (norm_nonneg _) (hX1 ι) (hAι ι)).trans (h7.trans ?_)
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg hQ0.le _))
    · simp only [Y, if_neg hg]
      exact pow_le_one₀ (norm_nonneg _) (hX1 ι)
  -- the integrated bound of the `Y`
  have hsumA : ∑ A' : Fin (Amax + 1), ∑ ι, (if pA A' ι then data.mass ι else 0) *
      (hist A' ι).mean (fun b pairs => cupLowerMean (costlT ε N) (data.datum ι).step
        (data.datum ι).P Fl ((hist A' ι).point b pairs)) =
      ∑ ι, (if good ι then data.mass ι * lowerOf ι else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ι _ => ?_
    have e : ∀ A' : Fin (Amax + 1), (if pA A' ι then data.mass ι else 0) *
        (hist A' ι).mean (fun b pairs => cupLowerMean (costlT ε N) (data.datum ι).step
          (data.datum ι).P Fl ((hist A' ι).point b pairs)) =
        if A' = A'' ι then (if good ι then data.mass ι * (hist A' ι).mean (fun b pairs =>
          cupLowerMean (costlT ε N) (data.datum ι).step (data.datum ι).P Fl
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
  have hY : ∑ ι, data.mass ι * Y ι ≤ K * Q ^ (-(c' * δ)) := by
    have hsplit : ∀ ι, data.mass ι * Y ι ≤ (if good ι then data.mass ι * lowerOf ι else 0) +
        data.mass ι * (CU' * Q ^ (-cU)) + (if ι ∈ bad then data.mass ι else 0) := by
      intro ι
      have hm0 := data.mass_nonneg ι
      have hQc : 0 ≤ CU' * Q ^ (-cU) := mul_nonneg hCU'0 (Real.rpow_nonneg hQ0.le _)
      by_cases hg : good ι
      · simp only [Y, if_pos hg]
        have : 0 ≤ (if ι ∈ bad then data.mass ι else 0) := by split_ifs <;> linarith
        nlinarith
      · simp only [Y, if_neg hg, mul_one]
        have : data.mass ι ≤ (if ι ∈ bad then data.mass ι else 0) := by
          by_cases hb' : ι ∈ bad
          · rw [if_pos hb']
          · have : ¬ 0 < data.mass ι := fun h => hg ⟨h, hb'⟩
            rw [if_neg hb']; linarith
        nlinarith
    refine (Finset.sum_le_sum fun ι _ => hsplit ι).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hsumA, ← Finset.sum_mul,
      Finset.sum_ite_mem, Finset.univ_inter]
    have h1 : ∑ A' : Fin (Amax + 1), ∑ ι, (if pA A' ι then data.mass ι else 0) *
        (hist A' ι).mean (fun b pairs => cupLowerMean (costlT ε N) (data.datum ι).step
          (data.datum ι).P Fl ((hist A' ι).point b pairs)) ≤ CL * Q ^ (-(c' * δ)) := by
      refine (Finset.sum_le_sum fun A' _ => hSA A').trans ?_
      rw [hCL, Finset.sum_mul]
      refine Finset.sum_le_sum fun A' _ => mul_le_mul_of_nonneg_left (cloc_rpow_anti hQ1 ?_)
        (le_max_right _ _)
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) hδ0
    have h2 : (∑ ι, data.mass ι) * (CU' * Q ^ (-cU)) ≤ MB * CU' * Q ^ (-(c' * δ)) := by
      have hm : ∑ ι, data.mass ι ≤ MB := hyp.mass_le.trans (le_max_left _ _)
      have hQa : Q ^ (-cU) ≤ Q ^ (-(c' * δ)) := cloc_rpow_anti hQ1 (by
        have : c' ≤ 4 * cU := (min_le_right _ _).trans (min_le_left _ _)
        have : 0 ≤ c' := hc'0.le
        nlinarith)
      have hm0 : 0 ≤ ∑ ι, data.mass ι := Finset.sum_nonneg fun ι _ => data.mass_nonneg ι
      calc (∑ ι, data.mass ι) * (CU' * Q ^ (-cU)) ≤ MB * (CU' * Q ^ (-(c' * δ))) :=
            mul_le_mul hm (mul_le_mul_of_nonneg_left hQa hCU'0)
              (mul_nonneg hCU'0 (Real.rpow_nonneg hQ0.le _)) hMB0
        _ = _ := by ring
    have h3 : ∑ ι ∈ bad, data.mass ι ≤ |sh.slopeBound| * Q ^ (-(c' * δ)) := by
      refine hbadm.trans ?_
      calc sh.slopeBound * Q ^ (-1 : ℝ) ≤ |sh.slopeBound| * Q ^ (-1 : ℝ) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hQ0.le _)
        _ ≤ |sh.slopeBound| * Q ^ (-(c' * δ)) := by
            refine mul_le_mul_of_nonneg_left (cloc_rpow_anti hQ1 ?_) (abs_nonneg _)
            have : c' ≤ 4 := (min_le_right _ _).trans (min_le_right _ _)
            nlinarith
    rw [hK]
    linarith
  -- Hölder and the root
  have hfin := cloc_final data.mass X Y data.mass_nonneg (fun ι => norm_nonneg _) hp1 hXY
    hMB0 (hyp.mass_le.trans (le_max_left _ _)) hK0 hQ0 hY
  refine hfin.trans (le_of_eq ?_)
  congr 2
  rw [hδ]
  ring

end GelfondSarnak.PisotNumeration.COst
