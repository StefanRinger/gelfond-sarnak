import GelfondSarnak.PisotNumeration.CNegLocBand
import GelfondSarnak.PisotNumeration.CLocLocal

/-!
# Case (B): the four-test local theorem from the lower elimination

Paper, c:pisot-local (proof), case (B): apply Lemma c:upper-tree to every datum with the
two families of upper labels (positive labels `b = (r+1)W`, `H < r ≤ m`; negative labels
`b = −(r−1)W`, `H_- ≤ r ≤ m`), height budget `2L_* + 4`, grids of denominator `⌈Q^{10}⌉`,
root test with `R_0 = 1`; pay the mass of the data failing a positive or a negative slope
test, apply the case-(B) lower elimination to the data of each number `A ≤ A_max` of
directions, and take Hölder over the bounded data mass with the fixed root `2^{A_max}`.

The result `cneg_local_of_lowerElim` derives `CNegLocalStatement β` from
`CNegLowerElimStatement β`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

set_option maxHeartbeats 1000000 in
/-- Paper: c:pisot-local, case (B), scalar digit characters, from the case-(B)
c:pisot-lower-elimination (and c:upper-tree, `upperTree_holds`, with two families). -/
theorem cneg_local_of_lowerElim (hP : IsPisot β) (hd : 2 ≤ dimP β)
    (hLE : CNegLowerElimStatement β) : CNegLocalStatement β := by
  classical
  intro sh d₀
  have hβ1 : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  have hν := csep_nu_pos hP hd
  have hL2 : 2 < sh.Lstar := by
    have := sh.Lstar_gt; have : 0 < 1 / csampNu β := by positivity
    linarith
  obtain ⟨CA, hCA, hent⟩ := calgA_pow_entry_le hP
  have hent' : ∀ (j : ℕ) (i k : Fin (dimP β)), |((calgA β ^ j) i k : ℝ)| ≤ CA * β ^ j :=
    fun j i k => (hent j i k).1
  set Lb : ℝ := 2 * sh.Lstar + 4 with hLb
  set F₀ : ℝ := (csampF2 β : ℝ) + 1 with hF₀
  obtain ⟨εU, hεU, hU⟩ := upperTree_holds sh.s d₀ sh.ng sh.nS 2 (dimP β) (dimP β) 0 CA 1 sh.υ
    F₀ Lb β sh.s_pos le_rfl le_rfl hCA.le one_pos sh.υ_pos sh.υ_le (by positivity)
    (by rw [hLb]; linarith) hβ1.le
  obtain ⟨εL, hεL, hLow⟩ := hLE
  refine ⟨min εU (min εL 1), lt_min hεU (lt_min hεL one_pos), fun ε hε hεlt => ?_⟩
  have hεU' : ε < εU := lt_of_lt_of_le hεlt (min_le_left _ _)
  have hεL' : ε < εL := lt_of_lt_of_le hεlt ((min_le_right _ _).trans (min_le_left _ _))
  have hε1 : ε < 1 := lt_of_lt_of_le hεlt ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨CU, cU, NU, Amax, hcU, hUε⟩ := hU ε hε hεU'
  -- the lower elimination for every number `A ≤ A_max` of directions
  have hLA := fun A : Fin (Amax + 1) => hLow ε hε hεL' sh.ng sh.ng_mem sh.g₀
    (clocCp A.val sh) (fun κ => κ.2.1) (clocκ₀ sh) rfl sh.massBound
    (max |sh.Cdom| sh.massBound) (|sh.C₁| + 1) (max sh.CF 1)
  choose CLA cLA NLA hcLA hLA' using hLA
  have hne : (Finset.univ : Finset (Fin (Amax + 1))).Nonempty := Finset.univ_nonempty
  set cL : ℝ := Finset.univ.inf' hne cLA with hcL
  have hcL0 : 0 < cL := (Finset.lt_inf'_iff hne).2 fun A _ => hcLA A
  set CL : ℝ := ∑ A, max (CLA A) 0 with hCL
  set NL : ℝ := Finset.univ.sup' hne NLA with hNL
  set CU' : ℝ := max CU 0 with hCU'
  have hCU'0 : 0 ≤ CU' := le_max_right _ _
  -- the scale
  set X₀ : ℝ := max 2 (CU' * (|sh.massBound| + 1) + CU' + 1) with hX₀
  obtain ⟨Ns, hNs1, hNs⟩ := cloc_scale hP hε X₀ (le_trans (by norm_num) (le_max_left _ _))
  set p : ℕ := 2 ^ Amax with hp
  have hp1 : 1 ≤ p := Nat.one_le_two_pow
  set c' : ℝ := min cL (min (4 * cU) 4) with hc'
  have hc'0 : 0 < c' := lt_min hcL0 (lt_min (by positivity) (by norm_num))
  set MB : ℝ := max sh.massBound 0 with hMB
  set K : ℝ := CL + MB * CU' + 2 * |sh.slopeBound| with hK
  have hCL0 : 0 ≤ CL := Finset.sum_nonneg fun A _ => le_max_right _ _
  have hK0 : 0 ≤ K := by
    have : 0 ≤ MB * CU' := mul_nonneg (le_max_right _ _) hCU'0
    positivity
  refine ⟨(MB ^ (p - 1) * K) ^ (1 / (p : ℝ)), c' / p, max (max NU NL) Ns,
    div_pos hc'0 (by exact_mod_cast hp1), fun N hN => ?_⟩
  have hNU : NU ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNL' : NL ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  obtain ⟨hN1, hW1, hWr, hW2, hQX, hQN, hNQ, hlog1, hlog2⟩ := hNs N (le_trans (le_max_right _ _) hN)
  set Q := csampQ β ε N with hQdef
  have hQ2 : 2 ≤ Q := le_trans (le_max_left _ _) hQX
  have hQ1 : 1 ≤ Q := by linarith
  have hQ0 : 0 < Q := by linarith
  have hlogN : 0 < Real.logb β N := by
    have : (1 : ℝ) ≤ csampW β ε N := by exact_mod_cast hW1
    have : 0 < ε * Real.logb β N := by linarith
    exact pos_of_mul_pos_right this hε.le
  intro data hyp tw htw f hf F hF
  have hFl : ∀ i j y, ‖cnegLowerValue β sh.g₀ ε N i (F i j) y‖ ≤ 1 :=
    fun i j y => cneg_lowerValue_norm_le sh.g₀ ε N i (hF i j) y
  -- the upper tree for every datum of positive mass
  have hHm : csampH β ε N < csampUpperCount β sh.Lstar ε N :=
    cloc_H_lt_m hL2 (le_trans (by rw [le_div_iff₀ hε]; linarith) hlog1)
  have hUT : ∀ ι : Fin data.count, ∃ (A B : ℕ), A ≤ Amax ∧ (0 < data.mass ι →
      UpperTreeConclusion sh.s A B N Q CU cU (csampT β ε N) (data.datum ι).step 1 (tw ι)
        (data.datum ι).P Prod.fst (cnegUpperV ε N) (f ι)
        (fun m => (data.datum ι).lead sh.g₀ * csampPt β ((1 : Fld β) : ℝ) (csampRstar β ε N) 1 m)) := by
    intro ι
    by_cases hm : 0 < data.mass ι
    swap
    · exact ⟨0, 0, Nat.zero_le _, fun h => absurd h hm⟩
    have : Nonempty (CNegUpperLabel sh ε N) :=
      ⟨(sh.g₀, Sum.inl ⟨0, by unfold clocUpperCount; omega⟩)⟩
    obtain ⟨hT1, hTQ⟩ := cloc_T_le (β := β) (ε := ε) (N := N) hQ2
    obtain ⟨A, B, hA, hC⟩ := hUε N Q hNU (by rw [hQdef]; linarith) (by
        rw [hQdef]; nlinarith [Real.rpow_nonneg (by linarith : (0:ℝ) ≤ N) ε])
      (CNegUpperLabel sh ε N) Prod.fst cnegFam (cnegUpperHt ε N)
      (cnegUpperV ε N) (fun _ => ⌈Q ^ (10 : ℕ)⌉₊) (f ι) (data.datum ι).P
      (data.datum ι).lead (data.datum ι).step 1 (csampT β ε N) (tw ι)
      (csampPt β ((1 : Fld β) : ℝ) (csampRstar β ε N) 1) sh.g₀
      (cneg_upper_band hP hε hε1.le sh N (by linarith) hCA hent'
        ⟨hN1, hW1, hWr, hlog2⟩ hlogN Lb (by rw [hLb]; linarith))
      (cneg_upper_card hε sh (by linarith)
        (le_trans (by positivity) hlog1) hlog2 Lb (by rw [hLb]; linarith))
      (fun _ => ⟨by
          rw [one_mul]
          calc Q ≤ Q ^ (10 : ℕ) := le_self_pow₀ hQ1 (by norm_num)
            _ ≤ _ := Nat.le_ceil _, by
          have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ Q ^ (10 : ℕ))
          have : 1 ≤ Q ^ (10 : ℕ) := one_le_pow₀ hQ1
          linarith⟩)
      (hf ι)
      (fun i j => ⟨((data.datum ι).degree_eq i j).le, by
          rw [← (data.datum ι).degree_eq i j]; exact (data.datum ι).lead_eq i j⟩)
      (data.datum ι).step_pos (htw ι) le_rfl
      (by norm_num; exact Real.one_le_rpow hN1 (by norm_num))
      (by
        rintro ⟨i, k | k⟩
        · exact hyp.pos.root ι hm i (csampH β ε N + 1 + k) (by omega)
            (by have := k.2; unfold clocUpperCount at this; omega)
        · exact hyp.root ι hm i (cnegHm β ε N + k) (by omega)
            (by have := k.2; unfold cnegUpperCount at this; omega))
      hT1 hTQ
    exact ⟨A, B, hA, fun _ => hC⟩
  choose Aι Bι hAι hconc using hUT
  obtain ⟨bad₁, hbadm₁, hbad₁⟩ := hyp.pos.slope
  obtain ⟨bad₂, hbadm₂, hbad₂⟩ := hyp.slope
  set bad := bad₁ ∪ bad₂ with hbad
  have hbadm : ∑ ι ∈ bad, data.mass ι ≤ 2 * (sh.slopeBound * Q ^ (-1 : ℝ)) := by
    have hui := Finset.sum_union_inter (s₁ := bad₁) (s₂ := bad₂) (f := data.mass)
    have hi : 0 ≤ ∑ ι ∈ bad₁ ∩ bad₂, data.mass ι :=
      Finset.sum_nonneg fun ι _ => data.mass_nonneg ι
    linarith
  -- the data handled at `A` directions, with their histories
  let good : Fin data.count → Prop := fun ι => 0 < data.mass ι ∧ ι ∉ bad
  let pA : Fin (Amax + 1) → Fin data.count → Prop := fun A ι => A.val = Aι ι ∧ good ι
  have hH : ∀ (A : Fin (Amax + 1)) (ι : Fin data.count), ∃ (B' : ℕ) (h : CUpHistory A.val B'),
      pA A ι → ClocTreeGood sh.s A.val B' N Q CU cU (csampT β ε N) (data.datum ι).step 1
        (tw ι) (data.datum ι).P Prod.fst (cnegUpperV ε N) (f ι)
        (fun m => (data.datum ι).lead sh.g₀ * csampPt β ((1 : Fld β) : ℝ) (csampRstar β ε N) 1 m)
        h := by
    intro A ι
    by_cases hpA : pA A ι
    · have h := hconc ι hpA.2.1
      rw [← hpA.1] at h
      obtain ⟨hist, hg⟩ := h
      exact ⟨Bι ι, hist, fun _ => hg⟩
    · exact ⟨1, clocTrivHist A.val, fun h => absurd h hpA⟩
  choose BH hist hgood using hH
  -- the lower elimination at every `A`
  set δ : ℝ := distZ ((resonanceD β : ℝ) * (F sh.g₀ sh.jstar).θ) ^ 2 with hδ
  have hδ0 : 0 ≤ δ := sq_nonneg _
  have hδ4 : δ ≤ 1 / 4 := by
    have h1 : distZ ((resonanceD β : ℝ) * (F sh.g₀ sh.jstar).θ) ≤ 1 / 2 := by
      unfold distZ; exact abs_sub_round _
    have h0 : 0 ≤ distZ ((resonanceD β : ℝ) * (F sh.g₀ sh.jstar).θ) := abs_nonneg _
    rw [hδ]; nlinarith
  have hηQ : Q ^ csampEtaStar β ≤ Q ^ 6 := cloc_eta_le_six hP hd hQ1
  have hQ20 : CU' * Q ^ (-20 : ℝ) ≤ Q ^ (-5 : ℝ) := by
    have hX := le_max_right (2 : ℝ) (CU' * (|sh.massBound| + 1) + CU' + 1)
    have hm := mul_nonneg hCU'0 (by positivity : (0 : ℝ) ≤ |sh.massBound| + 1)
    have hCUQ : CU' ≤ Q := by linarith
    have := cloc_absorb hQ1 hCUQ 5 15 (by norm_num)
    convert this using 2; norm_num
  have hQ5 : sh.massBound * (CU' * Q ^ (-5 : ℝ)) ≤ Q ^ (-1 : ℝ) := by
    have ha : sh.massBound * CU' ≤ Q := by
      have h1 : sh.massBound * CU' ≤ CU' * (|sh.massBound| + 1) := by
        nlinarith [le_abs_self sh.massBound]
      have hX := le_max_right (2 : ℝ) (CU' * (|sh.massBound| + 1) + CU' + 1)
      linarith
    have := cloc_absorb hQ1 ha 1 4 (by norm_num)
    rw [← mul_assoc]
    convert this using 2; norm_num
  have hSA : ∀ A : Fin (Amax + 1),
      ∑ ι, (if pA A ι then data.mass ι else 0) * (hist A ι).mean (fun b pairs =>
        cupLowerMean (csampT β ε N) (data.datum ι).step (data.datum ι).P
          (fun i j => cnegLowerValue β sh.g₀ ε N i (F i j)) ((hist A ι).point b pairs)) ≤
        max (CLA A) 0 * Q ^ (-(cL * δ)) := by
    intro A
    rw [← cneg_lowerMean_eq data (BH A) (hist A) (pA A) ε N F]
    have hyp' := cneg_tree_lowerHyp sh ε N data (BH A) (hist A) (pA A) hyp bad₁ bad₂
      hbad₁ hbad₂
      (fun ι h => ⟨h.2.1, fun h' => h.2.2 (Finset.mem_union_left _ h'),
        fun h' => h.2.2 (Finset.mem_union_right _ h')⟩) hCU'0 hQ0.le hQ20 hQ5 hηQ
      (fun ι h E => ((hgood A ι h).2.1 E).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hQ0.le _)))
      (fun ι h => (hgood A ι h).2.2.2.1)
      (fun ι h b hb k pre hpre a' ha' haQ H hHd hHc => ((hgood A ι h).2.2.2.2.2.1 b hb k pre
        hpre a' ha' haQ H hHd hHc).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hQ0.le _)))
    have h := hLA' A N (le_trans (Finset.le_sup' NLA (Finset.mem_univ A)) hNL') _ _ _ _
      hyp' (fun κ => cnegVertexF κ.1 (F κ.2.1 κ.2.2))
      (fun κ => cnegVertexF_bounded κ.1 (hF _ _))
    simp only [clocκ₀, cnegVertexF_zero] at h
    refine h.trans ?_
    rw [← hδ]
    calc CLA A * Q ^ (-(cLA A * δ)) ≤ max (CLA A) 0 * Q ^ (-(cLA A * δ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hQ0.le _)
      _ ≤ max (CLA A) 0 * Q ^ (-(cL * δ)) := by
          refine mul_le_mul_of_nonneg_left (cloc_rpow_anti hQ1 ?_) (le_max_right _ _)
          exact mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ A)) hδ0
  -- the per-datum bounds
  let A' : Fin data.count → Fin (Amax + 1) := fun ι => ⟨Aι ι, Nat.lt_succ_of_le (hAι ι)⟩
  let Fl : Fin sh.ng → Fin sh.nS → ℝ → ℂ := fun i j => cnegLowerValue β sh.g₀ ε N i (F i j)
  let lowerOf : Fin data.count → ℝ := fun ι => (hist (A' ι) ι).mean (fun b pairs =>
    cupLowerMean (csampT β ε N) (data.datum ι).step (data.datum ι).P Fl
      ((hist (A' ι) ι).point b pairs))
  let X : Fin data.count → ℝ := fun ι => ‖cupOriginalMean ⌊N ^ 2⌋₊ (csampT β ε N)
    (data.datum ι).step (tw ι) (data.datum ι).P Prod.fst (cnegUpperV ε N) (f ι) Fl‖
  let Y : Fin data.count → ℝ := fun ι =>
    if good ι then lowerOf ι + CU' * Q ^ (-cU) else 1
  have hX1 : ∀ ι, X ι ≤ 1 := fun ι => cloc_originalMean_norm_le _ _ _ _ _ _ _ (f ι)
    (fun b j y => (hf ι b j).2 y) Fl hFl
  have hXY : ∀ ι, 0 < data.mass ι → X ι ^ p ≤ Y ι := by
    intro ι hm
    by_cases hg : good ι
    · simp only [Y, if_pos hg]
      have hpA : pA (A' ι) ι := ⟨rfl, hg⟩
      have h7 := (hgood (A' ι) ι hpA).2.2.2.2.2.2 Fl hFl
      refine (cloc_pow_two_mono (norm_nonneg _) (hX1 ι) (hAι ι)).trans (h7.trans ?_)
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg hQ0.le _))
    · simp only [Y, if_neg hg]
      exact pow_le_one₀ (norm_nonneg _) (hX1 ι)
  -- the integrated bound of the `Y`
  have hlowerOf0 : ∀ ι, 0 ≤ lowerOf ι := fun ι => by
    simp only [lowerOf]
    rw [CUpHistory.cloc_mean_eq_sum]
    exact Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun s _ =>
      mul_nonneg (mul_nonneg ((hist (A' ι) ι).base.nonneg _) (clocSeqW_nonneg _ _ _))
        (norm_nonneg _)
  have hsumA : ∑ A : Fin (Amax + 1), ∑ ι, (if pA A ι then data.mass ι else 0) *
      (hist A ι).mean (fun b pairs => cupLowerMean (csampT β ε N) (data.datum ι).step
        (data.datum ι).P Fl ((hist A ι).point b pairs)) =
      ∑ ι, (if good ι then data.mass ι * lowerOf ι else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ι _ => ?_
    have e : ∀ A : Fin (Amax + 1), (if pA A ι then data.mass ι else 0) *
        (hist A ι).mean (fun b pairs => cupLowerMean (csampT β ε N) (data.datum ι).step
          (data.datum ι).P Fl ((hist A ι).point b pairs)) =
        if A = A' ι then (if good ι then data.mass ι * (hist A ι).mean (fun b pairs =>
          cupLowerMean (csampT β ε N) (data.datum ι).step (data.datum ι).P Fl
            ((hist A ι).point b pairs)) else 0) else 0 := by
      intro A
      by_cases hA : A = A' ι
      · subst hA
        rw [if_pos rfl]
        by_cases hg : good ι
        · rw [if_pos (⟨rfl, hg⟩ : pA (A' ι) ι), if_pos hg]
        · rw [if_neg (fun h : pA (A' ι) ι => hg h.2), if_neg hg, zero_mul]
      · rw [if_neg hA]
        have : ¬ pA A ι := fun h => hA (Fin.ext h.1)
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
          by_cases hb : ι ∈ bad
          · rw [if_pos hb]
          · have : ¬ 0 < data.mass ι := fun h => hg ⟨h, hb⟩
            rw [if_neg hb]; linarith
        nlinarith
    refine (Finset.sum_le_sum fun ι _ => hsplit ι).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hsumA, ← Finset.sum_mul,
      Finset.sum_ite_mem, Finset.univ_inter]
    have h1 : ∑ A : Fin (Amax + 1), ∑ ι, (if pA A ι then data.mass ι else 0) *
        (hist A ι).mean (fun b pairs => cupLowerMean (csampT β ε N) (data.datum ι).step
          (data.datum ι).P Fl ((hist A ι).point b pairs)) ≤ CL * Q ^ (-(c' * δ)) := by
      refine (Finset.sum_le_sum fun A _ => hSA A).trans ?_
      rw [hCL, Finset.sum_mul]
      refine Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (cloc_rpow_anti hQ1 ?_)
        (le_max_right _ _)
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) hδ0
    have h2 : (∑ ι, data.mass ι) * (CU' * Q ^ (-cU)) ≤ MB * CU' * Q ^ (-(c' * δ)) := by
      have hm : ∑ ι, data.mass ι ≤ MB := hyp.pos.mass_le.trans (le_max_left _ _)
      have hQa : Q ^ (-cU) ≤ Q ^ (-(c' * δ)) := cloc_rpow_anti hQ1 (by
        have : c' ≤ 4 * cU := (min_le_right _ _).trans (min_le_left _ _)
        have : 0 ≤ c' := hc'0.le
        nlinarith)
      have hm0 : 0 ≤ ∑ ι, data.mass ι := Finset.sum_nonneg fun ι _ => data.mass_nonneg ι
      calc (∑ ι, data.mass ι) * (CU' * Q ^ (-cU)) ≤ MB * (CU' * Q ^ (-(c' * δ))) :=
            mul_le_mul hm (mul_le_mul_of_nonneg_left hQa hCU'0)
              (mul_nonneg hCU'0 (Real.rpow_nonneg hQ0.le _)) (le_max_right _ _)
        _ = _ := by ring
    have h3 : ∑ ι ∈ bad, data.mass ι ≤ 2 * |sh.slopeBound| * Q ^ (-(c' * δ)) := by
      refine hbadm.trans ?_
      have : sh.slopeBound * Q ^ (-1 : ℝ) ≤ |sh.slopeBound| * Q ^ (-(c' * δ)) :=
        calc sh.slopeBound * Q ^ (-1 : ℝ) ≤ |sh.slopeBound| * Q ^ (-1 : ℝ) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hQ0.le _)
          _ ≤ |sh.slopeBound| * Q ^ (-(c' * δ)) := by
              refine mul_le_mul_of_nonneg_left (cloc_rpow_anti hQ1 ?_) (abs_nonneg _)
              have : c' ≤ 4 := (min_le_right _ _).trans (min_le_right _ _)
              nlinarith
      linarith
    rw [hK]
    linarith
  -- Hölder and the root
  have hfin := cloc_final data.mass X Y data.mass_nonneg (fun ι => norm_nonneg _) hp1 hXY
    (le_max_right _ _ : (0 : ℝ) ≤ MB) (hyp.pos.mass_le.trans (le_max_left _ _)) hK0 hQ0 hY
  refine hfin.trans (le_of_eq ?_)
  congr 2
  rw [hδ]
  ring

end GelfondSarnak.PisotNumeration
