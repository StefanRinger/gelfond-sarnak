import GelfondSarnak.LocalLaws.BlockRetLSup
import GelfondSarnak.PisotNumeration.COstMLocal

/-!
# Retained first-window functions: the local estimate for bounded `Θ`

Paper, c:ostrowski-local (proof), as used in Section `cllt:block-transfer` ("keep the retained
factor through the upper elimination and lower pairings [...] The lower selection and last
active draw in that theorem, with Lemma `cllt:blockcube` at the final step, give a local bound"):
apply Lemma c:upper-tree to every datum, pay the slope-failure mass of test 3, apply the lower
elimination with retained first-window functions (`brl_lowerElim`) to the data of each number
`A' ≤ A_max` of directions, and take Hölder over the bounded data mass with the fixed root
`2^{A_max}`. The final cube of the lower elimination is supplied by the cube hypothesis of
`COstRetLocalStatement` (`BrlCubeHyp`): the copies of the distinguished group are the vertices
`σ` of the upper tree with the single position `j_*` (`nS = 1`), their retained streams are
`𝒞^{|σ|} ret` (`brl_vertexF_ret`), so the stream count is `r ≤ |copies|` and the conjugation
flags are the vertex parities, with the first stream (the vertex `0`) unconjugated.

`brl_local_bounded`: the bound `O(Q^{-cΘ})` for `0 ≤ Θ ≤ Θ₀`.

Adapted from `PisotNumeration/COstMLocal.lean` (`costm_local`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst

/-- The cube hypothesis of `COstRetLocalStatement` at the scale `N`. -/
def BrlCubeHyp (a : ℕ → ℕ) (sh : COstLShape) (ε N : ℝ) (F : Fin sh.ng → Fin sh.nS → COstRFactors)
    (κ : ℕ → ℕ → ℝ) (Ccube : ℕ → ℕ → ℝ → ℝ → ℝ) (Θ : ℝ) : Prop :=
  ∀ (r J : ℕ) (hr : 1 ≤ r), 1 ≤ J → J ≤ costlJ sh.g₀ ε → ∀ (M C₁ : ℝ)
      (sgn : Fin r → Bool), sgn ⟨0, hr⟩ = false →
    ∀ μ : Measure (Fin r → ℝ), CubeOffsetLaw r (costlQ ε N) M C₁ μ →
      ∫ c, costrCubeM a (costlh a ε N 1) (F sh.g₀ sh.jstar).ret sgn c J ∂μ ≤
        Ccube r J M C₁ * costlQ ε N ^ (-(κ r J * Θ))

/-- The minimum of the cube exponents over the stream counts `r ≤ n`. -/
def brlKappaMin (κ : ℕ → ℕ → ℝ) (J n : ℕ) : ℝ :=
  (range (n + 1)).inf' ⟨0, mem_range.2 (Nat.succ_pos n)⟩ fun r => κ r J

/-- A common bound for the cube constants over the stream counts `r ≤ n`. -/
def brlCubeMax (Ccube : ℕ → ℕ → ℝ → ℝ → ℝ) (J n : ℕ) (M C₁ : ℝ) : ℝ :=
  ∑ r ∈ range (n + 1), max (Ccube r J M C₁) 0

lemma brl_kappaMin_pos {κ : ℕ → ℕ → ℝ} (hκ : ∀ r J, 0 < κ r J) (J n : ℕ) :
    0 < brlKappaMin κ J n :=
  (Finset.lt_inf'_iff _).2 fun r _ => hκ r J

/-- The retained cubes of the vertex copies of the upper tree. -/
theorem brl_retCube_of_hyp (a : ℕ → ℕ) (sh : COstLShape) (hnS : sh.nS = 1) (ε N : ℝ)
    (hQ1 : 1 ≤ costlQ ε N) (hJ1 : 1 ≤ costlJ sh.g₀ ε) (F : Fin sh.ng → Fin sh.nS → COstRFactors)
    (κ : ℕ → ℕ → ℝ) (Ccube : ℕ → ℕ → ℝ → ℝ → ℝ) (Θ : ℝ) (hΘ0 : 0 ≤ Θ)
    (hcube : BrlCubeHyp a sh ε N F κ Ccube Θ) (A' : ℕ) (M C₁ : ℝ) :
    BrlRetCube a sh.g₀ ε N (fun κ' : costmCp A' sh => κ'.2.1) (costmκ₀ A' sh) (brlVertexF F)
      M C₁ (brlCubeMax Ccube (costlJ sh.g₀ ε) (Fintype.card (costmCp A' sh)) M C₁)
      (brlKappaMin κ (costlJ sh.g₀ ε) (Fintype.card (costmCp A' sh))) Θ := by
  classical
  intro r hr e he hg _ he0 μ hlaw
  set J := costlJ sh.g₀ ε with hJ
  set n := Fintype.card (costmCp A' sh) with hn
  set sgn : Fin r → Bool := fun j => decide (Odd (univ.filter fun k => (e j).1 k = true).card)
    with hsgn
  have hsgn0 : sgn ⟨0, hr⟩ = false := by
    simp only [hsgn, he0, costmκ₀]
    simp
  have hjstar : ∀ j : Fin sh.nS, j = sh.jstar := fun j =>
    Fin.ext (by have := j.2; have := sh.jstar.2; omega)
  have hstr : (fun j => (brlVertexF F (e j)).ret) =
      fun j w => ccubeConj (if sgn j then 1 else 0) ((F sh.g₀ sh.jstar).ret w) := by
    funext j w
    rw [brl_vertexF_ret, show (e j).2.1 = sh.g₀ from hg j, hjstar (e j).2.2]
  rw [hstr]
  simp only [brl_cubeA_eq_costrCubeM]
  have hrn : r ≤ n := by
    have := Fintype.card_le_of_injective e he
    rwa [Fintype.card_fin] at this
  have h := hcube r J hr hJ1 le_rfl M C₁ sgn hsgn0 μ hlaw
  refine h.trans ?_
  have hQ0 : 0 < costlQ ε N := by linarith
  have hC : Ccube r J M C₁ ≤ brlCubeMax Ccube J n M C₁ := by
    unfold brlCubeMax
    refine (le_max_left _ 0).trans ?_
    exact single_le_sum (f := fun r => max (Ccube r J M C₁) 0) (fun _ _ => le_max_right _ _)
      (mem_range.2 (Nat.lt_succ_of_le hrn))
  have hk : brlKappaMin κ J n * Θ ≤ κ r J * Θ := by
    refine mul_le_mul_of_nonneg_right ?_ hΘ0
    exact Finset.inf'_le _ (mem_range.2 (Nat.lt_succ_of_le hrn))
  have hC0 : 0 ≤ brlCubeMax Ccube J n M C₁ :=
    sum_nonneg fun _ _ => le_max_right _ _
  calc Ccube r J M C₁ * costlQ ε N ^ (-(κ r J * Θ)) ≤
      brlCubeMax Ccube J n M C₁ * costlQ ε N ^ (-(κ r J * Θ)) :=
        mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hQ0.le _)
    _ ≤ brlCubeMax Ccube J n M C₁ * costlQ ε N ^ (-(brlKappaMin κ J n * Θ)) :=
        mul_le_mul_of_nonneg_left (cloc_rpow_anti hQ1 hk) hC0

/-- Paper: c:ostrowski-local with a retained first-window function (`nS = 1`), for bounded
`0 ≤ Θ ≤ Θ₀`. -/
theorem brl_local_bounded : ∀ (a : ℕ → ℕ) (A : ℕ), Bounded a A → ∀ (sh : COstLShape),
    sh.nS = 1 → ∀ d₀ : ℕ,
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ (κ : ℕ → ℕ → ℝ) (Ccube : ℕ → ℕ → ℝ → ℝ → ℝ), (∀ r J, 0 < κ r J) → ∀ Θ₀ : ℝ, 0 < Θ₀ →
      ∃ (C c N₀ : ℝ), 0 < c ∧ ∀ N : ℝ, N₀ ≤ N →
        ∀ data : COstLData sh, OstrowskiLocalHypotheses a sh ε N data →
        ∀ (tw : Fin data.count → MvPolynomial (Fin 2) ℝ), (∀ ι, (tw ι).totalDegree ≤ d₀) →
        ∀ (f : Fin data.count → Fin sh.ng × Fin (costlUpperCount sh ε) → Fin sh.nS →
            (Fin 2 → ℝ) → ℂ),
          (∀ ι b j, CUpGridFunction 2 ⌈costlQ ε N ^ (5 : ℕ)⌉₊ (f ι b j) ∧
            ∀ y, ‖f ι b j y‖ ≤ 1) →
        ∀ F : Fin sh.ng → Fin sh.nS → COstRFactors, (∀ i j, (F i j).Bounded) →
        ∀ Θ : ℝ, 0 ≤ Θ → Θ ≤ Θ₀ → BrlCubeHyp a sh ε N F κ Ccube Θ →
          ∑ ι, data.mass ι *
              ‖cupOriginalMean ⌊N ^ 2⌋₊ (costlT ε N) (data.datum ι).step (tw ι)
                (data.datum ι).P Prod.fst (costlUpperV a sh ε N) (f ι)
                (fun i j => costrLowerValue a sh.g₀ ε N i (F i j))‖ ≤
            C * costlQ ε N ^ (-(c * Θ)) := by
  classical
  intro a A hb sh hnS d₀
  have hng1 : 1 ≤ sh.ng := by have := sh.g₀.2; omega
  have hL2 := sh.Lstar_gt
  obtain ⟨CA, hCA, hband⟩ := costl_band A
  set Lb : ℝ := sh.ng * sh.Lstar + sh.ng with hLb
  have hLb0 : 0 < Lb := by
    have : (1 : ℝ) ≤ sh.ng := by exact_mod_cast hng1
    rw [hLb]; nlinarith
  obtain ⟨εU, hεU, hU⟩ := upperTree_holds sh.s d₀ sh.ng sh.nS 1 2 1 0 CA 1 sh.υ 10001 Lb 1
    sh.s_pos (by norm_num) le_rfl hCA one_pos sh.υ_pos sh.υ_le (by norm_num) hLb0 le_rfl
  refine ⟨min εU 1, lt_min hεU one_pos, min_le_right _ _, fun ε hε hεlt => ?_⟩
  have hεU' : ε < εU := lt_of_lt_of_le hεlt (min_le_left _ _)
  have hε1 : ε < 1 := lt_of_lt_of_le hεlt (min_le_right _ _)
  intro κ Ccube hκ Θ₀ hΘ₀
  obtain ⟨CU, cU, NU, Amax, hcU, hUε⟩ := hU ε hε hεU'
  set MB : ℝ := max sh.massBound 0 with hMB
  have hMB0 : 0 ≤ MB := le_max_right _ _
  set C₁' : ℝ := |sh.C₁| + 1 + 32 * MB with hC₁'
  set J := costlJ sh.g₀ ε with hJdef
  have hJ1 : 1 ≤ J := costl_J_pos sh.g₀ hε hε1
  -- the lower elimination for every number `A' ≤ A_max` of directions
  have hLA := fun A' : Fin (Amax + 1) => brl_lowerElim a A hb ε hε hε1 sh.ng sh.g₀
    (costmCp A'.val sh) (fun κ' => κ'.2.1) (costmκ₀ A'.val sh) rfl sh.massBound C₁'
    (brlKappaMin κ J (Fintype.card (costmCp A'.val sh)))
    (brlCubeMax Ccube J (Fintype.card (costmCp A'.val sh)) MB C₁') Θ₀
    (brl_kappaMin_pos hκ _ _) hΘ₀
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
  set c' : ℝ := min cL (min (cU / Θ₀) (1 / Θ₀)) with hc'
  have hc'0 : 0 < c' := lt_min hcL0 (lt_min (by positivity) (by positivity))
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
  intro data hyp tw htw f hf F hF Θ hΘ0 hΘ hcubeH
  have hFl : ∀ i j y, ‖costrLowerValue a sh.g₀ ε N i (F i j) y‖ ≤ 1 :=
    fun i j y => brl_lowerValue_norm_le a sh.g₀ ε N i (hF i j) y
  -- the retained cubes of the vertex copies
  have hRC : ∀ A' : Fin (Amax + 1), BrlRetCube a sh.g₀ ε N
      (fun κ' : costmCp A'.val sh => κ'.2.1) (costmκ₀ A'.val sh) (brlVertexF F) MB C₁'
      (brlCubeMax Ccube J (Fintype.card (costmCp A'.val sh)) MB C₁')
      (brlKappaMin κ J (Fintype.card (costmCp A'.val sh))) Θ := fun A' =>
    brl_retCube_of_hyp a sh hnS ε N hQ1 hJ1 F κ Ccube Θ hΘ0 hcubeH A'.val MB C₁'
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
    obtain ⟨A', B, hA, hC⟩ := hUε N Q hNU (by rw [one_mul]; exact le_of_eq rfl)
      (by rw [one_mul]; exact le_of_eq rfl)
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
  let Fl : Fin sh.ng → Fin sh.nS → ℝ → ℂ := fun i j => costrLowerValue a sh.g₀ ε N i (F i j)
  have hSA : ∀ A' : Fin (Amax + 1),
      ∑ ι, (if pA A' ι then data.mass ι else 0) * (hist A' ι).mean (fun b pairs =>
        cupLowerMean (costlT ε N) (data.datum ι).step (data.datum ι).P Fl
          ((hist A' ι).point b pairs)) ≤ max (CLA A') 0 * Q ^ (-(cL * Θ)) := by
    intro A'
    rw [← brl_lowerMean_eq data (BH A') (hist A') (pA A') a ε N F]
    have hyp' := costm_tree_lowerHyp a sh ε N data (BH A') (hist A') (pA A') hyp bad hbad
      (fun ι h => h.2) hCU'0 hQ2 hMQ
      (fun ι h E => ((hgood A' ι h).2.1 E).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hQ0.le _)))
      (fun ι h => (hgood A' ι h).2.2.2.1)
      (fun ι h b hb k pre hpre a' ha' haQ H hHd hHc => ((hgood A' ι h).2.2.2.2.2.1 b hb k pre
        hpre a' ha' haQ H hHd hHc).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hQ0.le _)))
    have h := hLA' A' N (le_trans (Finset.le_sup' NLA (Finset.mem_univ A')) hNL') _ _ _ _
      hyp' (brlVertexF F) (fun κ' => brl_vertexF_bounded hF κ') Θ hΘ0 hΘ (hRC A')
    refine h.trans ?_
    calc CLA A' * Q ^ (-(cLA A' * Θ)) ≤ max (CLA A') 0 * Q ^ (-(cLA A' * Θ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hQ0.le _)
      _ ≤ max (CLA A') 0 * Q ^ (-(cL * Θ)) := by
          refine mul_le_mul_of_nonneg_left (cloc_rpow_anti hQ1 ?_) (le_max_right _ _)
          exact mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ A')) hΘ0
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
  have hY : ∑ ι, data.mass ι * Y ι ≤ K * Q ^ (-(c' * Θ)) := by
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
          (data.datum ι).P Fl ((hist A' ι).point b pairs)) ≤ CL * Q ^ (-(c' * Θ)) := by
      refine (Finset.sum_le_sum fun A' _ => hSA A').trans ?_
      rw [hCL, Finset.sum_mul]
      refine Finset.sum_le_sum fun A' _ => mul_le_mul_of_nonneg_left (cloc_rpow_anti hQ1 ?_)
        (le_max_right _ _)
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) hΘ0
    have h2 : (∑ ι, data.mass ι) * (CU' * Q ^ (-cU)) ≤ MB * CU' * Q ^ (-(c' * Θ)) := by
      have hm : ∑ ι, data.mass ι ≤ MB := hyp.mass_le.trans (le_max_left _ _)
      have hQa : Q ^ (-cU) ≤ Q ^ (-(c' * Θ)) := cloc_rpow_anti hQ1 (by
        have h1 : c' ≤ cU / Θ₀ := (min_le_right _ _).trans (min_le_left _ _)
        have h2 : c' * Θ ≤ cU / Θ₀ * Θ₀ :=
          mul_le_mul h1 hΘ hΘ0 (by positivity)
        rwa [div_mul_cancel₀ _ hΘ₀.ne'] at h2)
      have hm0 : 0 ≤ ∑ ι, data.mass ι := Finset.sum_nonneg fun ι _ => data.mass_nonneg ι
      calc (∑ ι, data.mass ι) * (CU' * Q ^ (-cU)) ≤ MB * (CU' * Q ^ (-(c' * Θ))) :=
            mul_le_mul hm (mul_le_mul_of_nonneg_left hQa hCU'0)
              (mul_nonneg hCU'0 (Real.rpow_nonneg hQ0.le _)) hMB0
        _ = _ := by ring
    have h3 : ∑ ι ∈ bad, data.mass ι ≤ |sh.slopeBound| * Q ^ (-(c' * Θ)) := by
      refine hbadm.trans ?_
      calc sh.slopeBound * Q ^ (-1 : ℝ) ≤ |sh.slopeBound| * Q ^ (-1 : ℝ) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hQ0.le _)
        _ ≤ |sh.slopeBound| * Q ^ (-(c' * Θ)) := by
            refine mul_le_mul_of_nonneg_left (cloc_rpow_anti hQ1 ?_) (abs_nonneg _)
            have h1 : c' ≤ 1 / Θ₀ := (min_le_right _ _).trans (min_le_right _ _)
            have h2 : c' * Θ ≤ 1 / Θ₀ * Θ₀ := mul_le_mul h1 hΘ hΘ0 (by positivity)
            rwa [one_div_mul_cancel hΘ₀.ne'] at h2
    rw [hK]
    linarith
  -- Hölder and the root
  have hfin := cloc_final data.mass X Y data.mass_nonneg (fun ι => norm_nonneg _) hp1 hXY
    hMB0 (hyp.mass_le.trans (le_max_left _ _)) hK0 hQ0 hY
  refine hfin.trans (le_of_eq ?_)
  congr 2
  ring

end GelfondSarnak.LocalLaws
