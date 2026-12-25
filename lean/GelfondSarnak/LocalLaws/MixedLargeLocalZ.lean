import GelfondSarnak.LocalLaws.MixedLargeInterfaces
import GelfondSarnak.PisotNumeration.COstMLocal

/-!
# Mixed character bounds, case Z: the local estimate

Paper, Appendix `pisot-laws.tex`, Section `cllt:jointtree` ("Combined upper elimination"),
case Z: apply Lemma `c:upper-tree` to every datum with the root step of Table
`cllt:upper-parameter-table` (`R_0 = 1`, `α_* = α = 1/φ`, the upper frame of the mixed
coordinates); the ordinary lower windows are independent of `t` ("At each ordinary base `q_a`
all lower windows are independent of `t`") and drop out of the absolute lower mean; the
Zeckendorf lower windows are those of `c:ostrowski-local` with `a ≡ 1`, and the lower selection
is `PisotNumeration.COst.costl_lowerElim`; Jensen (Hölder) over the bounded data mass.

`mixedLocalZ_holds : MixedLocalStatementZ`.

The proof is the assembly of `PisotNumeration.COst.costm_local` (file `PisotNumeration/COstMLocal.lean`), with the
upper frame given by the hypotheses, the lower copies restricted to the Zeckendorf copies, and
the lower hypotheses without the root test (copies `mixedZ_offset_zero`,
`mixedZ_tree_lowerHyp` of `costm_offset_zero`, `costm_tree_lowerHyp`, which use only the mass
bound, test 2 and test 4).

The case `a ≡ 1`: `mixedZeckA_bounded`, `mixedZeckA_dAlpha`, `mixedZeckA_density`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset

open scoped ComplexConjugate

/-! ## The partial quotients `a ≡ 1` -/

/-- `a ≡ 1` is bounded by `A = 1`. -/
theorem mixedZeckA_bounded : COst.Bounded mixedZeckA 1 :=
  ⟨fun _ _ => le_rfl, fun _ _ => le_rfl⟩

open Classical in
/-- For `a ≡ 1`: `d_α = 1`. -/
theorem mixedZeckA_dAlpha : dAlpha mixedZeckA 1 = 1 := by
  unfold dAlpha
  rw [Finset.filter_true_of_mem (fun x hx => ?_)]
  · simp
  · have : x = 1 := by simp only [Finset.mem_Icc] at hx; omega
    subst this
    exact fun N => ⟨N, le_rfl, rfl⟩

open Classical in
/-- For `a ≡ 1`, `c:ostrowski-density` holds. -/
theorem mixedZeckA_density : DensityCondition mixedZeckA 1 := by
  unfold DensityCondition
  rw [mixedZeckA_dAlpha]
  have hd : PosLowerDensity {i | mixedZeckA i = 1} := by
    refine ⟨1, one_pos, 0, fun N _ => ?_⟩
    simp [mixedZeckA]
  rw [Finset.filter_true_of_mem (fun x hx => ?_)]
  · simp
  · have : x = 1 := by simp only [Finset.mem_Icc] at hx; omega
    subst this
    exact hd

/-! ## The restriction to the Zeckendorf copies -/

/-- The embedding of the Zeckendorf copies. -/
def mixedZEmb (sh : MixedZShape) (j : Fin sh.zc.card) : Fin sh.nS :=
  (sh.zc.equivFin.symm j).1

/-- The reference copy among the Zeckendorf copies. -/
def mixedZJstar (sh : MixedZShape) : Fin sh.zc.card :=
  sh.zc.equivFin ⟨sh.jstar, sh.jstar_mem⟩

theorem mixedZEmb_jstar (sh : MixedZShape) : mixedZEmb sh (mixedZJstar sh) = sh.jstar := by
  simp [mixedZEmb, mixedZJstar]

theorem mixedZEmb_injective (sh : MixedZShape) : Function.Injective (mixedZEmb sh) := by
  intro j j' h
  exact sh.zc.equivFin.symm.injective (Subtype.ext h)

theorem mixedZEmb_mem (sh : MixedZShape) (j : Fin sh.zc.card) : mixedZEmb sh j ∈ sh.zc :=
  (sh.zc.equivFin.symm j).2

/-- The Ostrowski shape of the Zeckendorf copies. -/
abbrev mixedZRestr (sh : MixedZShape) : COstLShape where
  s := sh.s
  s_pos := sh.s_pos
  ng := sh.ng
  g₀ := sh.g₀
  nS := sh.zc.card
  jstar := mixedZJstar sh
  υ := sh.cs.υ
  υ_pos := sh.cs.υ_pos
  υ_le := sh.cs.υ_le
  Lstar := 3
  Lstar_gt := by norm_num
  massBound := sh.massBound
  slopeBound := sh.cs.slopeBound
  C₁ := sh.cs.C₁

/-- One datum restricted to the Zeckendorf copies. -/
abbrev mixedZRestrDatum (sh : MixedZShape) (D : COstLDatum sh.ost) : COstLDatum (mixedZRestr sh) where
  P := fun i j => D.P i (mixedZEmb sh j)
  lead := D.lead
  degree_eq := fun i _ => D.degree_eq i _
  lead_eq := fun i _ => D.lead_eq i _
  step := D.step
  step_pos := D.step_pos
  vel := D.vel

/-- The data measure restricted to the Zeckendorf copies. -/
abbrev mixedZRestrData (sh : MixedZShape) (data : COstLData sh.ost) : COstLData (mixedZRestr sh) where
  count := data.count
  mass := data.mass
  mass_nonneg := data.mass_nonneg
  datum := fun ι => mixedZRestrDatum sh (data.datum ι)

/-! ## The lower hypotheses without the root test -/

section Hyp

variable (a : ℕ → ℕ) (sh : COstLShape) (ε N : ℝ) (data : COstLData sh) {A : ℕ}
  (B : Fin data.count → ℕ) (hist : ∀ ι, CUpHistory A (B ι)) (p : Fin data.count → Prop)
  [DecidablePred p]

/-- Copy of `PisotNumeration.COst.costm_offset_zero` with the mass bound and test 4 as hypotheses
(instead of all four tests). -/
theorem mixedZ_offset_zero (hmass : ∑ ι : Fin data.count, data.mass ι ≤ sh.massBound)
    (hoffset : ∀ j : Fin sh.nS, j ≠ sh.jstar → ∀ b ℓ : ℝ, 0 ≤ ℓ → ℓ ≤ 1 →
      costlOffsetMass a sh N data j b ℓ ≤ sh.C₁ * (ℓ + costlQ ε N ^ (-3 : ℝ)))
    {CU : ℝ} (hCU : 0 ≤ CU) (hQ2 : 2 ≤ costlQ ε N) (hMQ : max sh.massBound 0 * CU ≤ costlQ ε N)
    (h2 : ∀ ι, p ι → ∀ E : Set ℤ, |(hist ι).base.real (fun b => E.indicator 1 ((hist ι).X b)) -
        cupRealMean ⌊N ^ 2⌋₊ (E.indicator 1)| ≤ CU * costlQ ε N ^ (-5 : ℝ))
    (j : Fin sh.nS) (hj : j ≠ sh.jstar) (bo ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) :
    ∑ ω, costmMass data B hist p ω * (if Int.fract (alpha a *
        (costmArg data B hist ω ((fun _ => false), sh.g₀, j) 0 -
          costmArg data B hist ω (costmκ₀ A sh) 0) - bo) < ℓ then 1 else 0) ≤
      (|sh.C₁| + 1) * (ℓ + costlQ ε N ^ (-3 : ℝ)) := by
  classical
  set Q := costlQ ε N with hQdef
  have hQ0 : 0 < Q := by linarith
  have hQ5' : 0 ≤ Q ^ (-5 : ℝ) := Real.rpow_nonneg hQ0.le _
  have hQ3' : 0 ≤ Q ^ (-3 : ℝ) := Real.rpow_nonneg hQ0.le _
  set φ : Fin data.count → ℤ → ℝ := fun ι x => if Int.fract (alpha a *
    (((data.datum ι).P sh.g₀ j).eval (x : ℝ) - ((data.datum ι).P sh.g₀ sh.jstar).eval (x : ℝ)) -
      bo) < ℓ then 1 else 0 with hφ
  have hφ01' : ∀ ι x, φ ι x = 0 ∨ φ ι x = 1 := fun ι x => by
    simp only [hφ]; split_ifs <;> simp
  have hφ01 : ∀ ι x, 0 ≤ φ ι x := fun ι x => by
    rcases hφ01' ι x with h | h <;> rw [h]
    norm_num
  have e1 : ∑ ω, costmMass data B hist p ω * (if Int.fract (alpha a *
        (costmArg data B hist ω ((fun _ => false), sh.g₀, j) 0 -
          costmArg data B hist ω (costmκ₀ A sh) 0) - bo) < ℓ then 1 else 0) =
      ∑ ι, (if p ι then data.mass ι else 0) *
        (hist ι).base.real (fun b => φ ι ((hist ι).X b)) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun ι _ => ?_
    rw [← CUpHistory.cloc_mean_base, ← costm_mass_sum_inner]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [costmArg, costmκ₀, CUpHistory.cloc_point_zero, Int.cast_zero, mul_zero,
      add_zero, hφ]
  rw [e1]
  have hφ' : ∀ ι, φ ι = {x : ℤ | φ ι x = 1}.indicator 1 := by
    intro ι; funext x
    rcases hφ01' ι x with h | h
    · rw [h, Set.indicator_of_notMem (by simp [h])]
    · rw [h, Set.indicator_of_mem (by simp [h])]; rfl
  have hstep : ∀ ι, (if p ι then data.mass ι else 0) *
      (hist ι).base.real (fun b => φ ι ((hist ι).X b)) ≤
      data.mass ι * cupRealMean ⌊N ^ 2⌋₊ (φ ι) + data.mass ι * (CU * Q ^ (-5 : ℝ)) := by
    intro ι
    have hmean0 : 0 ≤ cupRealMean ⌊N ^ 2⌋₊ (φ ι) := by
      unfold cupRealMean
      exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun x _ => hφ01 ι x)
    by_cases hpι : p ι
    · rw [if_pos hpι, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (data.mass_nonneg _)
      have := h2 ι hpι {x : ℤ | φ ι x = 1}
      rw [← hφ' ι] at this
      have e2 : (hist ι).base.real (fun b => φ ι ((hist ι).X b)) =
          (hist ι).base.real (fun b => {x : ℤ | φ ι x = 1}.indicator 1 ((hist ι).X b)) :=
        congrArg _ (funext fun b => congrFun (hφ' ι) _)
      rw [e2]
      linarith [(abs_le.1 this).2]
    · rw [if_neg hpι, zero_mul]
      exact add_nonneg (mul_nonneg (data.mass_nonneg _) hmean0)
        (mul_nonneg (data.mass_nonneg _) (mul_nonneg hCU hQ5'))
  refine (Finset.sum_le_sum fun ι _ => hstep ι).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  have hoff := hoffset j hj bo ℓ hℓ0 hℓ1
  have hoffeq : ∑ ι, data.mass ι * cupRealMean ⌊N ^ 2⌋₊ (φ ι) =
      costlOffsetMass a sh N data j bo ℓ := rfl
  rw [hoffeq]
  have hm2 : (∑ ι, data.mass ι) * (CU * Q ^ (-5 : ℝ)) ≤ Q ^ (-3 : ℝ) := by
    have hm : ∑ ι, data.mass ι ≤ max sh.massBound 0 := hmass.trans (le_max_left _ _)
    have h1 : (∑ ι, data.mass ι) * (CU * Q ^ (-5 : ℝ)) ≤ Q * Q ^ (-5 : ℝ) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hm hCU).trans hMQ) hQ5'
    have h2' : Q * Q ^ (-5 : ℝ) ≤ Q ^ (-3 : ℝ) := by
      rw [show Q * Q ^ (-5 : ℝ) = Q ^ (-4 : ℝ) by
        rw [show (-4 : ℝ) = 1 + (-5) by norm_num, Real.rpow_add hQ0, Real.rpow_one]]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    linarith
  have h3 : sh.C₁ * (ℓ + Q ^ (-3 : ℝ)) ≤ |sh.C₁| * (ℓ + Q ^ (-3 : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  nlinarith

/-- Copy of `PisotNumeration.COst.costm_tree_lowerHyp` with the mass bound, test 2 and test 4 as
hypotheses (the root test is not used by the lower elimination). -/
theorem mixedZ_tree_lowerHyp (hmass : ∑ ι : Fin data.count, data.mass ι ≤ sh.massBound)
    (haffine : ∀ ι, 0 < data.mass ι → COstLAffineTest a sh ε N (data.datum ι))
    (hoffset : ∀ j : Fin sh.nS, j ≠ sh.jstar → ∀ b ℓ : ℝ, 0 ≤ ℓ → ℓ ≤ 1 →
      costlOffsetMass a sh N data j b ℓ ≤ sh.C₁ * (ℓ + costlQ ε N ^ (-3 : ℝ)))
    (bad : Finset (Fin data.count))
    (hbad : ∀ ι, 0 < data.mass ι → ι ∉ bad →
      DirTests a (costlQ ε N) (costlH ε) (data.datum ι).vel sh.g₀)
    (hp : ∀ ι, p ι → 0 < data.mass ι ∧ ι ∉ bad)
    {CU : ℝ} (hCU : 0 ≤ CU) (hQ2 : 2 ≤ costlQ ε N)
    (hMQ : max sh.massBound 0 * CU ≤ costlQ ε N)
    (h2 : ∀ ι, p ι → ∀ E : Set ℤ, |(hist ι).base.real (fun b => E.indicator 1 ((hist ι).X b)) -
        cupRealMean ⌊N ^ 2⌋₊ (E.indicator 1)| ≤ CU * costlQ ε N ^ (-5 : ℝ))
    (h4 : ∀ ι, p ι → (hist ι).AlmostSurely
      (fun b pairs => ∀ σ, |((hist ι).point b pairs σ : ℝ)| ≤ 2 * N ^ 2))
    (h6 : ∀ ι, p ι → ∀ b, (hist ι).base.weight b ≠ 0 → ∀ k : Fin A,
      ∀ pre : List (Fin (B ι) × Fin (B ι)),
      pre.length = k.val → ∀ a' : Fin 1 → ℤ, a' ≠ 0 → (∀ m, |(a' m : ℝ)| ≤ costlQ ε N ^ 6) →
      ∀ H : Polynomial ℝ, H.natDegree ≤ sh.s →
        H.coeff sh.s = cupRow a' (fun _ : Fin 1 => (data.datum ι).lead sh.g₀ * alpha a) *
          ((hist ι).D b k : ℝ) ^ sh.s →
        ‖((hist ι).law b pre).complex (fun p => GelfondSarnak.e (H.eval (p.val : ℝ)))‖ ≤
          CU * costlQ ε N ^ (-20 : ℝ)) :
    COstLLowerHyp a sh.g₀ (fun κ : costmCp A sh => κ.2.1) (costmκ₀ A sh) sh.massBound
      (|sh.C₁| + 1 + 32 * max sh.massBound 0) ε N
      (costmMass data B hist p) (costmVel data B hist) (costmArg data B hist) := by
  classical
  have hsum_le : ∑ ω, costmMass data B hist p ω ≤ sh.massBound := by
    rw [costm_mass_sum]
    refine le_trans (Finset.sum_le_sum fun ι _ => ?_) hmass
    split_ifs
    · exact le_rfl
    · exact data.mass_nonneg ι
  have hQ0 : 0 < costlQ ε N := by linarith
  have hQ3 : 0 ≤ costlQ ε N ^ (-3 : ℝ) := Real.rpow_nonneg hQ0.le _
  refine ⟨costm_mass_nonneg data B hist p, hsum_le, ?_, ?_, ?_⟩
  · intro ω hω
    obtain ⟨hpω, _⟩ := costm_mass_pos data B hist p hω
    obtain ⟨hm, hnb⟩ := hp ω.1 hpω
    exact hbad ω.1 hm hnb
  · intro ω hω κ t ht
    obtain ⟨hpω, hw⟩ := costm_mass_pos data B hist p hω
    obtain ⟨hm, _⟩ := hp ω.1 hpω
    have hz := (hist ω.1).cloc_of_almostSurely (h4 ω.1 hpω) ω.2.1 ω.2.2 hw κ.1
    have hT := haffine ω.1 hm κ.2.1 κ.2.2 ((hist ω.1).point ω.2.1 (List.ofFn ω.2.2) κ.1) t
      hz ht
    simpa [costmArg, costmVel] using hT
  · rintro ⟨σ, i, j⟩ hi hκ bo ℓ hℓ0 hℓ1
    simp only at hi
    subst hi
    have hC0 : 0 ≤ |sh.C₁| := abs_nonneg _
    have hℓQ : 0 ≤ ℓ + costlQ ε N ^ (-3 : ℝ) := by positivity
    by_cases hσ : ∃ k, σ k = true
    · have h := costm_offset_vertex a sh data B hist p hCU hQ2
        (hsum_le.trans (le_max_left _ _)) hMQ h6 σ hσ j bo ℓ hℓ0
      refine h.trans (mul_le_mul_of_nonneg_right ?_ hℓQ)
      linarith
    · push Not at hσ
      have hσ0 : σ = fun _ => false := funext fun k => by simpa using hσ k
      subst hσ0
      have hj : j ≠ sh.jstar := fun h => hκ (by subst h; rfl)
      have h := mixedZ_offset_zero a sh ε N data B hist p hmass hoffset hCU hQ2 hMQ h2 j hj bo
        ℓ hℓ0 hℓ1
      refine h.trans (mul_le_mul_of_nonneg_right ?_ hℓQ)
      have : 0 ≤ 32 * max sh.massBound 0 := by positivity
      linarith

end Hyp

/-! ## The lower mean with the ordinary factors -/

/-- Monotonicity of the history mean under an almost sure inequality. -/
theorem mixed_hist_mean_mono {A B : ℕ} (h : CUpHistory A B)
    {Prp : h.Base → List (Fin B × Fin B) → Prop} (hP : h.AlmostSurely Prp)
    (F G : h.Base → List (Fin B × Fin B) → ℝ) (hFG : ∀ b pairs, Prp b pairs → F b pairs ≤ G b pairs) :
    h.mean F ≤ h.mean G := by
  rw [h.cloc_mean_eq_sum, h.cloc_mean_eq_sum]
  refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun s _ => ?_
  have hw0 : 0 ≤ h.base.weight b * clocSeqW A (h.law b) s :=
    mul_nonneg (h.base.nonneg _) (clocSeqW_nonneg _ _ _)
  rcases hw0.lt_or_eq with hw | hw
  · exact mul_le_mul_of_nonneg_left (hFG b _ (h.cloc_of_almostSurely hP b s hw)) hw0
  · rw [← hw]; simp

/-- Restricting a product over the copies to the Zeckendorf copies. -/
theorem mixedZ_prod_restr (sh : MixedZShape) (g : Fin sh.nS → ℂ) :
    ∏ j, (if j ∈ sh.zc then g j else 1) = ∏ j : Fin sh.zc.card, g (mixedZEmb sh j) := by
  rw [Finset.prod_ite_mem, Finset.univ_inter, ← Finset.prod_coe_sort sh.zc]
  exact (Equiv.prod_comp sh.zc.equivFin.symm (fun x : sh.zc => g x)).symm

/-- Paper: `cllt:mixed-tests`, "At each ordinary base `q_a` all lower windows are independent
of `t`": at cube vertices in the rectangle `|z_σ| ≤ 2N²`, the absolute lower mean with the
ordinary lower factors is at most the absolute lower mean of the Zeckendorf copies alone. -/
theorem mixedZ_lowerMean_le (sh : MixedZShape) (ε N : ℝ) (D : COstLDatum sh.ost)
    (F : Fin sh.ng → Fin sh.nS → COstLFactors) (O : Fin sh.ng → Fin sh.nS → ℝ → ℂ)
    (hO : ∀ i j y, ‖O i j y‖ ≤ 1) (hconst : MixedLowerConst N (costlT ε N) D.step D.P O)
    {A : ℕ} (z : (Fin A → Bool) → ℤ) (hz : ∀ σ, |(z σ : ℝ)| ≤ 2 * N ^ 2) :
    cupLowerMean (costlT ε N) D.step D.P (mixedZLower sh ε N F O) z ≤
      cupLowerMean (costlT ε N) (mixedZRestrDatum sh D).step (mixedZRestrDatum sh D).P
        (fun i j => costlLowerValue mixedZeckA sh.g₀ ε N i (F i (mixedZEmb sh j))) z := by
  classical
  set T := costlT ε N with hT
  set K : ℂ := ∏ σ : Fin A → Bool, cupConj σ (∏ i, ∏ j, O i j ((D.P i j).eval (z σ : ℝ))) with hK
  have hK1 : ‖K‖ ≤ 1 := by
    rw [hK, norm_prod]
    refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun σ _ => ?_
    have h1 : ‖∏ i, ∏ j, O i j ((D.P i j).eval (z σ : ℝ))‖ ≤ 1 := by
      rw [norm_prod]
      refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => hO i j _
    unfold cupConj
    split_ifs
    · rwa [Complex.norm_conj]
    · exact h1
  set g : ℤ → ℂ := fun t => ∏ σ : Fin A → Bool, cupConj σ (∏ i, ∏ j : Fin sh.zc.card,
    costlLowerValue mixedZeckA sh.g₀ ε N i (F i (mixedZEmb sh j))
      ((D.P i (mixedZEmb sh j)).eval ((z σ : ℝ) + (D.step : ℝ) * t))) with hg
  have hpt : ∀ t ∈ Finset.Icc 1 T, (∏ σ : Fin A → Bool, cupConj σ (∏ i, ∏ j,
      mixedZLower sh ε N F O i j ((D.P i j).eval ((z σ : ℝ) + (D.step : ℝ) * ((t : ℤ) : ℝ))))) =
      g t * K := by
    intro t ht
    have ht' : |((t : ℤ) : ℝ)| ≤ 3 * (T : ℝ) := by
      have h1 := (Finset.mem_Icc.mp ht).2
      have h0 := (Finset.mem_Icc.mp ht).1
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
      have : (t : ℝ) ≤ T := by exact_mod_cast h1
      have : (0 : ℝ) ≤ T := Nat.cast_nonneg _
      linarith
    rw [hg, hK, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun σ _ => ?_
    have hc : ∀ x y : ℂ, cupConj σ (x * y) = cupConj σ x * cupConj σ y := by
      intro x y; unfold cupConj; split_ifs
      · exact map_mul _ _ _
      · rfl
    rw [← hc]
    congr 1
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold mixedZLower
    rw [Finset.prod_mul_distrib]
    congr 1
    · exact mixedZ_prod_restr sh _
    · refine Finset.prod_congr rfl fun j _ => ?_
      exact hconst i j (z σ) t (hz σ) ht'
  unfold cupLowerMean
  have hmean : cupMean T (fun t => ∏ σ : Fin A → Bool, cupConj σ (∏ i, ∏ j,
      mixedZLower sh ε N F O i j ((D.P i j).eval ((z σ : ℝ) + (D.step : ℝ) * t)))) =
      cupMean T g * K := by
    unfold cupMean
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun t ht => ?_
    exact hpt t ht
  calc ‖_‖ = ‖cupMean T g * K‖ := congrArg norm hmean
    _ = ‖cupMean T g‖ * ‖K‖ := norm_mul _ _
    _ ≤ ‖cupMean T g‖ * 1 := mul_le_mul_of_nonneg_left hK1 (norm_nonneg _)
    _ = ‖cupMean T g‖ := mul_one _
    _ = _ := rfl

/-- The lower factors of case Z are bounded by one. -/
theorem mixedZLower_norm_le (sh : MixedZShape) (ε N : ℝ) (F : Fin sh.ng → Fin sh.nS → COstLFactors)
    (hF : ∀ i j, (F i j).Bounded) (O : Fin sh.ng → Fin sh.nS → ℝ → ℂ)
    (hO : ∀ i j y, ‖O i j y‖ ≤ 1) (i : Fin sh.ng) (j : Fin sh.nS) (v : ℝ) :
    ‖mixedZLower sh ε N F O i j v‖ ≤ 1 := by
  unfold mixedZLower
  rw [norm_mul]
  have h1 : ‖(if j ∈ sh.zc then costlLowerValue mixedZeckA sh.g₀ ε N i (F i j) v else 1)‖ ≤ 1 := by
    split_ifs
    · exact costm_lowerValue_norm_le _ _ _ _ _ (hF i j) v
    · simp
  calc _ ≤ 1 * 1 := mul_le_mul h1 (hO i j v) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-! ## The local estimate -/

set_option maxHeartbeats 4000000 in
/-- Paper: Section `cllt:jointtree`, case Z (`MixedLocalStatementZ`): Lemma `c:upper-tree`
with the root step (`R_0 = 1`, `α_* = 1/φ`) on the upper frame of the mixed coordinates, the
ordinary lower factors (independent of `t`) dropped from the absolute lower mean, the lower
selection `costl_lowerElim` for `a ≡ 1` on the Zeckendorf copies, and Hölder over the bounded
data mass. Assembly as in `PisotNumeration.COst.costm_local`. -/
theorem mixedLocalZ_holds : MixedLocalStatementZ := by
  classical
  intro sh d₀
  obtain ⟨εU, hεU, hU⟩ := upperTree_holds sh.s d₀ sh.ng sh.nS sh.cs.nfam 2 1 sh.cs.C₀ sh.cs.CA
    sh.cs.cgrid sh.cs.υ 10001 sh.cs.Lb 1 sh.s_pos (by norm_num) sh.cs.C₀_nonneg sh.cs.CA_nonneg
    sh.cs.cgrid_pos sh.cs.υ_pos sh.cs.υ_le (by norm_num) sh.cs.Lb_pos le_rfl
  obtain ⟨εL, hεL, hLow⟩ := costl_lowerElim mixedZeckA 1 mixedZeckA_bounded mixedZeckA_density
  refine ⟨min εU (min εL 1), lt_min hεU (lt_min hεL one_pos), fun ε hε hεlt => ?_⟩
  have hεU' : ε < εU := lt_of_lt_of_le hεlt (min_le_left _ _)
  have hεL' : ε < εL := lt_of_lt_of_le hεlt ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨CU, cU, NU, Amax, hcU, hUε⟩ := hU ε hε hεU'
  set MB : ℝ := max sh.massBound 0 with hMB
  have hMB0 : 0 ≤ MB := le_max_right _ _
  -- the lower elimination for every number `A' ≤ A_max` of directions
  have hLA := fun A' : Fin (Amax + 1) => hLow ε hε hεL' sh.ng sh.g₀
    (costmCp A'.val (mixedZRestr sh)) (fun κ => κ.2.1) (costmκ₀ A'.val (mixedZRestr sh)) rfl
    sh.massBound (|sh.cs.C₁| + 1 + 32 * MB)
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
  set K : ℝ := CL + MB * CU' + |sh.cs.slopeBound| with hK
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
  obtain ⟨hT1, hTQ⟩ := costm_T_le hQ2
  set Q := costlQ ε N with hQdef
  have hQ1 : 1 ≤ Q := by linarith
  have hQ0 : 0 < Q := by linarith
  have hMQ : MB * CU' ≤ Q := by
    have hX := le_max_right (2 : ℝ) (CU' * (MB + 1) + CU' + 1)
    nlinarith
  intro fr hfr data hyp tw htw f hf F hF O hO hOc
  set Fl : Fin sh.ng → Fin sh.nS → ℝ → ℂ := mixedZLower sh ε N F O with hFldef
  have hFl : ∀ i j y, ‖Fl i j y‖ ≤ 1 := mixedZLower_norm_le sh ε N F hF O hO
  -- the upper tree for every datum of positive mass
  have hUT : ∀ ι : Fin data.count, ∃ (A' B : ℕ), A' ≤ Amax ∧ (0 < data.mass ι →
      UpperTreeConclusion sh.s A' B N Q CU cU (costlT ε N) (data.datum ι).step 1 (tw ι)
        (data.datum ι).P fr.grp fr.v (f ι)
        (fun m => (data.datum ι).lead sh.g₀ * (fun _ : Fin 1 => alpha mixedZeckA) m)) := by
    intro ι
    by_cases hm : 0 < data.mass ι
    swap
    · exact ⟨0, 0, Nat.zero_le _, fun h => absurd h hm⟩
    obtain ⟨A', B, hA, hC⟩ := hUε N Q hNU (by rw [one_mul]; exact le_of_eq rfl)
      (by rw [one_mul]; exact le_of_eq rfl) fr.L fr.grp fr.fam fr.ht fr.v fr.R (f ι)
      (data.datum ι).P (data.datum ι).lead (data.datum ι).step 1 (costlT ε N) (tw ι)
      (fun _ : Fin 1 => alpha mixedZeckA) sh.g₀ hfr.band hfr.card hfr.grid (hf ι)
      (fun i j => by
          have hd : ((data.datum ι).P i j).natDegree = sh.s := (data.datum ι).degree_eq i j
          exact ⟨hd.le, by rw [← hd]; exact (data.datum ι).lead_eq i j⟩)
      (data.datum ι).step_pos (htw ι) le_rfl
      (by norm_num; exact Real.one_le_rpow hN1 (by norm_num))
      (fun b => hyp.root ι hm b) hT1 hTQ
    exact ⟨A', B, hA, fun _ => hC⟩
  choose Aι Bι hAι hconc using hUT
  obtain ⟨bad, hbadm, hbad⟩ := hyp.dir
  -- the data handled at `A'` directions, with their histories
  let good : Fin data.count → Prop := fun ι => 0 < data.mass ι ∧ ι ∉ bad
  let pA : Fin (Amax + 1) → Fin data.count → Prop := fun A' ι => A'.val = Aι ι ∧ good ι
  have hH : ∀ (A' : Fin (Amax + 1)) (ι : Fin data.count), ∃ (B' : ℕ) (h : CUpHistory A'.val B'),
      pA A' ι → ClocTreeGood sh.s A'.val B' N Q CU cU (costlT ε N) (data.datum ι).step 1
        (tw ι) (data.datum ι).P fr.grp fr.v (f ι)
        (fun m => (data.datum ι).lead sh.g₀ * (fun _ : Fin 1 => alpha mixedZeckA) m) h := by
    intro A' ι
    by_cases hpA : pA A' ι
    · have h := hconc ι hpA.2.1
      rw [← hpA.1] at h
      obtain ⟨hist, hg⟩ := h
      exact ⟨Bι ι, hist, fun _ => hg⟩
    · exact ⟨1, clocTrivHist A'.val, fun h => absurd h hpA⟩
  choose BH hist hgood using hH
  -- the defect
  set δ : ℝ := distZ (F sh.g₀ sh.jstar).θ ^ 2 with hδ
  have hδ0 : 0 ≤ δ := sq_nonneg _
  -- the restriction to the Zeckendorf copies
  set data' : COstLData (mixedZRestr sh) := mixedZRestrData sh data with hdata'
  set F' : Fin (mixedZRestr sh).ng → Fin (mixedZRestr sh).nS → COstLFactors :=
    fun i j => F i (mixedZEmb sh j) with hF'
  have hF'b : ∀ i j, (F' i j).Bounded := fun i j => hF i _
  have hmass' : ∑ ι : Fin data'.count, data'.mass ι ≤ (mixedZRestr sh).massBound := hyp.mass_le
  have haff' : ∀ ι, 0 < data'.mass ι →
      COstLAffineTest mixedZeckA (mixedZRestr sh) ε N (data'.datum ι) :=
    fun ι hm i j => hyp.affine ι hm i (mixedZEmb sh j)
  have hoff' : ∀ j : Fin (mixedZRestr sh).nS, j ≠ (mixedZRestr sh).jstar → ∀ b ℓ : ℝ,
      0 ≤ ℓ → ℓ ≤ 1 → costlOffsetMass mixedZeckA (mixedZRestr sh) N data' j b ℓ ≤
        (mixedZRestr sh).C₁ * (ℓ + costlQ ε N ^ (-3 : ℝ)) := by
    intro j hj b ℓ h0 h1
    have he : costlOffsetMass mixedZeckA (mixedZRestr sh) N data' j b ℓ =
        costlOffsetMass mixedZeckA sh.ost N data (mixedZEmb sh j) b ℓ := by
      have hj' : mixedZEmb sh (mixedZJstar sh) = sh.jstar := mixedZEmb_jstar sh
      show ∑ ι : Fin data.count, data.mass ι * cupRealMean ⌊N ^ 2⌋₊ (fun x =>
          if Int.fract (alpha mixedZeckA * (((data.datum ι).P sh.g₀ (mixedZEmb sh j)).eval (x : ℝ) -
            ((data.datum ι).P sh.g₀ (mixedZEmb sh (mixedZJstar sh))).eval (x : ℝ)) - b) < ℓ
          then 1 else 0) = _
      rw [hj']
      rfl
    rw [he]
    refine hyp.offset _ (mixedZEmb_mem sh j) (fun h => hj (mixedZEmb_injective sh
      (h.trans (mixedZEmb_jstar sh).symm))) b ℓ h0 h1
  have hbad' : ∀ ι, 0 < data'.mass ι → ι ∉ bad →
      DirTests mixedZeckA (costlQ ε N) (costlH ε) (data'.datum ι).vel (mixedZRestr sh).g₀ :=
    fun ι hm hb => hbad ι hm hb
  have hSA : ∀ A' : Fin (Amax + 1),
      ∑ ι, (if pA A' ι then data.mass ι else 0) * (hist A' ι).mean (fun b pairs =>
        cupLowerMean (costlT ε N) (data.datum ι).step (data.datum ι).P Fl
          ((hist A' ι).point b pairs)) ≤ max (CLA A') 0 * Q ^ (-(cL * δ)) := by
    intro A'
    have hle : ∑ ι, (if pA A' ι then data.mass ι else 0) * (hist A' ι).mean (fun b pairs =>
        cupLowerMean (costlT ε N) (data.datum ι).step (data.datum ι).P Fl
          ((hist A' ι).point b pairs)) ≤
        ∑ ι, (if pA A' ι then data'.mass ι else 0) * (hist A' ι).mean (fun b pairs =>
          cupLowerMean (costlT ε N) (data'.datum ι).step (data'.datum ι).P
            (fun i j => costlLowerValue mixedZeckA (mixedZRestr sh).g₀ ε N i (F' i j))
            ((hist A' ι).point b pairs)) := by
      refine Finset.sum_le_sum fun ι _ => ?_
      by_cases hpA : pA A' ι
      · simp only [if_pos hpA]
        refine mul_le_mul_of_nonneg_left ?_ (data.mass_nonneg ι)
        refine mixed_hist_mean_mono (hist A' ι) ((hgood A' ι hpA).2.2.2.1) _ _
          fun b pairs hz => ?_
        exact mixedZ_lowerMean_le sh ε N (data.datum ι) F O hO (hOc ι hpA.2.1) _ hz
      · simp only [if_neg hpA, zero_mul, le_refl]
    refine hle.trans ?_
    have hEq := costm_lowerMean_eq data' (BH A') (hist A') (pA A') mixedZeckA ε N F'
    have hyp' := mixedZ_tree_lowerHyp mixedZeckA (mixedZRestr sh) ε N data' (BH A') (hist A')
      (pA A') hmass' haff' hoff' bad hbad' (fun ι h => h.2) hCU'0 hQ2 hMQ
      (fun ι h E => ((hgood A' ι h).2.1 E).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hQ0.le _)))
      (fun ι h => (hgood A' ι h).2.2.2.1)
      (fun ι h b hb k pre hpre a' ha' haQ H hHd hHc => ((hgood A' ι h).2.2.2.2.2.1 b hb k pre
        hpre a' ha' haQ H hHd hHc).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hQ0.le _)))
    have h := hLA' A' N (le_trans (Finset.le_sup' NLA (Finset.mem_univ A')) hNL') _ _ _ _
      hyp' (costlVertexF F') (fun κ => costl_vertexF_bounded hF'b κ)
    have hδ' : distZ ((dAlpha mixedZeckA 1 : ℝ) *
        (costlVertexF F' (costmκ₀ A'.val (mixedZRestr sh))).θ) ^ 2 = δ := by
      have hv := costm_vertexF_zero (A := A'.val) F' (mixedZRestr sh).g₀ (mixedZRestr sh).jstar
      have hθ : (F' (mixedZRestr sh).g₀ (mixedZRestr sh).jstar).θ = (F sh.g₀ sh.jstar).θ := by
        show (F sh.g₀ (mixedZEmb sh (mixedZJstar sh))).θ = _
        rw [mixedZEmb_jstar]
      unfold costmκ₀
      rw [hv, hθ, mixedZeckA_dAlpha, Nat.cast_one, one_mul]
    rw [hδ', hEq] at h
    refine le_trans (le_of_eq ?_) (h.trans ?_)
    · refine Finset.sum_congr rfl fun ι _ => ?_
      congr 1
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
    (data.datum ι).step (tw ι) (data.datum ι).P fr.grp fr.v (f ι) Fl‖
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
      have hδ4 : δ ≤ 1 / 4 := by
        have h1 : distZ (F sh.g₀ sh.jstar).θ ≤ 1 / 2 := by
          unfold distZ; exact abs_sub_round _
        have h0 : 0 ≤ distZ (F sh.g₀ sh.jstar).θ := abs_nonneg _
        rw [hδ]; nlinarith
      have hQa : Q ^ (-cU) ≤ Q ^ (-(c' * δ)) := cloc_rpow_anti hQ1 (by
        have : c' ≤ 4 * cU := (min_le_right _ _).trans (min_le_left _ _)
        have : 0 ≤ c' := hc'0.le
        nlinarith)
      have hm0 : 0 ≤ ∑ ι, data.mass ι := Finset.sum_nonneg fun ι _ => data.mass_nonneg ι
      calc (∑ ι, data.mass ι) * (CU' * Q ^ (-cU)) ≤ MB * (CU' * Q ^ (-(c' * δ))) :=
            mul_le_mul hm (mul_le_mul_of_nonneg_left hQa hCU'0)
              (mul_nonneg hCU'0 (Real.rpow_nonneg hQ0.le _)) hMB0
        _ = _ := by ring
    have h3 : ∑ ι ∈ bad, data.mass ι ≤ |sh.cs.slopeBound| * Q ^ (-(c' * δ)) := by
      refine hbadm.trans ?_
      have hδ4 : δ ≤ 1 / 4 := by
        have h1 : distZ (F sh.g₀ sh.jstar).θ ≤ 1 / 2 := by
          unfold distZ; exact abs_sub_round _
        have h0 : 0 ≤ distZ (F sh.g₀ sh.jstar).θ := abs_nonneg _
        rw [hδ]; nlinarith
      calc sh.cs.slopeBound * Q ^ (-1 : ℝ) ≤ |sh.cs.slopeBound| * Q ^ (-1 : ℝ) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hQ0.le _)
        _ ≤ |sh.cs.slopeBound| * Q ^ (-(c' * δ)) := by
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

end GelfondSarnak.LocalLaws
