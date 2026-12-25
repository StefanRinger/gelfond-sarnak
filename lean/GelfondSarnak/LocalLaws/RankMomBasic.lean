import GelfondSarnak.LocalLaws.RankPlltMomentStatement
import GelfondSarnak.LocalLaws.RankPlltSample
import GelfondSarnak.LocalLaws.ToolsReadoutMain
import GelfondSarnak.LocalLaws.ToolsLatticeTorus
import GelfondSarnak.PisotNumeration.CTorEndo
import GelfondSarnak.PisotNumeration.CRankObj
import GelfondSarnak.PisotNumeration.CRankDisp
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Basic tools for the moment comparison (cllt:pmom)

Paper, `appendices/pisot-laws.tex`, Section `cllt:pisot-inner`, paragraph "Grids and
products": "All approximations preserve the modulus bounds, so accumulated replacement errors in
products of `j ≤ J` digits and the resonance are `O((J+1)(1+a_*)^J H^{−c})`. Expand the smoothed
digit product in modes first. When `λ = 0` its contribution on the sample factors exactly as its
constant value times the sample mean of the smoothed resonance. It has the same digit value on
`U` […]. For `λ ≠ 0` expand the smoothed resonance too […]."

This file contains the measure-theoretic skeleton of this paragraph, for an arbitrary sample
probability measure and an arbitrary model probability measure on `ℝ`:

* `rmom_replace`: the telescoping replacement estimate for products of bounded functions;
* `rmom_trig_prod`: a product of trigonometric polynomials read at the torus points
  `p_{ℓ_ν}(x)` is `∑_κ (∏_ν a_ν(κ_ν)) e(−λ(κ)x)`, `λ(κ) = ∑_ν ξ(κ_ν)β^{−ℓ_ν}`;
* `rmom_mode_compare`: the modes with `λ = 0` cancel exactly between sample and model;
* `rmom_select_core`: the combination, i.e. the abstract form of (cllt:pselected).

Copied with new names (origin noted at each copy): `rmom_integrable_plaw`
(`integrable_plawMeasure`, `LocalLaws/RankPlltCentral.lean`), `rmom_digitAt_le`
(`digitAt_le_floor`, ibid.), `rmom_mFourier_torPt`, `rmom_torPt_continuous`,
`rmom_integral_e_le`, `rmom_intEval_cast` (`rgrid_mFourier_torPt`, `rgrid_torPt_continuous`,
`rgrid_integral_e_le`, `rgrid_intEval_cast`, `LocalLaws/RankGridMeasure.lean`),
`rmom_intEval_nonneg_eventually` (`ost_intEval_nonneg_eventually`,
`LocalLaws/OstCompareH.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory UnitAddTorus GelfondSarnak.Pisot GelfondSarnak.PisotNumeration
  GelfondSarnak.Targets

/-! ### Copies of small lemmas -/

/-- Copy of `integrable_plawMeasure` (`LocalLaws/RankPlltCentral.lean`). -/
theorem rmom_integrable_plaw {G : Type} [NormedAddCommGroup G] (ps : Bool) (X : ℝ)
    (f : ℕ → G) : Integrable f (plawMeasure ps X) := by
  unfold plawMeasure
  refine integrable_finsetSum_measure.2 fun n _ => ?_
  exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- Copy of `digitAt_le_floor` (`LocalLaws/RankPlltCentral.lean`). -/
theorem rmom_digitAt_le {β : ℝ} (hβ : 1 < β) (x : ℝ) (i : ℕ) : digitAt β x i ≤ ⌊β⌋₊ := by
  unfold digitAt
  set y := x / β ^ (max i (topPlace β x) + 1)
  have hy1 : y < 1 := by
    have hp : 0 < β ^ (max i (topPlace β x) + 1) := pow_pos (by linarith) _
    rw [div_lt_one hp]
    exact (lt_pow_topPlace hβ x).trans_le (pow_le_pow_right₀ hβ.le (by omega))
  have hit : ∀ k : ℕ, (betaMap β)^[k] y < 1 := by
    intro k
    cases k with
    | zero => exact hy1
    | succ k => rw [Function.iterate_succ_apply']; exact betaMap_lt_one β _
  apply Nat.floor_le_floor
  have := hit (max i (topPlace β x) - i)
  nlinarith

/-- The rank digits are `≤ ⌊β⌋` (the word of the rank object is legal from the cap one). -/
theorem rmom_rankDigit_le {β : ℝ} [Fact (IsIntegral ℤ β)] (hβ : 1 < β) {m : ℝ → ℕ}
    (hm : ∀ a ∈ caps β, 0 < m a) (v i : ℕ) : rankDigitAt β m v i ≤ ⌊β⌋₊ := by
  have h := crank_objOf_get hβ hm v
  obtain ⟨-, hleg, -, -⟩ := crank_mem (m := m) (v + 1) 1 _ (List.mem_of_getElem? h)
  have hd := crank_digits_le hβ one_pos le_rfl hleg
  unfold rankDigitAt
  rw [List.getD_eq_getElem?_getD]
  cases hget : ((crankObjOf β m v).1.reverse)[i]? with
  | none => simp
  | some d =>
    simp only [Option.getD_some]
    exact hd d (List.mem_reverse.1 (List.mem_of_getElem? hget))

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Copy of `rgrid_mFourier_torPt` (`LocalLaws/RankGridMeasure.lean`):
`e(k·p_ℓ(x)) = e(−ξ(k)β^{−ℓ}x)`. -/
theorem rmom_mFourier_torPt (k : Fin (dimP β) → ℤ) (ℓ : ℕ) (x : ℝ) :
    mFourier k (torPt β ℓ x) = e (-(modeFreq β k / β ^ ℓ) * x) := by
  unfold torPt
  rw [ctorTor_mFourier_proj, e_eq_exp]
  congr 1
  have hsum : (∑ p, (k p : ℝ) * physPoint β (-(x / β ^ ℓ)) p) =
      -(modeFreq β k / β ^ ℓ) * x := by
    simp only [physPoint, modeFreq]
    rw [neg_mul, Finset.sum_div, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  rw [hsum]
  push_cast
  ring

/-- Copy of `rgrid_torPt_continuous` (`LocalLaws/RankGridMeasure.lean`). -/
theorem rmom_torPt_continuous (ℓ : ℕ) : Continuous (torPt β ℓ) := by
  have : torPt β ℓ = fun x => ctorProj (fun p => -(x / β ^ ℓ) * eta β p) := rfl
  rw [this]
  exact ctorProj_continuous.comp (continuous_pi fun p =>
    ((continuous_id.div_const _).neg).mul continuous_const)

/-- Copy of `rgrid_integral_e_le` (`LocalLaws/RankGridMeasure.lean`):
`‖∫₀^T e(−ax) dx‖ ≤ 1/(π|a|)` for `a ≠ 0`. -/
theorem rmom_integral_e_le {a : ℝ} (ha : a ≠ 0) {T : ℝ} (hT : 0 ≤ T) :
    ‖∫ x in Set.Ico 0 T, e (-a * x)‖ ≤ 1 / (Real.pi * |a|) := by
  set c : ℂ := ((-(2 * Real.pi * a) : ℝ) : ℂ) * Complex.I with hc
  have hc0 : c ≠ 0 := by
    rw [hc]
    refine mul_ne_zero ?_ Complex.I_ne_zero
    exact_mod_cast (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) ha))
  have hfun : ∀ x : ℝ, e (-a * x) = Complex.exp (c * x) := fun x => by
    rw [e_eq_exp, hc]; congr 1; push_cast; ring
  simp_rw [hfun]
  rw [integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hT, integral_exp_mul_complex hc0]
  have hnorm : ∀ y : ℝ, ‖Complex.exp (c * y)‖ = 1 := fun y => by
    rw [hc, show ((-(2 * Real.pi * a) : ℝ) : ℂ) * Complex.I * (y : ℂ) =
      ((-(2 * Real.pi * a) * y : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hcn : ‖c‖ = 2 * Real.pi * |a| := by
    rw [hc, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  rw [norm_div, hcn]
  have hpa : 0 < Real.pi * |a| := mul_pos Real.pi_pos (abs_pos.mpr ha)
  have hnum : ‖Complex.exp (c * T) - Complex.exp (c * (0 : ℝ))‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [hnorm, hnorm]; norm_num
  rw [div_le_div_iff₀ (by positivity) hpa]
  nlinarith

/-- Copy of `rgrid_intEval_cast` (`LocalLaws/RankGridMeasure.lean`). -/
theorem rmom_intEval_cast {P : Polynomial ℚ} (hP : IntegerValued P) (n : ℕ) :
    ((intEval P n : ℤ) : ℝ) = (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) := by
  obtain ⟨m, hm⟩ := hP n
  have h1 : intEval P n = m := by unfold intEval; rw [hm, Int.floor_intCast]
  rw [h1, Polynomial.eval_natCast_map, hm]
  simp

omit [Fact (IsIntegral ℤ β)] in
/-- Copy of `ost_intEval_nonneg_eventually` (`LocalLaws/OstCompareH.lean`). -/
theorem rmom_intEval_nonneg_eventually {P : Polynomial ℚ} (hP : IntegerValued P)
    (hdeg : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → 0 ≤ intEval P n := by
  set R : Polynomial ℝ := P.map (algebraMap ℚ ℝ)
  have hdeg' : 0 < R.degree := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap ℚ ℝ).injective]
    exact Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
  have hlc : 0 ≤ R.leadingCoeff := by
    rw [Polynomial.leadingCoeff_map_of_injective (algebraMap ℚ ℝ).injective]
    simpa using (show (0 : ℝ) ≤ (P.leadingCoeff : ℝ) by exact_mod_cast hlead.le)
  have ht := (Polynomial.tendsto_atTop_of_leadingCoeff_nonneg _ hdeg' hlc).comp
    tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (ht.eventually (Filter.eventually_ge_atTop (0 : ℝ)))
  refine ⟨N, fun n hn => ?_⟩
  have h2 := hN n hn
  simp only [Function.comp] at h2
  obtain ⟨m, hm⟩ := hP n
  have hI : intEval P n = m := by unfold intEval; rw [hm]; simp
  have hR : R.eval (n : ℝ) = (m : ℝ) := by
    simp only [R]
    rw [Polynomial.eval_map, Polynomial.eval₂_at_natCast, hm]; simp
  rw [hI]
  have : (0 : ℝ) ≤ (m : ℝ) := hR ▸ h2
  exact_mod_cast this

/-! ### The telescoping replacement -/

omit [Fact (IsIntegral ℤ β)] in
/-- Paper, "Grids and products": "accumulated replacement errors in products": for functions
bounded by `B`, `‖∫∏f − ∫∏g‖ ≤ B^{|ι|−1} ∑_i ∫‖f_i − g_i‖`. -/
theorem rmom_replace {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    {ι : Type} [Fintype ι] [DecidableEq ι] (f g : ι → Ω → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i x, ‖f i x‖ ≤ B) (hg : ∀ i x, ‖g i x‖ ≤ B)
    (hfi : Integrable (fun x => ∏ i, f i x) μ) (hgi : Integrable (fun x => ∏ i, g i x) μ)
    (hdi : ∀ i, Integrable (fun x => ‖f i x - g i x‖) μ) :
    ‖(∫ x, ∏ i, f i x ∂μ) - ∫ x, ∏ i, g i x ∂μ‖ ≤
      B ^ (Fintype.card ι - 1) * ∑ i, ∫ x, ‖f i x - g i x‖ ∂μ := by
  rw [← integral_sub hfi hgi]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt : ∀ x, ‖(∏ i, f i x) - ∏ i, g i x‖ ≤
      B ^ (Fintype.card ι - 1) * ∑ i, ‖f i x - g i x‖ := fun x =>
    norm_prod_sub_prod_le_pow Finset.univ (fun i => f i x) (fun i => g i x) hB
      (fun i _ => hf i x) (fun i _ => hg i x)
  have hsumi : Integrable (fun x => B ^ (Fintype.card ι - 1) * ∑ i, ‖f i x - g i x‖) μ :=
    (integrable_finsetSum _ fun i _ => hdi i).const_mul _
  calc ∫ x, ‖(∏ i, f i x) - ∏ i, g i x‖ ∂μ ≤
      ∫ x, B ^ (Fintype.card ι - 1) * ∑ i, ‖f i x - g i x‖ ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hsumi
          (Filter.Eventually.of_forall hpt)
    _ = _ := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ => hdi i]

/-! ### Products of trigonometric polynomials at the torus points -/

/-- The ordinary frequency `λ(κ) = ∑_ν ξ(κ_ν)β^{−ℓ_ν}` of a product of torus modes. -/
def rmomLam {j : ℕ} (ℓ : Fin j → ℕ) (κ : Fin j → Fin (dimP β) → ℤ) : ℝ :=
  ∑ ν, modeFreq β (κ ν) * (β ^ ℓ ν)⁻¹

/-- `∏_ν f_ν(p_{ℓ_ν}(x)) = ∑_κ (∏_ν a_ν(κ_ν)) e(−λ(κ)x)`. -/
theorem rmom_trig_prod {j : ℕ} (ℓ : Fin j → ℕ) (K : ℕ)
    (coef : Fin j → (Fin (dimP β) → ℤ) → ℂ) (x : ℝ) :
    ∏ ν, trigEval β K (coef ν) (torPt β (ℓ ν) x) =
      ∑ κ ∈ Fintype.piFinset (fun _ : Fin j => (torusBox K : Finset (Fin (dimP β) → ℤ))),
        (∏ ν, coef ν (κ ν)) * e (-(rmomLam ℓ κ) * x) := by
  unfold trigEval
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  simp_rw [rmom_mFourier_torPt]
  rw [← e_sum]
  congr 1
  unfold rmomLam
  rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [div_eq_mul_inv]
  ring

theorem rmom_trig_continuous (ℓ K : ℕ) (coef : (Fin (dimP β) → ℤ) → ℂ) :
    Continuous fun x : ℝ => trigEval β K coef (torPt β ℓ x) := by
  unfold trigEval
  exact continuous_finsetSum _ fun k _ =>
    continuous_const.mul ((mFourier k).continuous.comp (rmom_torPt_continuous ℓ))

omit [Fact (IsIntegral ℤ β)] in
theorem rmom_integrable_of_continuous (μ : Measure ℝ) [IsFiniteMeasure μ] {f : ℝ → ℂ}
    (hf : Continuous f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall hC)

/-- Paper, "Grids and products": "When `λ = 0` its contribution on the sample factors exactly
as its constant value times the sample mean of the smoothed resonance. It has the same digit
value on `U`." The modes with `λ ≠ 0` are bounded by `η` each. -/
theorem rmom_mode_compare {Ω : Type} [MeasurableSpace Ω] (μS : Measure Ω)
    [IsProbabilityMeasure μS] (μM : Measure ℝ) [IsProbabilityMeasure μM] {j : ℕ}
    (vS : Ω → ℝ) (χt : Ω → ℂ) (ℓ : Fin j → ℕ) (K : ℕ)
    (coef : Fin j → (Fin (dimP β) → ℤ) → ℂ) {η : ℝ} (hη : 0 ≤ η)
    (hχt : ∀ n, ‖χt n‖ ≤ 1) (hSi : ∀ F : Ω → ℂ, Integrable F μS)
    (hmode : ∀ κ ∈ Fintype.piFinset (fun _ : Fin j => (torusBox K : Finset (Fin (dimP β) → ℤ))),
      rmomLam ℓ κ ≠ 0 →
      ‖∫ n, χt n * e (-(rmomLam ℓ κ) * vS n) ∂μS‖ + ‖∫ x, e (-(rmomLam ℓ κ) * x) ∂μM‖ ≤ η) :
    ‖(∫ n, χt n * ∏ ν, trigEval β K (coef ν) (torPt β (ℓ ν) (vS n)) ∂μS) -
        (∫ n, χt n ∂μS) * ∫ x, ∏ ν, trigEval β K (coef ν) (torPt β (ℓ ν) x) ∂μM‖ ≤
      (∏ ν, ∑ k ∈ (torusBox K : Finset (Fin (dimP β) → ℤ)), ‖coef ν k‖) * η := by
  set S := Fintype.piFinset (fun _ : Fin j => (torusBox K : Finset (Fin (dimP β) → ℤ)))
  set c : (Fin j → Fin (dimP β) → ℤ) → ℂ := fun κ => ∏ ν, coef ν (κ ν) with hc
  have hMi : ∀ κ : Fin j → Fin (dimP β) → ℤ,
      Integrable (fun x => e (-(rmomLam ℓ κ) * x)) μM := fun κ =>
    rmom_integrable_of_continuous μM (by
      have : Continuous fun x : ℝ => -(rmomLam ℓ κ) * x := continuous_const.mul continuous_id
      exact (Real.continuous_fourierChar.comp this).subtype_val) (C := 1)
      (fun x => by rw [norm_e])
  have h1 : (∫ n, χt n * ∏ ν, trigEval β K (coef ν) (torPt β (ℓ ν) (vS n)) ∂μS) =
      ∑ κ ∈ S, c κ * ∫ n, χt n * e (-(rmomLam ℓ κ) * vS n) ∂μS := by
    simp_rw [rmom_trig_prod, Finset.mul_sum]
    rw [integral_finsetSum _ fun κ _ => hSi _]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [← integral_const_mul]
    congr 1; funext n; ring
  have h2 : (∫ x, ∏ ν, trigEval β K (coef ν) (torPt β (ℓ ν) x) ∂μM) =
      ∑ κ ∈ S, c κ * ∫ x, e (-(rmomLam ℓ κ) * x) ∂μM := by
    simp_rw [rmom_trig_prod]
    rw [integral_finsetSum _ fun κ _ => (hMi κ).const_mul _]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [integral_const_mul]
  have hχ1 : ‖∫ n, χt n ∂μS‖ ≤ 1 := by
    have := norm_integral_le_of_norm_le_const (μ := μS) (C := 1)
      (Filter.Eventually.of_forall hχt)
    simpa using this
  rw [h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ κ ∈ S, ‖c κ * (∫ n, χt n * e (-(rmomLam ℓ κ) * vS n) ∂μS) -
      (∫ n, χt n ∂μS) * (c κ * ∫ x, e (-(rmomLam ℓ κ) * x) ∂μM)‖ ≤ ‖c κ‖ * η := by
    intro κ hκ
    have e1 : c κ * (∫ n, χt n * e (-(rmomLam ℓ κ) * vS n) ∂μS) -
        (∫ n, χt n ∂μS) * (c κ * ∫ x, e (-(rmomLam ℓ κ) * x) ∂μM) =
        c κ * ((∫ n, χt n * e (-(rmomLam ℓ κ) * vS n) ∂μS) -
          (∫ n, χt n ∂μS) * ∫ x, e (-(rmomLam ℓ κ) * x) ∂μM) := by ring
    rw [e1, norm_mul]
    by_cases hl : rmomLam ℓ κ = 0
    · have h0 : (∫ n, χt n * e (-(rmomLam ℓ κ) * vS n) ∂μS) -
          (∫ n, χt n ∂μS) * ∫ x, e (-(rmomLam ℓ κ) * x) ∂μM = 0 := by
        simp [hl]
      rw [h0, norm_zero, mul_zero]
      exact mul_nonneg (norm_nonneg _) hη
    · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine (norm_sub_le _ _).trans ?_
      have hb := hmode κ hκ hl
      rw [norm_mul]
      have : ‖∫ n, χt n ∂μS‖ * ‖∫ x, e (-(rmomLam ℓ κ) * x) ∂μM‖ ≤
          ‖∫ x, e (-(rmomLam ℓ κ) * x) ∂μM‖ :=
        mul_le_of_le_one_left (norm_nonneg _) hχ1
      linarith
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.sum_mul]
  refine le_of_eq ?_
  congr 1
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [hc, norm_prod]

theorem rmom_norm_trigProd_le {j : ℕ} (ℓ : Fin j → ℕ) (K : ℕ)
    (coef : Fin j → (Fin (dimP β) → ℤ) → ℂ) {B : ℝ}
    (hψ : ∀ ν q, ‖trigEval β K (coef ν) q‖ ≤ B) (x : ℝ) :
    ‖∏ ν, trigEval β K (coef ν) (torPt β (ℓ ν) x)‖ ≤ B ^ j := by
  rw [norm_prod]
  calc ∏ ν, ‖trigEval β K (coef ν) (torPt β (ℓ ν) x)‖ ≤ ∏ _ν : Fin j, B :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun ν _ => hψ ν _
    _ = B ^ j := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Paper: (cllt:pselected), abstract form. A sample probability measure `μS` with points
`v_n/c = vS(n)`, the model probability measure `μM` on `ℝ`; digits `φS_ν` (sample), `φM_ν`
(model) and the resonance `χ`, all bounded, replaced by the readouts `f_ν(p_{ℓ_ν}(·))` and by
`χ̃` with mean absolute errors `εS`, `εM`, `εχ`; the modes `λ(κ) ≠ 0` cost `η` each. Then
`|E(χ∏φS) − Eχ·E∏φM| ≤ B^j(2εχ + jεS + jεM) + (∏_ν ∑_k |a_ν(k)|)η`. -/
theorem rmom_select_core {Ω : Type} [MeasurableSpace Ω] (μS : Measure Ω)
    [IsProbabilityMeasure μS] (μM : Measure ℝ) [IsProbabilityMeasure μM] {j : ℕ}
    (vS : Ω → ℝ) (φS : Fin j → Ω → ℂ) (φM : Fin j → ℝ → ℂ) (χ χt : Ω → ℂ)
    (ℓ : Fin j → ℕ) (K : ℕ) (coef : Fin j → (Fin (dimP β) → ℤ) → ℂ) {B εS εM εχ η : ℝ}
    (hB : 1 ≤ B) (hη : 0 ≤ η)
    (hφS : ∀ ν n, ‖φS ν n‖ ≤ B) (hφM : ∀ ν x, ‖φM ν x‖ ≤ B)
    (hψ : ∀ ν q, ‖trigEval β K (coef ν) q‖ ≤ B) (hχ : ∀ n, ‖χ n‖ ≤ 1)
    (hχt : ∀ n, ‖χt n‖ ≤ 1)
    (hSi : ∀ F : Ω → ℂ, Integrable F μS) (hSr : ∀ F : Ω → ℝ, Integrable F μS)
    (hMi : Integrable (fun x => ∏ ν, φM ν x) μM)
    (hMd : ∀ ν, Integrable (fun x => ‖φM ν x - trigEval β K (coef ν) (torPt β (ℓ ν) x)‖) μM)
    (hεS : ∀ ν, ∫ n, ‖φS ν n - trigEval β K (coef ν) (torPt β (ℓ ν) (vS n))‖ ∂μS ≤ εS)
    (hεM : ∀ ν, ∫ x, ‖φM ν x - trigEval β K (coef ν) (torPt β (ℓ ν) x)‖ ∂μM ≤ εM)
    (hεχ : ∫ n, ‖χ n - χt n‖ ∂μS ≤ εχ)
    (hmode : ∀ κ ∈ Fintype.piFinset (fun _ : Fin j => (torusBox K : Finset (Fin (dimP β) → ℤ))),
      rmomLam ℓ κ ≠ 0 →
      ‖∫ n, χt n * e (-(rmomLam ℓ κ) * vS n) ∂μS‖ + ‖∫ x, e (-(rmomLam ℓ κ) * x) ∂μM‖ ≤ η) :
    ‖(∫ n, χ n * ∏ ν, φS ν n ∂μS) - (∫ n, χ n ∂μS) * ∫ x, ∏ ν, φM ν x ∂μM‖ ≤
      B ^ j * (2 * εχ + j * εS + j * εM) +
        (∏ ν, ∑ k ∈ (torusBox K : Finset (Fin (dimP β) → ℤ)), ‖coef ν k‖) * η := by
  have hB0 : 0 ≤ B := by linarith
  set ψS : Fin j → Ω → ℂ := fun ν n => trigEval β K (coef ν) (torPt β (ℓ ν) (vS n)) with hψS
  set ψM : Fin j → ℝ → ℂ := fun ν x => trigEval β K (coef ν) (torPt β (ℓ ν) x) with hψM
  set Ψ : ℝ → ℂ := fun x => ∏ ν, ψM ν x with hΨ
  have hΨb : ∀ x, ‖Ψ x‖ ≤ B ^ j := fun x => rmom_norm_trigProd_le ℓ K coef hψ x
  have hΨc : Continuous Ψ :=
    continuous_finsetProd _ fun ν _ => rmom_trig_continuous (ℓ ν) K (coef ν)
  have hΨi : Integrable Ψ μM := rmom_integrable_of_continuous μM hΨc hΨb
  -- replacement on the sample
  set f : Option (Fin j) → Ω → ℂ := fun o n => o.elim (χ n) (fun ν => φS ν n) with hf
  set g : Option (Fin j) → Ω → ℂ := fun o n => o.elim (χt n) (fun ν => ψS ν n) with hg
  have hfp : ∀ n, ∏ o, f o n = χ n * ∏ ν, φS ν n := fun n => by
    rw [Fintype.prod_option]; rfl
  have hgp : ∀ n, ∏ o, g o n = χt n * ∏ ν, ψS ν n := fun n => by
    rw [Fintype.prod_option]; rfl
  have hT1 := rmom_replace μS f g hB0
    (fun o x => by
      cases o with
      | none => exact (hχ x).trans hB
      | some ν => exact hφS ν x)
    (fun o x => by
      cases o with
      | none => exact (hχt x).trans hB
      | some ν => exact hψ ν _)
    (hSi _) (hSi _) (fun o => hSr _)
  simp only [hfp, hgp, Fintype.card_option, Nat.add_sub_cancel, Fintype.sum_option] at hT1
  have hsumS : (∫ n, ‖χ n - χt n‖ ∂μS) + ∑ ν, ∫ n, ‖φS ν n - ψS ν n‖ ∂μS ≤ εχ + j * εS := by
    have : ∑ ν, ∫ n, ‖φS ν n - ψS ν n‖ ∂μS ≤ ∑ _ν : Fin j, εS :=
      Finset.sum_le_sum fun ν _ => hεS ν
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  have hT1' : ‖(∫ n, χ n * ∏ ν, φS ν n ∂μS) - ∫ n, χt n * ∏ ν, ψS ν n ∂μS‖ ≤
      B ^ j * (εχ + j * εS) := by
    refine hT1.trans ?_
    rw [Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left hsumS (pow_nonneg hB0 _)
  -- the modes
  have hT2 := rmom_mode_compare μS μM vS χt ℓ K coef hη hχt hSi hmode
  -- the resonance replacement
  have hχd : ‖(∫ n, χt n ∂μS) - ∫ n, χ n ∂μS‖ ≤ εχ := by
    rw [← integral_sub (hSi _) (hSi _)]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine le_trans (le_of_eq ?_) hεχ
    congr 1; funext n; rw [norm_sub_rev]
  have hΨn : ‖∫ x, Ψ x ∂μM‖ ≤ B ^ j := by
    have := norm_integral_le_of_norm_le_const (μ := μM) (C := B ^ j)
      (Filter.Eventually.of_forall hΨb)
    simpa using this
  have hT3 : ‖((∫ n, χt n ∂μS) - ∫ n, χ n ∂μS) * ∫ x, Ψ x ∂μM‖ ≤ εχ * B ^ j := by
    rw [norm_mul]
    exact mul_le_mul hχd hΨn (norm_nonneg _) ((norm_nonneg _).trans hχd)
  -- replacement on the model
  have hT4 := rmom_replace μM ψM φM hB0 (fun ν x => hψ ν _) hφM hΨi hMi (fun ν => by
    have := hMd ν
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [hψM]
    rw [norm_sub_rev])
  simp only [Fintype.card_fin] at hT4
  have hsumM : ∑ ν, ∫ x, ‖ψM ν x - φM ν x‖ ∂μM ≤ j * εM := by
    have : ∑ ν, ∫ x, ‖ψM ν x - φM ν x‖ ∂μM ≤ ∑ _ν : Fin j, εM :=
      Finset.sum_le_sum fun ν _ => by
        refine le_trans (le_of_eq ?_) (hεM ν)
        congr 1; funext x; rw [norm_sub_rev]
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  have hsumM0 : 0 ≤ ∑ ν, ∫ x, ‖ψM ν x - φM ν x‖ ∂μM :=
    Finset.sum_nonneg fun ν _ => integral_nonneg fun _ => norm_nonneg _
  have hpowle : B ^ (j - 1) ≤ B ^ j := pow_le_pow_right₀ hB (Nat.sub_le j 1)
  have hT4' : ‖(∫ x, Ψ x ∂μM) - ∫ x, ∏ ν, φM ν x ∂μM‖ ≤ B ^ j * (j * εM) :=
    hT4.trans (mul_le_mul hpowle hsumM hsumM0 (pow_nonneg hB0 _))
  have hχ1 : ‖∫ n, χ n ∂μS‖ ≤ 1 := by
    have := norm_integral_le_of_norm_le_const (μ := μS) (C := 1)
      (Filter.Eventually.of_forall hχ)
    simpa using this
  have hT4'' : ‖(∫ n, χ n ∂μS) * ((∫ x, Ψ x ∂μM) - ∫ x, ∏ ν, φM ν x ∂μM)‖ ≤
      B ^ j * (j * εM) := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hχ1).trans hT4'
  -- assemble
  have hsplit : (∫ n, χ n * ∏ ν, φS ν n ∂μS) - (∫ n, χ n ∂μS) * ∫ x, ∏ ν, φM ν x ∂μM =
      ((∫ n, χ n * ∏ ν, φS ν n ∂μS) - ∫ n, χt n * ∏ ν, ψS ν n ∂μS) +
      ((∫ n, χt n * ∏ ν, ψS ν n ∂μS) - (∫ n, χt n ∂μS) * ∫ x, Ψ x ∂μM) +
      ((∫ n, χt n ∂μS) - ∫ n, χ n ∂μS) * ∫ x, Ψ x ∂μM +
      (∫ n, χ n ∂μS) * ((∫ x, Ψ x ∂μM) - ∫ x, ∏ ν, φM ν x ∂μM) := by ring
  rw [hsplit]
  refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)).trans ?_
  have hT2' : ‖(∫ n, χt n * ∏ ν, ψS ν n ∂μS) - (∫ n, χt n ∂μS) * ∫ x, Ψ x ∂μM‖ ≤
      (∏ ν, ∑ k ∈ (torusBox K : Finset (Fin (dimP β) → ℤ)), ‖coef ν k‖) * η := hT2
  nlinarith [hT1', hT2', hT3, hT4'']

end GelfondSarnak.LocalLaws
