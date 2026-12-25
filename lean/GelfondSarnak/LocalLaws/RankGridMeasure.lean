import GelfondSarnak.LocalLaws.RankGridCells
import GelfondSarnak.LocalLaws.RankGridDyadic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The three measures of the inner comparison on the torus

Paper, `appendices/pisot-laws.tex`, Section `cllt:pisot-inner`, paragraph "Grids and
products": "Apply (cllt:readout-error) […] in all three measures". The three measures on
`V = 𝕋^d` are the push-forwards of the two samples (`rgPtMeasure`, weights `h(n)/B(X)` at the
points `p_ℓ(v_n/c)`) and of the model `U` uniform on `[0, β^h)` (`rgModelMeasure`).

* `rgrid_mFourier_torPt`: `e(k·p_ℓ(x)) = e(−ξ(k)β^{−ℓ}x)`;
* `rgrid_model_fourier`: the Fourier coefficients of the model measure are
  `≤ β^{−h}/(π|ξ(k)|β^{−ℓ})` ("the model coefficient has the same bound by direct
  integration");
* `rgrid_sample_fourier`: the Fourier coefficients of the sample measures are the normalized
  exponential sums `E_X e(Q(n))` of the phase `Q = −ξ(k)β^{−ℓ}(P + b)/c`;
* `rgrid_mean_core`: Lemma `a:readout-smoothing` for a grid reading `G` and the failed-cell
  indicator `G_bad` in one measure: `∫|G_bad| dν + ∫|G − G_K| dν ≤ 2C(B K^{−1/8} + K^d η) +
  vol(G_bad = 1)`.

Copied (with new names), `LocalLaws/OstReadout.lean`: `rgPtMeasure`
(`ostPtMeasure`), `rgrid_integral_pt` (`ost_integral_pt`), `rgrid_pt_univ` (`ost_pt_univ`);
from `AutomaticOrbits/HighCount.lean`: `rgrid_intEval_cast` (`HighCount.intEval_cast_real`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open MeasureTheory UnitAddTorus GelfondSarnak.PisotNumeration GelfondSarnak.Pisot Polynomial

attribute [local instance] isProbabilityMeasure_volume_circle isProbabilityMeasure_volume_torus

/-! ### Finite weighted point masses (copied from `LocalLaws/OstReadout.lean`) -/

/-- The measure `∑_{n ∈ S} w(n) δ_{Y(n)}` (copy of `ostPtMeasure`). -/
def rgPtMeasure {Ω : Type} [MeasurableSpace Ω] (S : Finset ℕ) (wt : ℕ → ℝ) (Y : ℕ → Ω) :
    Measure Ω :=
  ∑ n ∈ S, ENNReal.ofReal (wt n) • Measure.dirac (Y n)

theorem rgrid_integral_pt {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (S : Finset ℕ) {wt : ℕ → ℝ} (hwt : ∀ n ∈ S, 0 ≤ wt n) (Y : ℕ → Ω) (g : Ω → E) :
    ∫ x, g x ∂(rgPtMeasure S wt Y) = ∑ n ∈ S, wt n • g (Y n) := by
  unfold rgPtMeasure
  rw [integral_finsetSum_measure (fun n _ => Integrable.smul_measure
    (integrable_dirac enorm_lt_top) ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hwt n hn)]

theorem rgrid_pt_univ {Ω : Type} [MeasurableSpace Ω] (S : Finset ℕ) {wt : ℕ → ℝ}
    (hwt : ∀ n ∈ S, 0 ≤ wt n) (Y : ℕ → Ω) :
    rgPtMeasure S wt Y Set.univ = ENNReal.ofReal (∑ n ∈ S, wt n) := by
  unfold rgPtMeasure
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [ENNReal.ofReal_sum_of_nonneg hwt]

/-! ### Characters at the torus points -/

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- `e(k·p_ℓ(x)) = e(−ξ(k)β^{−ℓ}x)`. -/
theorem rgrid_mFourier_torPt (k : Fin (dimP β) → ℤ) (ℓ : ℕ) (x : ℝ) :
    mFourier k (torPt β ℓ x) = e (-(modeFreq β k / β ^ ℓ) * x) := by
  unfold torPt
  rw [ctorTor_mFourier_proj, e_eq_exp]
  congr 1
  have hsum : (∑ p, (k p : ℝ) * physPoint β (-(x / β ^ ℓ)) p) =
      -(modeFreq β k / β ^ ℓ) * x := by
    simp only [physPoint, modeFreq]
    rw [Finset.sum_div, ← Finset.sum_neg_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  rw [hsum]
  push_cast
  ring

theorem rgrid_torPt_continuous (ℓ : ℕ) : Continuous (torPt β ℓ) := by
  have : torPt β ℓ = fun x => ctorProj (fun p => -(x / β ^ ℓ) * eta β p) := rfl
  rw [this]
  exact ctorProj_continuous.comp (continuous_pi fun p =>
    ((continuous_id.div_const _).neg).mul continuous_const)

/-! ### The model measure -/

/-- The law of `p_ℓ(U)`, `U` uniform on `[0, β^h)`. -/
def rgModelMeasure (β : ℝ) [Fact (IsIntegral ℤ β)] (ℓ h : ℕ) : Measure (CTorV β) :=
  ENNReal.ofReal ((β ^ h)⁻¹) • (volume.restrict (Set.Ico 0 (β ^ h))).map (torPt β ℓ)

theorem rgrid_model_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hβ0 : 0 < β) (ℓ h : ℕ) {χ : CTorV β → E} (hχ : StronglyMeasurable χ) :
    ∫ q, χ q ∂(rgModelMeasure β ℓ h) =
      (β ^ h)⁻¹ • ∫ x in Set.Ico 0 (β ^ h), χ (torPt β ℓ x) := by
  unfold rgModelMeasure
  rw [integral_smul_measure, integral_map (rgrid_torPt_continuous ℓ).aemeasurable
    hχ.aestronglyMeasurable, ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_pos hβ0 h).le)]

theorem rgrid_model_univ (hβ0 : 0 < β) (ℓ h : ℕ) : rgModelMeasure β ℓ h Set.univ = 1 := by
  unfold rgModelMeasure
  rw [Measure.smul_apply, Measure.map_apply (rgrid_torPt_continuous ℓ).measurable
    MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Ico, sub_zero, smul_eq_mul, ← ENNReal.ofReal_mul
    (inv_nonneg.mpr (pow_pos hβ0 h).le), inv_mul_cancel₀ (pow_pos hβ0 h).ne', ENNReal.ofReal_one]

/-- `‖∫₀^T e(−ax) dx‖ ≤ 1/(π|a|)` for `a ≠ 0`. -/
theorem rgrid_integral_e_le {a : ℝ} (ha : a ≠ 0) {T : ℝ} (hT : 0 ≤ T) :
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

/-- The Fourier coefficients of the model measure. -/
theorem rgrid_model_fourier (hβ0 : 0 < β) (ℓ h : ℕ) (k : Fin (dimP β) → ℤ)
    (hk : modeFreq β k ≠ 0) :
    ‖∫ q, mFourier k q ∂(rgModelMeasure β ℓ h)‖ ≤
      (β ^ h)⁻¹ * (1 / (Real.pi * |modeFreq β k / β ^ ℓ|)) := by
  rw [rgrid_model_integral hβ0 ℓ h (mFourier k).continuous.stronglyMeasurable]
  simp_rw [rgrid_mFourier_torPt]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos hβ0 h))]
  exact mul_le_mul_of_nonneg_left (rgrid_integral_e_le
    (div_ne_zero hk (pow_pos hβ0 ℓ).ne') (pow_pos hβ0 h).le) (inv_pos.mpr (pow_pos hβ0 h)).le

/-! ### The sample measures -/

/-- Copy of `HighCount.intEval_cast_real` (`AutomaticOrbits/HighCount.lean`). -/
theorem rgrid_intEval_cast {P : Polynomial ℚ} (hP : IntegerValued P) (n : ℕ) :
    ((intEval P n : ℤ) : ℝ) = (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) := by
  obtain ⟨m, hm⟩ := hP n
  have h1 : intEval P n = m := by unfold intEval; rw [hm, Int.floor_intCast]
  rw [h1, Polynomial.eval_natCast_map, hm]
  simp

/-- The phase polynomial `Q = −ξ(k)β^{−ℓ}(P + b)/c` of the sample Fourier coefficients. -/
def rgPhase (a : ℝ) (P : Polynomial ℚ) (b : ℝ) (c : ℝ) : Polynomial ℝ :=
  Polynomial.C (-(a / c)) * (P.map (algebraMap ℚ ℝ) + Polynomial.C b)

theorem rgPhase_natDegree (a : ℝ) (P : Polynomial ℚ) (b c : ℝ) :
    (rgPhase a P b c).natDegree ≤ P.natDegree := by
  unfold rgPhase
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine Polynomial.natDegree_add_le_of_degree_le Polynomial.natDegree_map_le ?_
  rw [Polynomial.natDegree_C]; exact Nat.zero_le _

theorem rgPhase_coeff (a : ℝ) (P : Polynomial ℚ) (hP : 1 ≤ P.natDegree) (b c : ℝ) :
    (rgPhase a P b c).coeff P.natDegree = -(a / c) * (P.leadingCoeff : ℝ) := by
  unfold rgPhase
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_map, Polynomial.coeff_C,
    if_neg (by omega), add_zero, Polynomial.coeff_natDegree]
  rfl

/-- The sample Fourier coefficients are the normalized exponential sums of the phase. -/
theorem rgrid_sample_fourier (ps : Bool) (X : ℝ) {P : Polynomial ℚ} (hP : IntegerValued P)
    (b : ℕ) (c : ℝ) (ℓ : ℕ) (k : Fin (dimP β) → ℤ) :
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ((Targets.mainSamplingWeight ps).value n /
        (Targets.mainBaseline ⌊X⌋₊ ps : ℝ)) •
        mFourier k (torPt β ℓ (((intEval P n + b : ℤ) : ℝ) / c)) =
      plawExpect ps X (fun n => e ((rgPhase (modeFreq β k / β ^ ℓ) P b c).eval (n : ℝ))) := by
  unfold plawExpect
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [rgrid_mFourier_torPt, Complex.real_smul]
  have hQ : (rgPhase (modeFreq β k / β ^ ℓ) P b c).eval (n : ℝ) =
      -(modeFreq β k / β ^ ℓ) * (((intEval P n + b : ℤ) : ℝ) / c) := by
    unfold rgPhase
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_C]
    push_cast
    rw [rgrid_intEval_cast hP n]
    ring
  simp only [hQ]
  push_cast
  ring

/-! ### Lemma `a:readout-smoothing` for a grid reading and its failed-cell indicator -/

theorem rgrid_gridFn_01 {ι : Type} {N : ℕ} {Fb : (ι → Fin N) → ℂ}
    (hFb : ∀ g, Fb g = 0 ∨ Fb g = 1) (x : UnitAddTorus ι) :
    rgGridFn N Fb x = 0 ∨ rgGridFn N Fb x = 1 := by
  unfold rgGridFn rgGridG
  split_ifs
  · exact hFb _
  · left; rfl

theorem rgrid_gridFn_ofReal {ι : Type} {N : ℕ} {Fb : (ι → Fin N) → ℂ}
    (hFb : ∀ g, Fb g = 0 ∨ Fb g = 1) (x : UnitAddTorus ι) :
    rgGridFn N Fb x = ((‖rgGridFn N Fb x‖ : ℝ) : ℂ) := by
  rcases rgrid_gridFn_01 hFb x with h | h <;> rw [h] <;> simp

/-- Paper: (cllt:readout-error) for one grid reading `G` and the failed-cell indicator
`G_bad` in one measure `ν` of mass `≤ 1` with Fourier coefficients `≤ η` on `0 < ‖k‖ ≤ K`. -/
theorem rgrid_mean_core (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 0 < N → ∀ (F Fb : (ι → Fin N) → ℂ), (∀ g, ‖F g‖ ≤ 1) →
      (∀ g, Fb g = 0 ∨ Fb g = 1) →
      ∀ (ν : Measure (UnitAddTorus ι)) (K : ℕ) (η : ℝ), ν Set.univ ≤ 1 → 2 ≤ K →
      (∀ k : ι → ℤ, k ≠ 0 → (∀ i, |k i| ≤ (K : ℤ)) →
        ‖∫ x, mFourier k x ∂ν‖ ≤ η) →
      (∫ x, ‖rgGridFn N Fb x‖ ∂ν) +
          (∫ x, ‖rgGridFn N F x - fejerSmooth K (rgGridFn N F) x‖ ∂ν) ≤
        2 * (C * (2 * Fintype.card ι * N * (K : ℝ) ^ (-(1 / 8 : ℝ)) +
            (K : ℝ) ^ Fintype.card ι * η)) +
          (volume {x : UnitAddTorus ι | rgGridFn N Fb x = 1}).toReal := by
  obtain ⟨C, hC, hsm⟩ := rgrid_grid_smoothing ι
  refine ⟨C, hC, fun N hN F Fb hF hFb ν K η hν hK hfour => ?_⟩
  have hFb1 : ∀ g, ‖Fb g‖ ≤ 1 := fun g => by rcases hFb g with h | h <;> simp [h]
  obtain ⟨h1, -⟩ := hsm N hN F hF ν K η hν hK hfour
  obtain ⟨h2, -⟩ := hsm N hN Fb hFb1 ν K η hν hK hfour
  set E := C * (2 * Fintype.card ι * N * (K : ℝ) ^ (-(1 / 8 : ℝ)) +
    (K : ℝ) ^ Fintype.card ι * η)
  set Gb := rgGridFn N Fb with hGbdef
  set m := (ν Set.univ).toReal with hm
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hm1 : m ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])
  have hn1 : 0 ≤ ‖(∫ x, rgGridFn N F x ∂ν) - (m : ℂ) * ∫ x, rgGridFn N F x‖ := norm_nonneg _
  have hn2 : 0 ≤ ∫ x, ‖Gb x - fejerSmooth K Gb x‖ ∂ν := integral_nonneg fun _ => norm_nonneg _
  have hGb : ∀ μ : Measure (UnitAddTorus ι), ∫ x, Gb x ∂μ = ((∫ x, ‖Gb x‖ ∂μ : ℝ) : ℂ) := by
    intro μ
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => rgrid_gridFn_ofReal hFb x)
  have hνb : ∫ x, ‖Gb x‖ ∂ν = ‖∫ x, Gb x ∂ν‖ := by
    rw [hGb ν, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have hvb : ‖∫ x, Gb x‖ = (volume {x : UnitAddTorus ι | Gb x = 1}).toReal := by
    rw [hGb volume, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hS : MeasurableSet {x : UnitAddTorus ι | Gb x = 1} :=
      (rgGridFn_measurable N Fb) (measurableSet_singleton 1)
    have hind : (fun x => ‖Gb x‖) = Set.indicator {x | Gb x = 1} 1 := by
      funext x
      rcases rgrid_gridFn_01 hFb x with h | h <;> rw [← hGbdef] at h
      · have : x ∉ {x : UnitAddTorus ι | Gb x = 1} := by
          simp only [Set.mem_ofPred_eq]; rw [h]; exact zero_ne_one
        rw [Set.indicator_of_notMem this, h, norm_zero]
      · have : x ∈ {x : UnitAddTorus ι | Gb x = 1} := h
        rw [Set.indicator_of_mem this, h, norm_one, Pi.one_apply]
    rw [hind, integral_indicator_one hS, measureReal_def]
  have hb : ∫ x, ‖Gb x‖ ∂ν ≤ E + (volume {x : UnitAddTorus ι | Gb x = 1}).toReal := by
    rw [hνb, ← hvb]
    have h3 : ‖∫ x, Gb x ∂ν‖ ≤ ‖(∫ x, Gb x ∂ν) - (m : ℂ) * ∫ x, Gb x‖ +
        ‖(m : ℂ) * ∫ x, Gb x‖ := by
      have := norm_add_le ((∫ x, Gb x ∂ν) - (m : ℂ) * ∫ x, Gb x) ((m : ℂ) * ∫ x, Gb x)
      rwa [sub_add_cancel] at this
    have h4 : ‖(m : ℂ) * ∫ x, Gb x‖ ≤ ‖∫ x, Gb x‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm0]
      exact mul_le_of_le_one_left (norm_nonneg _) hm1
    linarith
  linarith

end GelfondSarnak.LocalLaws
