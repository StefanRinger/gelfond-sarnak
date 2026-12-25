import GelfondSarnak.LocalLaws.BergmanStatements
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# The analytic Perron root of the cubic (Section `cllt:bgmodel`)

Paper, `pisot-laws.tex`, Section `cllt:bgmodel`: "Let `λ = φ²` be the Perron eigenvalue. For
the analytic root `λ(z)` through `λ` of `f(x, exp z) = 0`, define `μ_* = ½(log λ)'(0) = 1 − √5/5`,
`v_* = ½(log λ)''(0) = 1/2 − 7√5/50`."

* Existence: `f(φ², 1) = 0` and `∂ₓf(φ², 1) = φ + 2 ≠ 0`, so the implicit function theorem
  (`ContDiffAt.implicitFunction`, Mathlib) gives a `C²` branch on an interval around `0`.
* Derivatives: for every `C²` branch, differentiating `f(Λ(z), e^z) = 0` once and twice at `0`
  gives `Λ'(0) = 8/5 + 4φ/5` and `Λ''(0) = 98/25 + 4φ/25`, hence
  `(log Λ)'(0) = 2μ_*` and `(log Λ)''(0) = 2v_*`.

Main result: `bgModelRoot_holds : BgModelRootStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Real Filter Topology

/-! ## Algebra in `ℚ(φ)` -/

theorem bgR_sqrt5 : √5 = 2 * goldenRatio - 1 := by unfold goldenRatio; ring

theorem bgR_root : bgCubicR (goldenRatio ^ 2) 1 = 0 := by
  unfold bgCubicR
  linear_combination ((1 : ℝ) - goldenRatio - 2 * goldenRatio ^ 2 + goldenRatio ^ 3 +
    goldenRatio ^ 4) * goldenRatio_sq

theorem bgR_der : 3 * (goldenRatio ^ 2) ^ 2 - 8 * goldenRatio ^ 2 + 4 = goldenRatio + 2 := by
  linear_combination ((-2 : ℝ) + 3 * goldenRatio + 3 * goldenRatio ^ 2) * goldenRatio_sq

theorem bgR_der_ne : goldenRatio + 2 ≠ 0 := by
  have := goldenRatio_pos; positivity

/-! ## Existence of the branch -/

/-- `f(x, e^z)` as a function of `(z, x)`. -/
def bgRootF (p : ℝ × ℝ) : ℝ := bgCubicR p.2 (Real.exp p.1)

theorem bgRootF_contDiff : ContDiff ℝ 2 bgRootF := by
  unfold bgRootF bgCubicR
  fun_prop

theorem bgRootF_partial (x : ℝ) :
    HasDerivAt (fun y => bgRootF (0, y)) (3 * x ^ 2 - 8 * x + 4) x := by
  have hf : (fun y => bgRootF (0, y)) = fun y => y ^ 3 - 4 * y ^ 2 + 4 * y - 1 := by
    funext y; simp only [bgRootF, bgCubicR, Real.exp_zero]; ring
  rw [hf]
  have := ((((hasDerivAt_pow 3 x).sub ((hasDerivAt_pow 2 x).const_mul 4)).add
    ((hasDerivAt_id x).const_mul 4)).sub_const 1)
  convert this using 1
  simp; ring

theorem bgRoot_exists : ∃ ε : ℝ, 0 < ε ∧ ∃ Λ : ℝ → ℝ, Λ 0 = goldenRatio ^ 2 ∧
    ContDiffOn ℝ 2 Λ (Set.Ioo (-ε) ε) ∧
    ∀ z ∈ Set.Ioo (-ε) ε, bgCubicR (Λ z) (Real.exp z) = 0 := by
  set u : ℝ × ℝ := (0, goldenRatio ^ 2) with hu
  have cdf : ContDiffAt ℝ 2 bgRootF u := bgRootF_contDiff.contDiffAt
  have pn : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hdiff : DifferentiableAt ℝ bgRootF u :=
    bgRootF_contDiff.differentiable (by norm_num) u
  have hL : HasFDerivAt (fun y => bgRootF (u.1, y))
      ((fderiv ℝ bgRootF u).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) u.2 :=
    hdiff.hasFDerivAt.comp u.2 (hasFDerivAt_prodMk_right u.1 u.2)
  have hD := (bgRootF_partial (goldenRatio ^ 2)).hasFDerivAt
  rw [bgR_der] at hD
  have heq := hL.unique hD
  have if₂ : ((fderiv ℝ bgRootF u).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)).IsInvertible := by
    rw [heq]
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ bgR_der_ne), ?_⟩
    ext
    simp
  set Λ := cdf.implicitFunction pn if₂ with hΛ
  have h0 : Λ 0 = goldenRatio ^ 2 := cdf.implicitFunction_apply_self pn if₂
  have hev := cdf.eventually_apply_implicitFunction pn if₂
  have hfu : bgRootF u = 0 := by simp only [hu, bgRootF, Real.exp_zero]; exact bgR_root
  rw [hfu] at hev
  obtain ⟨s, hs, hcs⟩ := (cdf.contDiffAt_implicitFunction pn if₂).contDiffOn (m := 2) le_rfl
    (by simp)
  obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.mem_nhds_iff.1 hs
  obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.mem_nhds_iff.1 hev
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, Λ, h0, ?_, ?_⟩
  · refine hcs.mono fun z hz => hb₁ ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    obtain ⟨h1, h2⟩ := hz
    constructor <;> linarith [min_le_left ε₁ ε₂]
  · intro z hz
    have : z ∈ Metric.ball (0 : ℝ) ε₂ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      obtain ⟨h1, h2⟩ := hz
      constructor <;> linarith [min_le_right ε₁ ε₂]
    exact hb₂ this

/-! ## The derivatives of every branch -/

/-- The first derivative of `z ↦ f(Λ z, e^z)`. -/
def bgG1 (L L1 : ℝ → ℝ) (z : ℝ) : ℝ :=
  3 * L z ^ 2 * L1 z - 2 * (1 + Real.exp z) * Real.exp z * L z ^ 2 -
    2 * (1 + Real.exp z) ^ 2 * L z * L1 z + 2 * (3 * Real.exp z ^ 3 + Real.exp z) * L z +
    2 * (Real.exp z ^ 3 + Real.exp z) * L1 z - 4 * Real.exp z ^ 4

theorem bgG_hasDeriv (L : ℝ → ℝ) (L1 : ℝ) (z : ℝ) (hL : HasDerivAt L L1 z) :
    HasDerivAt (fun w => bgCubicR (L w) (Real.exp w)) (bgG1 L (fun _ => L1) z) z := by
  have hE := Real.hasDerivAt_exp z
  have := (((hL.pow 3).sub (((hE.const_add 1).pow 2).mul (hL.pow 2))).add
    ((((hE.pow 3).add hE).const_mul 2).mul hL)).sub (hE.pow 4)
  unfold bgCubicR
  convert this using 1
  unfold bgG1
  simp only [Pi.pow_apply, Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
  push_cast
  ring

theorem bgG1_hasDeriv (L L1 : ℝ → ℝ) (a b c : ℝ) (hL : HasDerivAt L b 0) (hL1 : HasDerivAt L1 c 0)
    (ha : L 0 = a) (hb : L1 0 = b) :
    HasDerivAt (bgG1 L L1)
      (c * (3 * a ^ 2 - 8 * a + 4) + 6 * a * b ^ 2 - 8 * b ^ 2 - 16 * a * b + 16 * b -
        6 * a ^ 2 + 20 * a - 16) 0 := by
  have hE := Real.hasDerivAt_exp 0
  have := (((((((hL.pow 2).const_mul 3).mul hL1).sub
    ((((hE.const_add 1).const_mul 2).mul hE).mul (hL.pow 2))).sub
    ((((hE.const_add 1).pow 2).const_mul 2).mul hL |>.mul hL1)).add
    ((((hE.pow 3).const_mul 3).add hE).const_mul 2 |>.mul hL)).add
    ((((hE.pow 3).add hE).const_mul 2).mul hL1)).sub ((hE.pow 4).const_mul 4)
  have hf : bgG1 L L1 = fun z => 3 * L z ^ 2 * L1 z - 2 * (1 + Real.exp z) * Real.exp z * L z ^ 2 -
      2 * (1 + Real.exp z) ^ 2 * L z * L1 z + 2 * (3 * Real.exp z ^ 3 + Real.exp z) * L z +
      2 * (Real.exp z ^ 3 + Real.exp z) * L1 z - 4 * Real.exp z ^ 4 := rfl
  rw [hf]
  convert this using 1
  simp only [Pi.pow_apply, Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
  rw [ha, hb, Real.exp_zero]
  push_cast
  ring

theorem bgRoot_derivs (ε : ℝ) (hε : 0 < ε) (Λ : ℝ → ℝ) (h0 : Λ 0 = goldenRatio ^ 2)
    (hcd : ContDiffOn ℝ 2 Λ (Set.Ioo (-ε) ε))
    (hroot : ∀ z ∈ Set.Ioo (-ε) ε, bgCubicR (Λ z) (Real.exp z) = 0) :
    deriv (fun z => Real.log (Λ z)) 0 = 2 * bgMu ∧
      deriv (deriv fun z => Real.log (Λ z)) 0 = 2 * bgVar := by
  set I := Set.Ioo (-ε) ε with hI
  have hIo : IsOpen I := isOpen_Ioo
  have h0I : (0 : ℝ) ∈ I := ⟨by linarith, hε⟩
  have hInhds : ∀ z ∈ I, I ∈ 𝓝 z := fun z hz => hIo.mem_nhds hz
  have hd1 : DifferentiableOn ℝ Λ I := hcd.differentiableOn (by norm_num)
  have hcd1 : ContDiffOn ℝ 1 (deriv Λ) I := hcd.deriv_of_isOpen hIo (by norm_num)
  have hd2 : DifferentiableOn ℝ (deriv Λ) I := hcd1.differentiableOn one_ne_zero
  have hΛd : ∀ z ∈ I, HasDerivAt Λ (deriv Λ z) z := fun z hz =>
    ((hd1 z hz).differentiableAt (hInhds z hz)).hasDerivAt
  have hΛ1d : HasDerivAt (deriv Λ) (deriv (deriv Λ) 0) 0 :=
    ((hd2 0 h0I).differentiableAt (hInhds 0 h0I)).hasDerivAt
  -- first derivative identity on `I`
  have hg1 : ∀ z ∈ I, bgG1 Λ (deriv Λ) z = 0 := by
    intro z hz
    have h1 := bgG_hasDeriv Λ (deriv Λ z) z (hΛd z hz)
    have hconst : (fun w => bgCubicR (Λ w) (Real.exp w)) =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (hInhds z hz) fun w hw => hroot w hw
    have h2 := (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq hconst
    exact h1.unique h2
  -- the value of `Λ'(0)`
  have e1 : deriv Λ 0 * (3 * Λ 0 ^ 2 - 8 * Λ 0 + 4) - 4 * Λ 0 ^ 2 + 8 * Λ 0 - 4 = 0 := by
    have := hg1 0 h0I
    unfold bgG1 at this
    rw [Real.exp_zero] at this
    linear_combination this
  rw [h0] at e1
  have hbv : deriv Λ 0 = 8 / 5 + 4 / 5 * goldenRatio := by
    have : (goldenRatio + 2) * (deriv Λ 0 - (8 / 5 + 4 / 5 * goldenRatio)) = 0 := by
      linear_combination e1 + ((-4 / 5 : ℝ) + 2 * deriv Λ 0 + 4 * goldenRatio -
        3 * goldenRatio * deriv Λ 0 + 4 * goldenRatio ^ 2 - 3 * goldenRatio ^ 2 * deriv Λ 0) *
        goldenRatio_sq
    have := (mul_eq_zero.1 this).resolve_left bgR_der_ne
    linarith
  -- the value of `Λ''(0)`
  have e2 : deriv (deriv Λ) 0 * (3 * Λ 0 ^ 2 - 8 * Λ 0 + 4) + 6 * Λ 0 * deriv Λ 0 ^ 2 -
      8 * deriv Λ 0 ^ 2 - 16 * Λ 0 * deriv Λ 0 + 16 * deriv Λ 0 - 6 * Λ 0 ^ 2 + 20 * Λ 0 -
      16 = 0 := by
    have hD := bgG1_hasDeriv Λ (deriv Λ) (Λ 0) (deriv Λ 0) (deriv (deriv Λ) 0) (hΛd 0 h0I) hΛ1d
      rfl rfl
    have hconst : bgG1 Λ (deriv Λ) =ᶠ[𝓝 0] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (hInhds 0 h0I) fun w hw => hg1 w hw
    exact hD.unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq hconst)
  rw [h0, hbv] at e2
  have hcv : deriv (deriv Λ) 0 = 98 / 25 + 4 / 25 * goldenRatio := by
    have : (goldenRatio + 2) * (deriv (deriv Λ) 0 - (98 / 25 + 4 / 25 * goldenRatio)) = 0 := by
      linear_combination e2 + ((-76 / 25 : ℝ) + 2 * deriv (deriv Λ) 0 - 2 / 5 * goldenRatio -
        3 * goldenRatio * deriv (deriv Λ) 0 + 54 / 25 * goldenRatio ^ 2 -
        3 * goldenRatio ^ 2 * deriv (deriv Λ) 0) * goldenRatio_sq
    have := (mul_eq_zero.1 this).resolve_left bgR_der_ne
    linarith
  -- the logarithmic derivatives
  have hφ2 : 0 < goldenRatio ^ 2 := by have := goldenRatio_pos; positivity
  have ha0 : Λ 0 ≠ 0 := by rw [h0]; exact hφ2.ne'
  have hpos : ∀ᶠ z in 𝓝 (0 : ℝ), Λ z ≠ 0 :=
    (hΛd 0 h0I).continuousAt.eventually_ne ha0
  have hlogd : (deriv fun z => Real.log (Λ z)) =ᶠ[𝓝 (0 : ℝ)] fun z => deriv Λ z / Λ z := by
    filter_upwards [hpos, hInhds 0 h0I] with z hz hzI
    exact ((hΛd z hzI).log hz).deriv
  constructor
  · rw [((hΛd 0 h0I).log ha0).deriv, hbv, h0, bgMu, bgR_sqrt5, div_eq_iff hφ2.ne']
    linear_combination ((-8 / 5 : ℝ) + 4 / 5 * goldenRatio) * goldenRatio_sq
  · rw [hlogd.deriv_eq]
    have hq : HasDerivAt (fun z => deriv Λ z / Λ z)
        ((deriv (deriv Λ) 0 * Λ 0 - deriv Λ 0 * deriv Λ 0) / Λ 0 ^ 2) 0 :=
      hΛ1d.div (hΛd 0 h0I) ha0
    rw [hq.deriv, hbv, hcv, h0, bgVar, bgR_sqrt5, div_eq_iff (by positivity)]
    linear_combination ((64 / 25 : ℝ) - 18 / 25 * goldenRatio ^ 2 + 14 / 25 * goldenRatio ^ 3) *
      goldenRatio_sq

/-! ## The statement -/

/-- Paper: `cllt:bgmodel`, the analytic Perron root `λ(z)` of `f(x, e^z) = 0` through `φ²`,
with `½(log λ)'(0) = μ_*` and `½(log λ)''(0) = v_*`. -/
theorem bgModelRoot_holds : BgModelRootStatement :=
  ⟨bgRoot_exists, fun ε hε Λ h0 hcd hroot => bgRoot_derivs ε hε Λ h0 hcd hroot⟩

end GelfondSarnak.LocalLaws
