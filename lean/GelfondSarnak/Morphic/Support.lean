import GelfondSarnak.Morphic.Invariance
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Supports of joint limits and the weight coordinate in `L²`

Elementary measure theory for the joint limits of `d:transfer-section`:
real-valued test functions, closed sets containing all sample points carry the
limit, the weight marginal is carried by the ball `{y : ∀ k, |y_k| ≤ C}`, the
coordinate `B(y) = y_0` is in `L²`, and autocorrelations of `B` are integrals
of `conj(y_0) y_n`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace BoundedContinuousFunction NNReal
  ENNReal

variable {P : MorphicPresentation}

/-- A real test function viewed as a complex one. -/
def bcfOfReal {α : Type*} [TopologicalSpace α] (f : α →ᵇ ℝ) : α →ᵇ ℂ :=
  f.comp ((↑) : ℝ → ℂ) Complex.isometry_ofReal.lipschitz

@[simp] theorem bcfOfReal_apply {α : Type*} [TopologicalSpace α] (f : α →ᵇ ℝ) (x : α) :
    bcfOfReal f x = (f x : ℂ) := rfl

/-- Joint limits tested with real functions. -/
theorem IsJointLimit.tendsto_average_ofReal {d : EmpiricalData P} {ξ : Measure P.JointPoint}
    (h : IsJointLimit d ξ) (f : P.JointPoint →ᵇ ℝ) :
    Tendsto (fun j => d.average (fun z => (f z : ℂ)) j) atTop (𝓝 ((∫ z, f z ∂ξ : ℝ) : ℂ)) := by
  have h' := h.2 (bcfOfReal f)
  have hint : ∫ z, bcfOfReal f z ∂ξ = ((∫ z, f z ∂ξ : ℝ) : ℂ) := integral_ofReal
  rw [hint] at h'
  exact h'

/-- A closed set containing all sample points of the windows carries the limit. -/
theorem IsJointLimit.measure_closed_eq_one {d : EmpiricalData P} {ξ : Measure P.JointPoint}
    (h : IsJointLimit d ξ) {F : Set P.JointPoint} (hF : IsClosed F)
    (hmem : ∀ j n, n ∈ d.window j → d.sample j n ∈ F)
    (hne : ∀ᶠ j in atTop, (d.window j).Nonempty) : ξ F = 1 := by
  haveI := h.1
  have hlim := HasOuterApproxClosed.tendsto_lintegral_apprSeq hF ξ
  have hone : ∀ m : ℕ, ∫⁻ x, (hF.apprSeq m x : ℝ≥0∞) ∂ξ = 1 := by
    intro m
    set f := hF.apprSeq m
    set g : P.JointPoint →ᵇ ℝ :=
      ⟨⟨fun x => (f x : ℝ), Continuous.comp' NNReal.continuous_coe f.continuous⟩,
        f.map_bounded'⟩ with hg
    have hgi : Integrable (fun x => (f x : ℝ)) ξ := g.integrable ξ
    rw [lintegral_coe_eq_integral _ hgi]
    have hav := h.tendsto_average_ofReal g
    have hconst : ∀ᶠ j in atTop, d.average (fun z => (g z : ℂ)) j = 1 := by
      filter_upwards [hne] with j hj
      have hsum : ∑ n ∈ d.window j, ((g (d.sample j n) : ℝ) : ℂ) = (d.window j).card := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        show (((f (d.sample j n) : ℝ≥0) : ℝ) : ℂ) = ((1 : ℕ) : ℂ)
        rw [HasOuterApproxClosed.apprSeq_apply_eq_one hF m (hmem j n hn)]
        simp
      rw [EmpiricalData.average_eq, hsum, inv_mul_cancel₀]
      exact_mod_cast hj.card_pos.ne'
    have hlim1 := tendsto_nhds_unique hav (tendsto_const_nhds.congr' (hconst.mono fun j hj =>
      hj.symm))
    have : (∫ x, (f x : ℝ) ∂ξ) = 1 := by exact_mod_cast hlim1
    rw [this, ENNReal.ofReal_one]
  have hlim' : Tendsto (fun m : ℕ => ∫⁻ x, (hF.apprSeq m x : ℝ≥0∞) ∂ξ) atTop (𝓝 1) := by
    simp only [hone]; exact tendsto_const_nhds
  exact tendsto_nhds_unique hlim hlim'

/-- The closed ball `{y : ∀ k, |y_k| ≤ C}` of the weight shift. -/
def weightBall (C : ℝ) : Set Seq2 := {y | ∀ k, ‖y k‖ ≤ C}

theorem isClosed_weightBall (C : ℝ) : IsClosed (weightBall C) := by
  have : weightBall C = ⋂ k, {y : Seq2 | ‖y k‖ ≤ C} := by ext; simp [weightBall]
  rw [this]
  exact isClosed_iInter fun k => isClosed_le (continuous_norm.comp (continuous_apply k))
    continuous_const

theorem weightPoint_mem_weightBall {b : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C) (hb : ∀ n, ‖b n‖ ≤ C)
    (n : ℕ) : weightPoint b n ∈ weightBall C := by
  intro k
  simp only [weightPoint, extendByZero]
  split_ifs
  · exact hb _
  · simpa using hC

/-- The weight marginal of a joint limit with uniformly bounded weights is carried by
the ball of radius `C`. -/
theorem IsJointLimit.ae_weightBall {d : EmpiricalData P} {ξ : Measure P.JointPoint}
    (h : IsJointLimit d ξ) (hst : d.Standing) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ y ∂(ξ.map Prod.snd), y ∈ weightBall C := by
  haveI := h.1
  obtain ⟨C, hC⟩ := hst.weight_bounded
  obtain ⟨c, hc, hwin⟩ := hst.window_large
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  have hF : IsClosed (Prod.snd ⁻¹' weightBall (max C 0) : Set P.JointPoint) :=
    (isClosed_weightBall _).preimage continuous_snd
  have hne : ∀ᶠ j in atTop, (d.window j).Nonempty := by
    filter_upwards [hwin, hst.tendsto_N.eventually (eventually_ge_atTop 1)] with j hj hN
    rw [← Finset.card_pos]
    have : (0 : ℝ) < (d.window j).card :=
      lt_of_lt_of_le (mul_pos hc (by exact_mod_cast hN)) hj
    exact_mod_cast this
  have h1 := h.measure_closed_eq_one hF
    (fun j n _ => weightPoint_mem_weightBall (le_max_right _ _)
      (fun m => (hC j m).trans (le_max_left _ _)) n) hne
  refine (ae_map_iff (p := fun y => y ∈ weightBall (max C 0)) measurable_snd.aemeasurable
    (isClosed_weightBall _).measurableSet).mpr ?_
  rw [ae_iff]
  have : ξ (Prod.snd ⁻¹' weightBall (max C 0))ᶜ = 0 := by
    rw [prob_compl_eq_zero_iff hF.measurableSet]; exact h1
  exact this

theorem continuous_coord0 : Continuous coord0 := continuous_apply 0

/-- The coordinate `B(y) = y_0` is in `L²` of the weight marginal. -/
theorem IsJointLimit.memLp_coord0 {d : EmpiricalData P} {ξ : Measure P.JointPoint}
    (h : IsJointLimit d ξ) (hst : d.Standing) : MemLp coord0 2 (ξ.map Prod.snd) := by
  haveI := h.1
  obtain ⟨C, -, hC⟩ := h.ae_weightBall hst
  exact MemLp.of_bound continuous_coord0.aestronglyMeasurable C
    (hC.mono fun y hy => hy 0)

theorem shift2_iterate (y : Seq2) (n : ℕ) : shift2^[n] y = fun k => y (k + n) := by
  induction n generalizing y with
  | zero => funext k; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    funext k
    simp only [shift2]
    congr 1
    push_cast
    ring

/-- Autocorrelations of the coordinate: `⟪B, Uⁿ B⟫ = ∫ conj(y_0) y_n dη`. -/
theorem inner_coord0_koopman_iterate {η : Measure Seq2} (hS : MeasurePreserving shift2 η η)
    (hB : MemLp coord0 2 η) (n : ℕ) :
    ⟪hB.toLp coord0, (⇑(koopman hS))^[n] (hB.toLp coord0)⟫_ℂ = ∫ y, conj (y 0) * y n ∂η := by
  have hit : (⇑(koopman hS))^[n] (hB.toLp coord0) =
      Lp.compMeasurePreserving (shift2^[n]) (hS.iterate n) (hB.toLp coord0) := by
    have : (⇑(koopman hS)) = ⇑(Lp.compMeasurePreserving (E := ℂ) (p := 2) shift2 hS) := rfl
    rw [this, Lp.compMeasurePreserving_iterate]
  rw [hit, MeasureTheory.L2.inner_def]
  have h1 := MemLp.coeFn_toLp hB
  have h2 := Lp.coeFn_compMeasurePreserving (hB.toLp coord0) (hS.iterate n)
  have h3 : (hB.toLp coord0) ∘ shift2^[n] =ᵐ[η] coord0 ∘ shift2^[n] :=
    h1.comp_tendsto (hS.iterate n).quasiMeasurePreserving.tendsto_ae
  refine integral_congr_ae ?_
  filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
  rw [hy2, RCLike.inner_apply, hy1]
  simp only [Function.comp_apply] at hy3 ⊢
  rw [hy3]
  simp [coord0, shift2_iterate, mul_comm]

end

end GelfondSarnak.Morphic
