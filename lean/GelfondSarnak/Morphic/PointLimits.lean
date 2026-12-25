import GelfondSarnak.Morphic.PairLimits

/-!
# Limits of empirical measures of sample points (generic)

For sample points `p j n` in a space `X` and windows `[1, M_j]`, the empirical measures
`M_j⁻¹ ∑_{n ≤ M_j} δ_{p j n}`; existence of limits along subsequences when all points lie in a
fixed compact set, the probability property, real test functions, full mass of closed sets
containing all points, and invariance under a continuous map that is asymptotically the step of
the sample points. Used for the common model of `d:weight-spectrum`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators BoundedContinuousFunction

section Generic

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
  [TopologicalSpace.PseudoMetrizableSpace X] [TopologicalSpace.SeparableSpace X]

/-- The empirical measure `M⁻¹ ∑_{n ≤ M} δ_{p n}`. -/
def pointEmpirical (M : ℕ) (p : ℕ → X) : Measure X :=
  ((Finset.Icc 1 M).card : ENNReal)⁻¹ • ∑ n ∈ Finset.Icc 1 M, Measure.dirac (p n)

theorem pointEmpirical_univ_le (M : ℕ) (p : ℕ → X) : pointEmpirical M p Set.univ ≤ 1 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [pointEmpirical]
  · simp only [pointEmpirical, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, nsmul_eq_mul, mul_one,
      smul_eq_mul]
    rw [ENNReal.inv_mul_cancel (by simp; omega) (ENNReal.natCast_ne_top _)]

theorem integral_pointEmpirical (M : ℕ) (p : ℕ → X) (f : X →ᵇ ℂ) :
    ∫ x, f x ∂(pointEmpirical M p) =
      ((Finset.Icc 1 M).card : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 M, f (p n) := by
  rw [pointEmpirical, integral_smul_measure, integral_finsetSum_measure
    (fun n _ => (f.integrable _))]
  simp only [integral_dirac' _ _ f.continuous.stronglyMeasurable]
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul]
  push_cast
  rfl

theorem pointEmpirical_compl (M : ℕ) (p : ℕ → X) {K : Set X} (hK : MeasurableSet K)
    (hmem : ∀ n ∈ Finset.Icc 1 M, p n ∈ K) : pointEmpirical M p Kᶜ = 0 := by
  simp only [pointEmpirical, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_zero fun n hn => ?_, mul_zero]
  rw [Measure.dirac_apply' _ hK.compl]
  exact Set.indicator_of_notMem (fun h : p n ∈ Kᶜ => h (hmem n hn)) _

/-- `ξ` is the limit of the empirical measures of `p j ·` on `[1, M_j]`. -/
def IsPointLimit (M : ℕ → ℕ) (p : ℕ → ℕ → X) (ξ : Measure X) : Prop :=
  IsProbabilityMeasure ξ ∧ ∀ f : X →ᵇ ℂ,
    Tendsto (fun j => ((Finset.Icc 1 (M j)).card : ℂ)⁻¹ *
      ∑ n ∈ Finset.Icc 1 (M j), f (p j n)) atTop (𝓝 (∫ x, f x ∂ξ))

/-- Existence of limits along subsequences (Prokhorov on a compact set). -/
theorem exists_pointLimit (M : ℕ → ℕ) (p : ℕ → ℕ → X) {K : Set X} (hK : IsCompact K)
    (hmem : ∀ j, ∀ n ∈ Finset.Icc 1 (M j), p j n ∈ K) (hM : ∀ j, 1 ≤ M j) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ξ : Measure X,
      IsPointLimit (fun j => M (φ j)) (fun j => p (φ j)) ξ := by
  obtain ⟨φ, hφ, τ, hτ, hlim⟩ := exists_subseq_tendsto_finiteMeasure hK
    (fun j => pointEmpirical (M j) (p j)) (fun j => pointEmpirical_univ_le _ _)
    (fun j => pointEmpirical_compl _ _ hK.isClosed.measurableSet (hmem j))
  have hconv : ∀ f : X →ᵇ ℂ, Tendsto (fun j => ((Finset.Icc 1 (M (φ j))).card : ℂ)⁻¹ *
      ∑ n ∈ Finset.Icc 1 (M (φ j)), f (p (φ j) n)) atTop (𝓝 (∫ x, f x ∂τ)) := fun f =>
    (hlim f).congr fun j => integral_pointEmpirical _ _ f
  refine ⟨φ, hφ, τ, ⟨?_⟩, hconv⟩
  have h1 := hconv (BoundedContinuousFunction.const X (1 : ℂ))
  have hone : ∀ j, ((Finset.Icc 1 (M (φ j))).card : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 (M (φ j)),
      (BoundedContinuousFunction.const X (1 : ℂ)) (p (φ j) n) = 1 := by
    intro j
    simp only [BoundedContinuousFunction.const_apply, Finset.sum_const, nsmul_eq_mul, mul_one]
    have := hM (φ j)
    exact inv_mul_cancel₀ (by simp; omega)
  simp only [hone] at h1
  have h2 := tendsto_nhds_unique tendsto_const_nhds h1
  simp only [BoundedContinuousFunction.const_apply, integral_const, Complex.real_smul,
    mul_one] at h2
  have h3 : τ.real Set.univ = 1 := by exact_mod_cast h2.symm
  rw [measureReal_def, ENNReal.toReal_eq_one_iff] at h3
  exact h3

/-- Real form of the convergence. -/
theorem IsPointLimit.tendsto_real {M : ℕ → ℕ} {p : ℕ → ℕ → X} {ξ : Measure X}
    (h : IsPointLimit M p ξ) (g : X →ᵇ ℝ) :
    Tendsto (fun j => ((Finset.Icc 1 (M j)).card : ℝ)⁻¹ *
      ∑ n ∈ Finset.Icc 1 (M j), g (p j n)) atTop (𝓝 (∫ x, g x ∂ξ)) := by
  have := h.1
  have h2 := (Complex.continuous_re.tendsto _).comp (h.2 (bcfOfReal g))
  have hint : ∫ y, bcfOfReal g y ∂ξ = ((∫ y, g y ∂ξ : ℝ) : ℂ) := integral_ofReal
  rw [hint, Complex.ofReal_re] at h2
  refine h2.congr fun j => ?_
  simp only [Function.comp_apply, bcfOfReal_apply]
  rw [show ((Finset.Icc 1 (M j)).card : ℂ)⁻¹ *
      ∑ n ∈ Finset.Icc 1 (M j), ((g (p j n) : ℝ) : ℂ) =
      ((((Finset.Icc 1 (M j)).card : ℝ)⁻¹ *
        ∑ n ∈ Finset.Icc 1 (M j), g (p j n) : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_re]

/-- A limit is carried by every closed set containing all sample points. -/
theorem IsPointLimit.measure_closed_eq_one {M : ℕ → ℕ} {p : ℕ → ℕ → X} {ξ : Measure X}
    (h : IsPointLimit M p ξ) (hM : ∀ j, 1 ≤ M j) {F : Set X} (hF : IsClosed F)
    (hmem : ∀ j, ∀ n ∈ Finset.Icc 1 (M j), p j n ∈ F) : ξ F = 1 := by
  haveI := h.1
  have hlim := HasOuterApproxClosed.tendsto_lintegral_apprSeq hF ξ
  have hone : ∀ m : ℕ, ∫⁻ y, (hF.apprSeq m y : ENNReal) ∂ξ = 1 := by
    intro m
    set f := hF.apprSeq m
    set g : X →ᵇ ℝ :=
      ⟨⟨fun y => (f y : ℝ), Continuous.comp' NNReal.continuous_coe f.continuous⟩,
        f.map_bounded'⟩ with hg
    have hgi : Integrable (fun y => (f y : ℝ)) ξ := g.integrable ξ
    rw [lintegral_coe_eq_integral _ hgi]
    have hav := h.tendsto_real g
    have hconst : ∀ j, ((Finset.Icc 1 (M j)).card : ℝ)⁻¹ *
        ∑ n ∈ Finset.Icc 1 (M j), g (p j n) = 1 := by
      intro j
      have hg1 : ∀ n ∈ Finset.Icc 1 (M j), g (p j n) = 1 := fun n hn => by
        show ((f (p j n) : NNReal) : ℝ) = 1
        rw [HasOuterApproxClosed.apprSeq_apply_eq_one hF m (hmem j n hn)]
        simp
      rw [Finset.sum_congr rfl hg1]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      have := hM j
      exact inv_mul_cancel₀ (by simp; omega)
    have hlim1 := tendsto_nhds_unique hav (tendsto_const_nhds.congr fun j => (hconst j).symm)
    have : (∫ y, (f y : ℝ) ∂ξ) = 1 := hlim1
    rw [this, ENNReal.ofReal_one]
  have hlim' : Tendsto (fun m : ℕ => ∫⁻ y, (hF.apprSeq m y : ENNReal) ∂ξ) atTop (𝓝 1) := by
    simp only [hone]; exact tendsto_const_nhds
  exact tendsto_nhds_unique hlim hlim'

/-- Full-mass closed sets give almost sure statements. -/
theorem IsPointLimit.ae_mem {M : ℕ → ℕ} {p : ℕ → ℕ → X} {ξ : Measure X}
    (h : IsPointLimit M p ξ) (hM : ∀ j, 1 ≤ M j) {F : Set X} (hF : IsClosed F)
    (hmem : ∀ j, ∀ n ∈ Finset.Icc 1 (M j), p j n ∈ F) : ∀ᵐ x ∂ξ, x ∈ F := by
  haveI := h.1
  exact (mem_ae_iff_prob_eq_one hF.measurableSet).mpr (h.measure_closed_eq_one hM hF hmem)

/-- Invariance: if `R` is continuous and, against every bounded continuous test function,
`R (p j n)` is uniformly close to `p j (n+1)` on the windows, the limit is `R`-invariant. -/
theorem IsPointLimit.measurePreserving {M : ℕ → ℕ} {p : ℕ → ℕ → X} {ξ : Measure X}
    (h : IsPointLimit M p ξ) (hM : Tendsto M atTop atTop) (hM1 : ∀ j, 1 ≤ M j) {R : X → X}
    (hR : Continuous R)
    (hstep : ∀ f : X →ᵇ ℂ, ∀ ε > 0, ∀ᶠ j in atTop, ∀ n ∈ Finset.Icc 1 (M j),
      ‖f (R (p j n)) - f (p j (n + 1))‖ ≤ ε) :
    MeasurePreserving R ξ ξ := by
  haveI := h.1
  refine measurePreserving_of_forall_integral_comp_eq hR fun f => ?_
  set f' : X →ᵇ ℂ := f.compContinuous ⟨R, hR⟩ with hf'
  have h1 := h.2 f'
  have h2 := h.2 f
  set d : ℕ → ℂ := fun j => ((Finset.Icc 1 (M j)).card : ℂ)⁻¹ *
      ∑ n ∈ Finset.Icc 1 (M j), f' (p j n) -
      ((Finset.Icc 1 (M j)).card : ℂ)⁻¹ *
      ∑ n ∈ Finset.Icc 1 (M j), f (p j n) with hd
  have hdlim : Tendsto d atTop (𝓝 (∫ y, f' y ∂ξ - ∫ y, f y ∂ξ)) := h1.sub h2
  have hsmall : ∀ ε > 0, ‖∫ y, f' y ∂ξ - ∫ y, f y ∂ξ‖ ≤ ε := by
    intro ε hε
    have hb : ∀ᶠ j in atTop, ‖d j‖ ≤ ε + 2 * ‖f‖ * ((M j : ℝ))⁻¹ := by
      filter_upwards [hstep f ε hε] with j hj
      simp only [hd]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      have hsplit : ∑ n ∈ Finset.Icc 1 (M j), (f' (p j n) - f (p j n)) =
          ∑ n ∈ Finset.Icc 1 (M j), (f (R (p j n)) - f (p j (n + 1))) +
          ∑ n ∈ Finset.Icc 1 (M j), (f (p j (n + 1)) - f (p j n)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        simp only [hf', BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]
        ring
      rw [hsplit, sum_Icc_telescope (fun n => f (p j n)) 1 (M j) (by omega)]
      have hcard : ((Finset.Icc 1 (M j)).card : ℝ) = M j := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      have hMj : (0 : ℝ) < M j := by exact_mod_cast hM1 j
      rw [norm_mul, norm_inv, Complex.norm_natCast, hcard]
      have hA : ‖∑ n ∈ Finset.Icc 1 (M j), (f (R (p j n)) - f (p j (n + 1)))‖ ≤ M j * ε := by
        refine (norm_sum_le _ _).trans ?_
        have := Finset.sum_le_sum fun n hn => hj n hn
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel] at this
        exact this
      have hB : ‖f (p j (M j + 1)) - f (p j 1)‖ ≤ 2 * ‖f‖ := by
        calc _ ≤ ‖f (p j (M j + 1))‖ + ‖f (p j 1)‖ := norm_sub_le _ _
          _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
          _ = 2 * ‖f‖ := by ring
      calc ((M j : ℝ))⁻¹ * ‖∑ n ∈ Finset.Icc 1 (M j), (f (R (p j n)) - f (p j (n + 1))) +
            (f (p j (M j + 1)) - f (p j 1))‖
          ≤ ((M j : ℝ))⁻¹ * (M j * ε + 2 * ‖f‖) := by
            gcongr
            exact (norm_add_le _ _).trans (add_le_add hA hB)
        _ = ε + 2 * ‖f‖ * ((M j : ℝ))⁻¹ := by field_simp
    have hlim : Tendsto (fun j => ε + 2 * ‖f‖ * ((M j : ℝ))⁻¹) atTop (𝓝 ε) := by
      have h3 := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hM)).const_mul
        (2 * ‖f‖)
      have h4 := h3.const_add ε
      simpa using h4
    exact le_of_tendsto_of_tendsto hdlim.norm hlim hb
  have heq : ∫ y, f' y ∂ξ - ∫ y, f y ∂ξ = 0 := by
    refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε => ?_)
    rw [zero_add]; exact hsmall ε hε
  have : ∫ y, f' y ∂ξ = ∫ y, f y ∂ξ := sub_eq_zero.mp heq
  simpa [hf'] using this

/-- Uniform closeness on compact sets: if `x j n`, `y j n` lie in a compact set and become
uniformly close, every bounded continuous function becomes uniformly close on them. -/
theorem eventually_norm_sub_le_of_uniform {Y : Type*} [UniformSpace Y] {K : Set Y}
    (hK : IsCompact K) (f : Y →ᵇ ℂ) {W : ℕ → Finset ℕ} {x y : ℕ → ℕ → Y}
    (hx : ∀ j, ∀ n ∈ W j, x j n ∈ K) (hy : ∀ j, ∀ n ∈ W j, y j n ∈ K)
    (hxy : ∀ U ∈ uniformity Y, ∀ᶠ j in atTop, ∀ n ∈ W j, (x j n, y j n) ∈ U) :
    ∀ ε > 0, ∀ᶠ j in atTop, ∀ n ∈ W j, ‖f (x j n) - f (y j n)‖ ≤ ε := by
  intro ε hε
  have huc : UniformContinuousOn f K :=
    hK.uniformContinuousOn_of_continuous f.continuous.continuousOn
  rw [UniformContinuousOn, Filter.tendsto_iff_forall_eventually_mem] at huc
  have hV : {q : ℂ × ℂ | dist q.1 q.2 < ε} ∈ uniformity ℂ := Metric.dist_mem_uniformity hε
  have h1 := huc _ hV
  rw [Filter.eventually_inf_principal] at h1
  obtain ⟨U, hU, hUsub⟩ := Filter.eventually_iff_exists_mem.mp h1
  filter_upwards [hxy U hU] with j hj n hn
  have := hUsub _ (hj n hn) ⟨hx j n hn, hy j n hn⟩
  rw [← dist_eq_norm]
  exact this.le

end Generic

end
end GelfondSarnak.Morphic
