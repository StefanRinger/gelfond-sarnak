import GelfondSarnak.Morphic.WeightIntervals
import GelfondSarnak.Morphic.PairLimits
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# A common model for a weight, its reduced weight and a periodic phase

Paper, proof of Theorem `d:weight-spectrum`, last paragraph: "Thus in a common model the
original coordinate is the `L²` limit of the reduced coordinate times
`∏_{p ≤ R, p ∣ n} c_p`. These are bounded periodic multipliers; their finite Fourier series
translate spectra by rational points."

We sample, for `1 ≤ n ≤ N_j`, the triple `(S^n u_j, S^n u'_j, ζ^n)` with `ζ = e(1/Q)`; the step
is `S × S × (z ↦ ζ z)`. This file proves existence of limits along subsequences, the
probability property, invariance, the support on the compact sample set, and the
interpolation of a function of `n mod Q` by a polynomial in `ζ^n`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators ComplexConjugate BoundedContinuousFunction ENNReal NNReal

/-- The joint sample space: original weight, reduced weight, phase. -/
abbrev Joint3 : Type := Seq2 × Seq2 × ℂ

/-- The joint step `S × S × (z ↦ ζ z)`. -/
def step3 (ζ : ℂ) (x : Joint3) : Joint3 := (shift2 x.1, shift2 x.2.1, ζ * x.2.2)

theorem continuous_step3 (ζ : ℂ) : Continuous (step3 ζ) :=
  (continuous_shift2.comp continuous_fst).prodMk
    ((continuous_shift2.comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_const.mul (continuous_snd.comp continuous_snd)))

theorem measurable_step3 (ζ : ℂ) : Measurable (step3 ζ) := (continuous_step3 ζ).measurable

/-- The sample point `(S^n b, S^n b', ζ^n)`. -/
def point3 (b b' : ℕ → ℂ) (ζ : ℂ) (n : ℕ) : Joint3 := (weightPoint b n, weightPoint b' n, ζ ^ n)

theorem step3_point3 (b b' : ℕ → ℂ) (ζ : ℂ) (n : ℕ) :
    step3 ζ (point3 b b' ζ n) = point3 b b' ζ (n + 1) := by
  simp only [step3, point3, shift2_weightPoint, pow_succ']

theorem step3_iterate (ζ : ℂ) (n : ℕ) (x : Joint3) :
    (step3 ζ)^[n] x = (shift2^[n] x.1, shift2^[n] x.2.1, ζ ^ n * x.2.2) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [step3, Function.iterate_succ_apply, pow_succ, mul_assoc]

/-! ### Empirical measures -/

/-- The empirical measure `N⁻¹ ∑_{n ≤ N} δ_{(S^n b, S^n b', ζ^n)}`. -/
def empirical3 (b b' : ℕ → ℂ) (ζ : ℂ) (N : ℕ) : Measure Joint3 :=
  ((Finset.Icc 1 N).card : ℝ≥0∞)⁻¹ • ∑ n ∈ Finset.Icc 1 N, Measure.dirac (point3 b b' ζ n)

theorem empirical3_univ_le (b b' : ℕ → ℂ) (ζ : ℂ) (N : ℕ) :
    empirical3 b b' ζ N Set.univ ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [empirical3]
  · simp only [empirical3, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, nsmul_eq_mul, mul_one,
      smul_eq_mul]
    rw [ENNReal.inv_mul_cancel (by simp; omega) (ENNReal.natCast_ne_top _)]

theorem integral_empirical3 (b b' : ℕ → ℂ) (ζ : ℂ) (N : ℕ) (f : Joint3 →ᵇ ℂ) :
    ∫ x, f x ∂(empirical3 b b' ζ N) =
      ((Finset.Icc 1 N).card : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f (point3 b b' ζ n) := by
  rw [empirical3, integral_smul_measure, integral_finsetSum_measure
    (fun n _ => (f.integrable _))]
  simp only [integral_dirac' _ _ f.continuous.stronglyMeasurable]
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul]
  push_cast
  rfl

theorem empirical3_compl (b b' : ℕ → ℂ) (ζ : ℂ) (N : ℕ) {K : Set Joint3}
    (hK : MeasurableSet K) (hmem : ∀ n, point3 b b' ζ n ∈ K) :
    empirical3 b b' ζ N Kᶜ = 0 := by
  simp only [empirical3, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_zero fun n _ => ?_, mul_zero]
  rw [Measure.dirac_apply' _ hK.compl]
  exact Set.indicator_of_notMem (fun h : point3 b b' ζ n ∈ Kᶜ => h (hmem n)) _

/-! ### Joint limits -/

/-- `ξ` is the limit of the joint empirical measures on `[1, N_j]`. -/
def IsJoint3Limit (N : ℕ → ℕ) (b b' : ℕ → ℕ → ℂ) (ζ : ℂ) (ξ : Measure Joint3) : Prop :=
  IsProbabilityMeasure ξ ∧ ∀ f : Joint3 →ᵇ ℂ,
    Tendsto (fun j => ((Finset.Icc 1 (N j)).card : ℂ)⁻¹ *
      ∑ n ∈ Finset.Icc 1 (N j), f (point3 (b j) (b' j) ζ n)) atTop (𝓝 (∫ x, f x ∂ξ))

/-- The compact set carrying all samples. -/
def ball3 (C : ℝ) : Set Joint3 := weightBall C ×ˢ (weightBall 1 ×ˢ Metric.closedBall 0 1)

theorem isCompact_ball3 (C : ℝ) : IsCompact (ball3 C) :=
  (isCompact_weightBall C).prod ((isCompact_weightBall 1).prod (isCompact_closedBall 0 1))

theorem point3_mem_ball3 {b b' : ℕ → ℂ} {ζ : ℂ} {C : ℝ} (hC : 0 ≤ C) (hb : ∀ n, ‖b n‖ ≤ C)
    (hb' : ∀ n, ‖b' n‖ ≤ 1) (hζ : ‖ζ‖ = 1) (n : ℕ) : point3 b b' ζ n ∈ ball3 C :=
  ⟨weightPoint_mem_weightBall hC hb n, weightPoint_mem_weightBall zero_le_one hb' n,
    by show dist (ζ ^ n) 0 ≤ 1; rw [dist_zero_right, norm_pow, hζ, one_pow]⟩

/-- Existence of joint limits along subsequences (Prokhorov on a compact set). -/
theorem exists_joint3Limit (N : ℕ → ℕ) (b b' : ℕ → ℕ → ℂ) (ζ : ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ j n, ‖b j n‖ ≤ C) (hb' : ∀ j n, ‖b' j n‖ ≤ 1) (hζ : ‖ζ‖ = 1)
    (hN : ∀ j, 1 ≤ N j) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ξ : Measure Joint3,
      IsJoint3Limit (fun j => N (φ j)) (fun j => b (φ j)) (fun j => b' (φ j)) ζ ξ := by
  obtain ⟨φ, hφ, τ, hτ, hlim⟩ := exists_subseq_tendsto_finiteMeasure (isCompact_ball3 C)
    (fun j => empirical3 (b j) (b' j) ζ (N j)) (fun j => empirical3_univ_le _ _ _ _)
    (fun j => empirical3_compl _ _ _ _ (isCompact_ball3 C).isClosed.measurableSet
      (point3_mem_ball3 hC (hb j) (hb' j) hζ))
  have hconv : ∀ f : Joint3 →ᵇ ℂ, Tendsto (fun j => ((Finset.Icc 1 (N (φ j))).card : ℂ)⁻¹ *
      ∑ n ∈ Finset.Icc 1 (N (φ j)), f (point3 (b (φ j)) (b' (φ j)) ζ n)) atTop
      (𝓝 (∫ x, f x ∂τ)) := fun f =>
    (hlim f).congr fun j => integral_empirical3 _ _ _ _ f
  refine ⟨φ, hφ, τ, ⟨?_⟩, hconv⟩
  have h1 := hconv (BoundedContinuousFunction.const Joint3 (1 : ℂ))
  have hone : ∀ j, ((Finset.Icc 1 (N (φ j))).card : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 (N (φ j)),
      (BoundedContinuousFunction.const Joint3 (1 : ℂ)) (point3 (b (φ j)) (b' (φ j)) ζ n) =
      1 := by
    intro j
    simp only [BoundedContinuousFunction.const_apply, Finset.sum_const, nsmul_eq_mul, mul_one]
    have := hN (φ j)
    exact inv_mul_cancel₀ (by simp; omega)
  simp only [hone] at h1
  have h2 := tendsto_nhds_unique tendsto_const_nhds h1
  simp only [BoundedContinuousFunction.const_apply, integral_const, Complex.real_smul,
    mul_one] at h2
  have h3 : τ.real Set.univ = 1 := by exact_mod_cast h2.symm
  rw [measureReal_def, ENNReal.toReal_eq_one_iff] at h3
  exact h3

/-- Real form of the convergence. -/
theorem IsJoint3Limit.tendsto_real {N : ℕ → ℕ} {b b' : ℕ → ℕ → ℂ} {ζ : ℂ} {ξ : Measure Joint3}
    (h : IsJoint3Limit N b b' ζ ξ) (g : Joint3 →ᵇ ℝ) :
    Tendsto (fun j => ((Finset.Icc 1 (N j)).card : ℝ)⁻¹ *
      ∑ n ∈ Finset.Icc 1 (N j), g (point3 (b j) (b' j) ζ n)) atTop (𝓝 (∫ x, g x ∂ξ)) := by
  have := h.1
  have h2 := (Complex.continuous_re.tendsto _).comp (h.2 (bcfOfReal g))
  have hint : ∫ y, bcfOfReal g y ∂ξ = ((∫ y, g y ∂ξ : ℝ) : ℂ) := integral_ofReal
  rw [hint, Complex.ofReal_re] at h2
  refine h2.congr fun j => ?_
  simp only [Function.comp_apply, bcfOfReal_apply]
  rw [show ((Finset.Icc 1 (N j)).card : ℂ)⁻¹ *
      ∑ n ∈ Finset.Icc 1 (N j), ((g (point3 (b j) (b' j) ζ n) : ℝ) : ℂ) =
      ((((Finset.Icc 1 (N j)).card : ℝ)⁻¹ *
        ∑ n ∈ Finset.Icc 1 (N j), g (point3 (b j) (b' j) ζ n) : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_re]

/-- The first marginal is the weight limit of the first coordinates. -/
theorem IsJoint3Limit.weightLimit_fst {N : ℕ → ℕ} {b b' : ℕ → ℕ → ℂ} {ζ : ℂ}
    {ξ : Measure Joint3} (h : IsJoint3Limit N b b' ζ ξ) :
    IsWeightLimit (fun _ => 1) N b (ξ.map Prod.fst) := by
  haveI := h.1
  refine ⟨inferInstance, fun φ => ?_⟩
  have h' := h.2 (φ.compContinuous ⟨Prod.fst, continuous_fst⟩)
  rw [integral_map measurable_fst.aemeasurable φ.continuous.aestronglyMeasurable]
  simpa [point3] using h'

/-- The second marginal is the weight limit of the second coordinates. -/
theorem IsJoint3Limit.weightLimit_snd {N : ℕ → ℕ} {b b' : ℕ → ℕ → ℂ} {ζ : ℂ}
    {ξ : Measure Joint3} (h : IsJoint3Limit N b b' ζ ξ) :
    IsWeightLimit (fun _ => 1) N b' (ξ.map fun x => x.2.1) := by
  haveI := h.1
  have hm : Measurable fun x : Joint3 => x.2.1 := measurable_fst.comp measurable_snd
  refine ⟨inferInstance, fun φ => ?_⟩
  have h' := h.2 (φ.compContinuous ⟨fun x : Joint3 => x.2.1,
    continuous_fst.comp continuous_snd⟩)
  rw [integral_map hm.aemeasurable φ.continuous.aestronglyMeasurable]
  simpa [point3] using h'

/-- Joint limits are invariant under the joint step. -/
theorem IsJoint3Limit.measurePreserving {N : ℕ → ℕ} {b b' : ℕ → ℕ → ℂ} {ζ : ℂ}
    {ξ : Measure Joint3} (h : IsJoint3Limit N b b' ζ ξ) (hN : Tendsto N atTop atTop) :
    MeasurePreserving (step3 ζ) ξ ξ := by
  haveI := h.1
  refine measurePreserving_of_forall_integral_comp_eq (continuous_step3 ζ) fun f => ?_
  set f' : Joint3 →ᵇ ℂ := f.compContinuous ⟨step3 ζ, continuous_step3 ζ⟩ with hf'
  have h1 := h.2 f'
  have h2 := h.2 f
  have hdiff : Tendsto (fun j => ((Finset.Icc 1 (N j)).card : ℂ)⁻¹ *
      ∑ n ∈ Finset.Icc 1 (N j), f' (point3 (b j) (b' j) ζ n) -
      ((Finset.Icc 1 (N j)).card : ℂ)⁻¹ *
      ∑ n ∈ Finset.Icc 1 (N j), f (point3 (b j) (b' j) ζ n)) atTop (𝓝 0) := by
    have hb : ∀ j, ‖((Finset.Icc 1 (N j)).card : ℂ)⁻¹ *
        ∑ n ∈ Finset.Icc 1 (N j), f' (point3 (b j) (b' j) ζ n) -
        ((Finset.Icc 1 (N j)).card : ℂ)⁻¹ *
        ∑ n ∈ Finset.Icc 1 (N j), f (point3 (b j) (b' j) ζ n)‖ ≤
          2 * ‖f‖ * ((N j : ℝ))⁻¹ := by
      intro j
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      have htel : ∑ n ∈ Finset.Icc 1 (N j),
          (f' (point3 (b j) (b' j) ζ n) - f (point3 (b j) (b' j) ζ n)) =
          f (point3 (b j) (b' j) ζ (N j + 1)) - f (point3 (b j) (b' j) ζ 1) := by
        have : ∀ n, f' (point3 (b j) (b' j) ζ n) = f (point3 (b j) (b' j) ζ (n + 1)) :=
          fun n => by
            simp only [hf', BoundedContinuousFunction.compContinuous_apply,
              ContinuousMap.coe_mk]
            rw [step3_point3]
        simp only [this]
        exact sum_Icc_telescope (fun n => f (point3 (b j) (b' j) ζ n)) 1 (N j) (by omega)
      rw [htel, norm_mul, norm_inv, Nat.card_Icc, Nat.add_sub_cancel, Complex.norm_natCast]
      have hsub : ‖f (point3 (b j) (b' j) ζ (N j + 1)) - f (point3 (b j) (b' j) ζ 1)‖ ≤
          2 * ‖f‖ := by
        calc _ ≤ ‖f (point3 (b j) (b' j) ζ (N j + 1))‖ + ‖f (point3 (b j) (b' j) ζ 1)‖ :=
              norm_sub_le _ _
          _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
          _ = 2 * ‖f‖ := by ring
      calc ((N j : ℝ))⁻¹ * ‖f (point3 (b j) (b' j) ζ (N j + 1)) -
            f (point3 (b j) (b' j) ζ 1)‖ ≤ ((N j : ℝ))⁻¹ * (2 * ‖f‖) := by gcongr
        _ = 2 * ‖f‖ * ((N j : ℝ))⁻¹ := by ring
    have hlim : Tendsto (fun j => 2 * ‖f‖ * ((N j : ℝ))⁻¹) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)).const_mul
        (2 * ‖f‖)
      simpa using this
    exact squeeze_zero_norm hb hlim
  have heq := tendsto_nhds_unique (h1.sub h2) hdiff
  have : ∫ y, f' y ∂ξ = ∫ y, f y ∂ξ := sub_eq_zero.mp heq
  simpa [hf'] using this

/-- A joint limit is carried by every closed set containing all sample points. -/
theorem IsJoint3Limit.measure_closed_eq_one {N : ℕ → ℕ} {b b' : ℕ → ℕ → ℂ} {ζ : ℂ}
    {ξ : Measure Joint3} (h : IsJoint3Limit N b b' ζ ξ) (hN : ∀ j, 1 ≤ N j) {F : Set Joint3}
    (hF : IsClosed F) (hmem : ∀ j n, point3 (b j) (b' j) ζ n ∈ F) : ξ F = 1 := by
  haveI := h.1
  have hlim := HasOuterApproxClosed.tendsto_lintegral_apprSeq hF ξ
  have hone : ∀ m : ℕ, ∫⁻ y, (hF.apprSeq m y : ℝ≥0∞) ∂ξ = 1 := by
    intro m
    set f := hF.apprSeq m
    set g : Joint3 →ᵇ ℝ :=
      ⟨⟨fun y => (f y : ℝ), Continuous.comp' NNReal.continuous_coe f.continuous⟩,
        f.map_bounded'⟩ with hg
    have hgi : Integrable (fun y => (f y : ℝ)) ξ := g.integrable ξ
    rw [lintegral_coe_eq_integral _ hgi]
    have hav := h.tendsto_real g
    have hconst : ∀ j, ((Finset.Icc 1 (N j)).card : ℝ)⁻¹ *
        ∑ n ∈ Finset.Icc 1 (N j), g (point3 (b j) (b' j) ζ n) = 1 := by
      intro j
      have hg1 : ∀ n, g (point3 (b j) (b' j) ζ n) = 1 := fun n => by
        show ((f (point3 (b j) (b' j) ζ n) : ℝ≥0) : ℝ) = 1
        rw [HasOuterApproxClosed.apprSeq_apply_eq_one hF m (hmem j n)]
        simp
      simp only [hg1, Finset.sum_const, nsmul_eq_mul, mul_one]
      have := hN j
      exact inv_mul_cancel₀ (by simp; omega)
    have hlim1 := tendsto_nhds_unique hav (tendsto_const_nhds.congr fun j => (hconst j).symm)
    have : (∫ y, (f y : ℝ) ∂ξ) = 1 := hlim1
    rw [this, ENNReal.ofReal_one]
  have hlim' : Tendsto (fun m : ℕ => ∫⁻ y, (hF.apprSeq m y : ℝ≥0∞) ∂ξ) atTop (𝓝 1) := by
    simp only [hone]; exact tendsto_const_nhds
  exact tendsto_nhds_unique hlim hlim'

/-- Along a subsequence, an initial-interval weight limit stays a weight limit. -/
theorem IsWeightLimit.comp_subseq {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {η : Measure Seq2}
    (h : IsWeightLimit (fun _ => 1) N u η) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsWeightLimit (fun _ => 1) (fun j => N (φ j)) (fun j => u (φ j)) η :=
  ⟨h.1, fun f => (h.2 f).comp hφ.tendsto_atTop⟩

/-- Two initial-interval weight limits along the same sequence coincide. -/
theorem IsWeightLimit.unique {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {η η' : Measure Seq2}
    (h : IsWeightLimit (fun _ => 1) N u η) (h' : IsWeightLimit (fun _ => 1) N u η') :
    η = η' := by
  haveI := h.1; haveI := h'.1
  exact seq2_measure_eq_of_integral_bcf_eq fun f => tendsto_nhds_unique (h.2 f) (h'.2 f)

/-! ### Interpolation on roots of unity -/

/-- The root of unity `ζ_Q = e(1/Q)`. -/
def rootQ (Q : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / Q)

theorem isPrimitiveRoot_rootQ {Q : ℕ} (hQ : 1 ≤ Q) : IsPrimitiveRoot (rootQ Q) Q :=
  Complex.isPrimitiveRoot_exp Q (by omega)

theorem norm_rootQ (Q : ℕ) : ‖rootQ Q‖ = 1 := by
  rw [rootQ, Complex.norm_exp]
  have : (2 * Real.pi * Complex.I / Q).re = 0 := by
    rw [Complex.div_natCast_re]
    simp
  rw [this, Real.exp_zero]

/-- Fourier coefficients on `ℤ/Q`: `a_k = Q⁻¹ ∑_r G(r) ζ^{(Q-r)k}`. -/
def interpCoeff (Q : ℕ) (G : Fin Q → ℂ) (k : ℕ) : ℂ :=
  (Q : ℂ)⁻¹ * ∑ r : Fin Q, G r * rootQ Q ^ ((Q - r) * k)

/-- The interpolating polynomial `Φ_G(z) = ∑_{k<Q} a_k z^k`. -/
def interpPoly (Q : ℕ) (G : Fin Q → ℂ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range Q, interpCoeff Q G k * z ^ k

theorem geom_rootQ {Q : ℕ} (hQ : 1 ≤ Q) (m : ℕ) :
    ∑ k ∈ Finset.range Q, (rootQ Q ^ m) ^ k = if Q ∣ m then (Q : ℂ) else 0 := by
  have hp := isPrimitiveRoot_rootQ hQ
  split_ifs with h
  · obtain ⟨c, rfl⟩ := h
    have : rootQ Q ^ (Q * c) = 1 := by rw [pow_mul, hp.pow_eq_one, one_pow]
    simp [this]
  · have hne : rootQ Q ^ m ≠ 1 := fun h' => h ((hp.pow_eq_one_iff_dvd m).mp h')
    rw [geom_sum_eq hne]
    have : (rootQ Q ^ m) ^ Q = 1 := by rw [← pow_mul, mul_comm, pow_mul, hp.pow_eq_one, one_pow]
    rw [this, sub_self, zero_div]

theorem dvd_add_sub_iff {Q : ℕ} (hQ : 1 ≤ Q) (n : ℕ) (r : Fin Q) :
    Q ∣ n + (Q - r) ↔ n % Q = r := by
  have hr := r.isLt
  rw [← ZMod.natCast_eq_zero_iff (n + (Q - r)) Q, Nat.cast_add,
    Nat.cast_sub hr.le, ZMod.natCast_self, zero_sub, ← sub_eq_add_neg, sub_eq_zero,
    ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hr]

/-- `Φ_G(ζ^n) = G(n mod Q)`. -/
theorem interpPoly_rootQ_pow {Q : ℕ} (hQ : 1 ≤ Q) (G : Fin Q → ℂ) (n : ℕ) :
    interpPoly Q G (rootQ Q ^ n) = G ⟨n % Q, Nat.mod_lt n (by omega)⟩ := by
  have hQ0 : (Q : ℂ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
  have h1 : interpPoly Q G (rootQ Q ^ n) =
      (Q : ℂ)⁻¹ * ∑ r : Fin Q, G r * ∑ k ∈ Finset.range Q, (rootQ Q ^ (n + (Q - r))) ^ k := by
    simp only [interpPoly, interpCoeff, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => ?_
    have : (n + (Q - (r : ℕ))) * k = (Q - r) * k + n * k := by ring
    rw [← pow_mul, ← pow_mul, this, pow_add]
    ring
  rw [h1]
  simp only [geom_rootQ hQ, dvd_add_sub_iff hQ]
  rw [Finset.sum_eq_single ⟨n % Q, Nat.mod_lt n (by omega)⟩]
  · simp only [ite_true]
    field_simp
  · intro r _ hr
    rw [if_neg (fun h => hr (Fin.ext h.symm)), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem norm_interpCoeff_le {Q : ℕ} (hQ : 1 ≤ Q) (G : Fin Q → ℂ) {M : ℝ}
    (hG : ∀ r, ‖G r‖ ≤ M) (k : ℕ) : ‖interpCoeff Q G k‖ ≤ M := by
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  rw [interpCoeff, norm_mul, norm_inv, Complex.norm_natCast]
  have hs : ‖∑ r : Fin Q, G r * rootQ Q ^ ((Q - r) * k)‖ ≤ Q * M := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ r : Fin Q, ‖G r * rootQ Q ^ ((Q - r) * k)‖ ≤ M := fun r => by
      rw [norm_mul, norm_pow, norm_rootQ, one_pow, mul_one]; exact hG r
    refine (Finset.sum_le_sum fun r _ => this r).trans ?_
    simp
  calc (Q : ℝ)⁻¹ * ‖∑ r : Fin Q, G r * rootQ Q ^ ((Q - r) * k)‖ ≤ (Q : ℝ)⁻¹ * (Q * M) := by
        gcongr
    _ = M := by field_simp

theorem norm_interpPoly_le {Q : ℕ} (hQ : 1 ≤ Q) (G : Fin Q → ℂ) {M : ℝ}
    (hG : ∀ r, ‖G r‖ ≤ M) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖interpPoly Q G z‖ ≤ Q * M := by
  refine (norm_sum_le _ _).trans ?_
  have : ∀ k, ‖interpCoeff Q G k * z ^ k‖ ≤ M := fun k => by
    rw [norm_mul, norm_pow]
    calc ‖interpCoeff Q G k‖ * ‖z‖ ^ k ≤ M * 1 := by
          gcongr
          · exact (norm_nonneg _).trans (norm_interpCoeff_le hQ G hG 0)
          · exact norm_interpCoeff_le hQ G hG k
          · exact pow_le_one₀ (norm_nonneg _) hz
      _ = M := mul_one M
  refine (Finset.sum_le_sum fun k _ => this k).trans ?_
  simp

theorem continuous_interpPoly (Q : ℕ) (G : Fin Q → ℂ) : Continuous (interpPoly Q G) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_pow _)

end
end GelfondSarnak.Morphic
