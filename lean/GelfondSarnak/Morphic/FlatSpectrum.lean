import GelfondSarnak.Morphic.Support

/-!
# Flat coordinate spectrum from fixed-lag correlations (proof of `d:block`)

"Assume `d:two-point`. In a full empirical weight limit `η`, its coordinate has
spectral measure `c₀ dt`, where `c₀ = lim N⁻¹ ∑_{n≤N} |b_N(n)|²`: each nonzero
fixed Fourier coefficient vanishes by `d:two-point`."

We prove this as stated (`TwoPointFlatSpectrum`): the measure `‖B‖² · Haar` has exactly the
Fourier coefficients `⟪B, Sⁿ B⟫`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace BoundedContinuousFunction NNReal
  ENNReal

variable {P : MorphicPresentation}

/-- Clamping a real number to `[-C, C]`. -/
def clampR (C x : ℝ) : ℝ := max (-C) (min C x)

/-- Clamping a complex number coordinatewise to the square `[-C,C]²`. -/
def clampC (C : ℝ) (z : ℂ) : ℂ := (clampR C z.re : ℂ) + (clampR C z.im : ℂ) * Complex.I

theorem clampR_of_abs_le {C x : ℝ} (h : |x| ≤ C) : clampR C x = x := by
  unfold clampR
  rw [abs_le] at h
  rw [min_eq_right h.2, max_eq_right h.1]

theorem abs_clampR_le {C x : ℝ} (hC : 0 ≤ C) : |clampR C x| ≤ C := by
  unfold clampR
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

theorem continuous_clampC (C : ℝ) : Continuous (clampC C) := by
  unfold clampC clampR
  fun_prop

theorem clampC_of_norm_le {C : ℝ} {z : ℂ} (h : ‖z‖ ≤ C) : clampC C z = z := by
  unfold clampC
  rw [clampR_of_abs_le ((Complex.abs_re_le_norm z).trans h),
    clampR_of_abs_le ((Complex.abs_im_le_norm z).trans h)]
  exact Complex.re_add_im z

theorem norm_clampC_le {C : ℝ} (hC : 0 ≤ C) (z : ℂ) : ‖clampC C z‖ ≤ 2 * C := by
  unfold clampC
  calc ‖(clampR C z.re : ℂ) + (clampR C z.im : ℂ) * Complex.I‖
      ≤ ‖(clampR C z.re : ℂ)‖ + ‖(clampR C z.im : ℂ) * Complex.I‖ := norm_add_le _ _
    _ ≤ C + C := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
        exact add_le_add (abs_clampR_le hC) (abs_clampR_le hC)
    _ = 2 * C := by ring

/-- The bounded test function `y ↦ conj(y_0) y_n`, clamped outside the ball. -/
def corrTest (C : ℝ) (hC : 0 ≤ C) (n : ℕ) : Seq2 →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y => conj (clampC C (y 0)) * clampC C (y n))
    ((Complex.continuous_conj.comp ((continuous_clampC C).comp (continuous_apply 0))).mul
      ((continuous_clampC C).comp (continuous_apply (n : ℤ))))
    (2 * C * (2 * C)) (fun y => by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (norm_clampC_le hC _) (norm_clampC_le hC _) (norm_nonneg _)
        (by positivity))

theorem corrTest_apply_of_mem {C : ℝ} (hC : 0 ≤ C) (n : ℕ) {y : Seq2}
    (hy : y ∈ weightBall C) : corrTest C hC n y = conj (y 0) * y n := by
  show conj (clampC C (y 0)) * clampC C (y n) = _
  rw [clampC_of_norm_le (hy 0), clampC_of_norm_le (hy n)]

theorem integral_fourier_volume {n : ℤ} (hn : n ≠ 0) :
    ∫ t, fourier n t ∂(volume : Measure Circle1) = 0 :=
  integral_eq_zero_of_add_right_eq_neg (fourier_add_half_inv_index hn one_pos)

/-- A variant of `IsJointLimit.ae_weightBall` with explicit hypotheses. -/
theorem IsJointLimit.ae_weightBall_of {d : EmpiricalData P} {ξ : Measure P.JointPoint}
    (h : IsJointLimit d ξ) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ j n, ‖d.weight j n‖ ≤ C)
    (hne : ∀ᶠ j in atTop, (d.window j).Nonempty) :
    ∀ᵐ y ∂(ξ.map Prod.snd), y ∈ weightBall C := by
  haveI := h.1
  have hF : IsClosed (Prod.snd ⁻¹' weightBall C : Set P.JointPoint) :=
    (isClosed_weightBall _).preimage continuous_snd
  have h1 := h.measure_closed_eq_one hF
    (fun j n _ => weightPoint_mem_weightBall hC0 (hC j) n) hne
  refine (ae_map_iff (p := fun y => y ∈ weightBall C) measurable_snd.aemeasurable
    (isClosed_weightBall _).measurableSet).mpr ?_
  rw [ae_iff]
  have : ξ (Prod.snd ⁻¹' weightBall C)ᶜ = 0 := by
    rw [prob_compl_eq_zero_iff hF.measurableSet]; exact h1
  exact this

/-- Paper, proof of d:block (first paragraph). Under `d:two-point` the
coordinate of a full empirical weight limit has the flat spectral measure
`‖B‖² dt`. This proves `TwoPointFlatSpectrum`. -/
theorem twoPointFlatSpectrum : TwoPointFlatSpectrum := by
  intro P d b Ns hmono hlo hhi hwt hbd htwo ξ hξ hS hB
  haveI := hξ.1
  obtain ⟨C, hC⟩ := hbd
  set C₀ := max C 0 with hC₀
  have hC0 : 0 ≤ C₀ := le_max_right _ _
  have hwb : ∀ j n, ‖d.weight j n‖ ≤ C₀ := fun j n => by
    rw [hwt, Complex.norm_conj]; exact (hC (Ns j) n).trans (le_max_left _ _)
  have hNs : Tendsto Ns atTop atTop := hmono.tendsto_atTop
  have hne : ∀ᶠ j in atTop, (d.window j).Nonempty := by
    filter_upwards [hNs.eventually (eventually_ge_atTop 1)] with j hj
    simp only [EmpiricalData.window, hlo, hhi, Finset.nonempty_Icc]; exact hj
  have hball := hξ.ae_weightBall_of hC0 hwb hne
  set η := ξ.map Prod.snd with hη
  set B := hB.toLp coord0 with hBdef
  -- vanishing of the nonzero autocorrelations
  have hcorr : ∀ n : ℕ, 1 ≤ n → ∫ y, conj (y 0) * y n ∂η = 0 := by
    intro n hn
    have hlim := hξ.weightLimit.2 (corrTest C₀ hC0 n)
    have hint : ∫ y, corrTest C₀ hC0 n y ∂η = ∫ y, conj (y 0) * y n ∂η :=
      integral_congr_ae (hball.mono fun y hy => corrTest_apply_of_mem hC0 n hy)
    rw [hint] at hlim
    refine tendsto_nhds_unique hlim ?_
    -- the averages are conjugates of the normalized two-point sums
    have h2 := ((Complex.continuous_conj.tendsto 0).comp ((htwo n hn).comp hNs))
    simp only [map_zero] at h2
    refine h2.congr' (Filter.Eventually.of_forall fun j => ?_)
    have hcard : ((Finset.Icc (d.lo j) (d.hi j)).card : ℂ) = (Ns j : ℂ) := by
      rw [hlo, hhi, Nat.card_Icc]; simp
    simp only [Function.comp_apply]
    rw [hcard, hlo, hhi, map_mul, map_inv₀, Complex.conj_natCast, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hy : weightPoint (d.weight j) m ∈ weightBall C₀ :=
      weightPoint_mem_weightBall hC0 (hwb j) m
    rw [corrTest_apply_of_mem hC0 n hy]
    have e0 : weightPoint (d.weight j) m 0 = d.weight j m := coord0_weightPoint _ hm1
    have en : weightPoint (d.weight j) m n = d.weight j (m + n) := by
      simp only [weightPoint, extendByZero]
      rw [if_pos (by omega)]
      congr 1
    rw [e0, en, hwt, hwt]
    simp [mul_comm]
  -- the flat spectral measure
  refine ⟨(‖B‖ ^ 2).toNNReal • (volume : Measure Circle1), ⟨inferInstance, fun n => ?_⟩,
    Measure.smul_absolutelyContinuous⟩
  rw [integral_smul_nnreal_measure]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hvol : (volume : Measure Circle1).real Set.univ = 1 := by
      simp [Measure.real, AddCircle.measure_univ]
    simp only [Nat.cast_zero, Function.iterate_zero, id_eq]
    simp_rw [fourier_zero]
    rw [integral_const, hvol, one_smul, inner_self_eq_norm_sq_to_K, NNReal.smul_def,
      Real.coe_toNNReal _ (sq_nonneg _), Complex.real_smul, mul_one]
    push_cast
    rfl
  · rw [integral_fourier_volume (by exact_mod_cast hn.ne'), smul_zero,
      inner_coord0_koopman_iterate hS hB n, hcorr n hn]

end

end GelfondSarnak.Morphic
