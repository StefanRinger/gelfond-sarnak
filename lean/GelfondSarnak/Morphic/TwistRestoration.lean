import GelfondSarnak.Morphic.TwistAnalysis
import GelfondSarnak.Morphic.WeightGeneral

/-!
# Restoring the twist (`d:weight-spectrum`, one-bounded weights)

Paper, proof of Theorem `d:weight-spectrum`, subsection "Restoring the twist and allowing
general bounds", first paragraph:

"In the common model at `c = 1`, `SZ = exp(iτ/x) Z`, `|Z| = 1`. [...] The original coordinate is
`ZA`. The conditional expectation of `conj(A°) S^h A°` given `x` is zero, because its integrals
over every initial height interval vanish by Proposition d:projected-flatness. Multiplying by
`exp(ihτ/x)` proves that `ZA°` has zero nonzero Fourier coefficients and thus constant spectral
density. Write `𝓡A = ∑_α A_α` orthogonally. The spectral measure of `ZA_α` is the image of
`|A_α|² dη_1` by `(x, …) ↦ α + τ/(2πx) (mod 1)`. If `τ = 0` it is an atom at `α`. If `τ ≠ 0` it
is absolutely continuous [...]. The subspace of vectors whose spectral measures are dominated by
Haar measure plus a finite measure charging every rational point is closed [...]. It contains
`ZA°` and every `ZA_α`, hence `ZA`. This proves Theorem d:weight-spectrum for one-bounded
weights on initial intervals."

The model is described by `IsTwistModel` (probability space, invertible step `S`, invariant
height `x` with absolutely continuous law carried by `x > 0`, bounded `A`, unimodular `Z` with
`Z ∘ S = exp(iτ/x) Z`), and Proposition d:projected-flatness in the model by `ProjectedFlat`
(`E[1_{x ≤ c} conj(A°) S^h A°] = 0` for `h ≥ 1`, `c > 0`, `A° = A − 𝓡A`). The finite sums of
eigenvectors replace the orthogonal series `∑_α A_α`. The existence of the model with flatness
and with the correlations of the original coordinate is `OneBoundedCommonModel`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology Real
open scoped BigOperators ComplexConjugate InnerProductSpace

/-- The common model at height one with its phase coordinate (paper: "A common model and removal
of a moving twist", equation (d:phase-coordinate)). -/
structure IsTwistModel {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (S : Ω → Ω)
    (x : Ω → ℝ) (A Z : Ω → ℂ) (τ : ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  mp : MeasurePreserving S μ μ
  meas_x : Measurable x
  x_inv : ∀ ω, x (S ω) = x ω
  x_pos : ∀ᵐ ω ∂μ, 0 < x ω
  x_ac : μ.map x ≪ volume
  meas_A : Measurable A
  norm_A : ∀ ω, ‖A ω‖ ≤ 1
  meas_Z : Measurable Z
  norm_Z : ∀ ω, ‖Z ω‖ = 1
  twist : ∀ᵐ ω ∂μ, Z (S ω) = Complex.exp (((τ / x ω : ℝ) : ℂ) * Complex.I) * Z ω

namespace IsTwistModel

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {S : Ω → Ω} {x : Ω → ℝ}
  {A Z : Ω → ℂ} {τ : ℝ}

theorem memLp_A (h : IsTwistModel μ S x A Z τ) : MemLp A 2 μ := by
  haveI := h.prob
  exact MemLp.of_bound h.meas_A.aestronglyMeasurable 1 (Eventually.of_forall h.norm_A)

/-- The projected coordinate `A° = A − 𝓡A`. -/
def projCoord (h : IsTwistModel μ S x A Z τ) : Lp ℂ 2 μ :=
  h.memLp_A.toLp A - rationalProjection (koopman h.mp) (h.memLp_A.toLp A)

/-- Proposition d:projected-flatness in the model at height one:
`E[1_{x ≤ c} conj(A°) S^h A°] = 0` for every `h ≥ 1` and `c > 0`. -/
def ProjectedFlat (h : IsTwistModel μ S x A Z τ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ c : ℝ, 0 < c →
    ∫ ω in x ⁻¹' Set.Iic c, conj (h.projCoord ω) * h.projCoord (S^[k] ω) ∂μ = 0

theorem x_iterate (h : IsTwistModel μ S x A Z τ) (n : ℕ) (ω : Ω) : x (S^[n] ω) = x ω := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', h.x_inv, ih]

/-- `Z ∘ S^n = exp(inτ/x) Z`. -/
theorem twist_iterate (h : IsTwistModel μ S x A Z τ) (n : ℕ) :
    ∀ᵐ ω ∂μ, Z (S^[n] ω) = Complex.exp ((((n : ℝ) * (τ / x ω) : ℝ) : ℂ) * Complex.I) * Z ω := by
  induction n with
  | zero => exact Eventually.of_forall fun ω => by simp
  | succ n ih =>
    have hstep := (h.mp.iterate n).quasiMeasurePreserving.ae h.twist
    filter_upwards [ih, hstep] with ω h1 h2
    rw [Function.iterate_succ_apply', h2, h1, h.x_iterate, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring

/-! ### Multiplication by the phase -/

theorem memLp_mulZ (h : IsTwistModel μ S x A Z τ) (w : Lp ℂ 2 μ) :
    MemLp (fun ω => Z ω * w ω) 2 μ :=
  (Lp.memLp w).of_le (h.meas_Z.aestronglyMeasurable.mul (Lp.aestronglyMeasurable w))
    (Eventually.of_forall fun ω => by rw [norm_mul, h.norm_Z, one_mul])

/-- `w ↦ Z w` on `L²`. -/
def mulZ (h : IsTwistModel μ S x A Z τ) (w : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (h.memLp_mulZ w).toLp _

theorem norm_mulZ (h : IsTwistModel μ S x A Z τ) (w : Lp ℂ 2 μ) : ‖h.mulZ w‖ = ‖w‖ := by
  have h1 : ‖h.mulZ w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [mulZ, norm_toLp_sq, ← Lp.toLp_coeFn w (Lp.memLp w), norm_toLp_sq]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [norm_mul, h.norm_Z, one_mul]
    rw [Lp.toLp_coeFn w (Lp.memLp w)]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1

theorem mulZ_zero (h : IsTwistModel μ S x A Z τ) : h.mulZ 0 = 0 :=
  norm_eq_zero.mp (by rw [h.norm_mulZ, norm_zero])

theorem mulZ_add (h : IsTwistModel μ S x A Z τ) (v w : Lp ℂ 2 μ) :
    h.mulZ (v + w) = h.mulZ v + h.mulZ w := by
  rw [mulZ, mulZ, mulZ, ← MemLp.toLp_add (h.memLp_mulZ v) (h.memLp_mulZ w)]
  refine MemLp.toLp_congr _ _ ?_
  filter_upwards [Lp.coeFn_add v w] with ω hω
  rw [hω, Pi.add_apply, mul_add, Pi.add_apply]

theorem mulZ_smul (h : IsTwistModel μ S x A Z τ) (c : ℂ) (w : Lp ℂ 2 μ) :
    h.mulZ (c • w) = c • h.mulZ w := by
  rw [mulZ, mulZ, ← MemLp.toLp_const_smul c (h.memLp_mulZ w)]
  refine MemLp.toLp_congr _ _ ?_
  filter_upwards [Lp.coeFn_smul c w] with ω hω
  rw [hω, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

theorem mulZ_sub (h : IsTwistModel μ S x A Z τ) (v w : Lp ℂ 2 μ) :
    h.mulZ (v - w) = h.mulZ v - h.mulZ w := by
  have e := h.mulZ_add (v - w) w
  rw [sub_add_cancel] at e
  rw [e, add_sub_cancel_right]

/-! ### `Z A°` has Lebesgue spectrum -/

theorem hasACRat_mulZ_projCoord (h : IsTwistModel μ S x A Z τ) (hflat : h.ProjectedFlat) :
    HasACRat (koopman h.mp) (h.mulZ h.projCoord) := by
  haveI := h.prob
  set a := h.projCoord with hadef
  set v := h.mulZ a with hvdef
  have ham : Measurable (a : Ω → ℂ) := (Lp.stronglyMeasurable a).measurable
  have hcorr : ∀ k : ℕ, 1 ≤ k → ⟪v, (⇑(koopman h.mp))^[k] v⟫_ℂ = 0 := by
    intro k hk
    rw [hvdef, mulZ, inner_toLp_koopman_iterate]
    set G : Ω → ℂ := fun ω => conj (a ω) * a (S^[k] ω) with hGdef
    have hSk : Measurable (S^[k]) := (h.mp.iterate k).measurable
    have hGm : Measurable G := (Complex.continuous_conj.measurable.comp ham).mul (ham.comp hSk)
    have hG : Integrable G μ := by
      have h1 : MemLp (fun ω => conj (a ω)) 2 μ := (Lp.memLp a).star
      have h2 : MemLp (fun ω => a (S^[k] ω)) 2 μ :=
        (Lp.memLp a).comp_measurePreserving (h.mp.iterate k)
      exact h1.integrable_mul h2
    have hIic : ∀ c : ℝ, ∫ ω in x ⁻¹' Set.Iic c, G ω ∂μ = 0 := by
      intro c
      rcases lt_or_ge 0 c with hc | hc
      · exact hflat k hk c hc
      · have hnull : μ (x ⁻¹' Set.Iic c) = 0 :=
          measure_mono_null (fun ω (hω : x ω ≤ c) => show ¬ 0 < x ω from
            not_lt.mpr (hω.trans hc)) (ae_iff.mp h.x_pos)
        exact setIntegral_measure_zero _ hnull
    set φ : ℝ → ℂ := fun t => Complex.exp ((((k : ℝ) * (τ / t) : ℝ) : ℂ) * Complex.I) with hφdef
    have hφm : Measurable φ :=
      ((Complex.measurable_ofReal.comp (measurable_const.mul
        (measurable_const.div measurable_id))).mul_const _).cexp
    have hφb : ∀ t, ‖φ t‖ ≤ 1 := fun t => by
      rw [hφdef, Complex.norm_exp_ofReal_mul_I]
    have hzero := integral_comp_mul_eq_zero_of_Iic h.meas_x hGm hG hIic hφm hφb
    rw [← hzero]
    refine integral_congr_ae ?_
    filter_upwards [h.twist_iterate k] with ω hω
    rw [hω, map_mul]
    have hz : conj (Z ω) * Z ω = 1 := by
      rw [Complex.conj_mul', h.norm_Z]; simp
    simp only [hGdef, hφdef]
    calc conj (Z ω) * conj (a ω) *
          (Complex.exp ((((k : ℝ) * (τ / x ω) : ℝ) : ℂ) * Complex.I) * Z ω * a (S^[k] ω))
        = Complex.exp ((((k : ℝ) * (τ / x ω) : ℝ) : ℂ) * Complex.I) *
            (conj (a ω) * a (S^[k] ω)) * (conj (Z ω) * Z ω) := by ring
      _ = _ := by rw [hz, mul_one]
  refine ⟨(‖v‖ ^ 2).toNNReal • (volume : Measure Circle1), ⟨inferInstance, fun n => ?_⟩,
    fun E _ h0 _ => by rw [Measure.smul_apply, h0, smul_zero]⟩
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
  · rw [integral_fourier_volume (by exact_mod_cast hn.ne'), smul_zero, hcorr n hn]

/-! ### Eigenvectors: rotated images of the height law -/

/-- The map `t ↦ q + τ/(2πt) mod 1`. -/
def twistMap (q τ : ℝ) (t : ℝ) : Circle1 := ((q + τ / (2 * π * t) : ℝ) : Circle1)

theorem fourier_twistMap (q τ t : ℝ) (n : ℕ) :
    fourier (n : ℤ) (twistMap q τ t) =
      fourier (n : ℤ) ((q : ℝ) : Circle1) *
        Complex.exp ((((n : ℝ) * (τ / t) : ℝ) : ℂ) * Complex.I) := by
  rw [twistMap, fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add]
  congr 1
  have e : τ / (2 * π * t) = τ / t / (2 * π) := by rw [div_div, mul_comm t]
  rw [e]
  push_cast
  field_simp

theorem hasACRat_mulZ_eigen (h : IsTwistModel μ S x A Z τ) {w : Lp ℂ 2 μ}
    (hw : w ∈ rationalEigenvectors (koopman h.mp)) : HasACRat (koopman h.mp) (h.mulZ w) := by
  haveI := h.prob
  obtain ⟨α, ⟨q, rfl⟩, hα⟩ := hw
  set U := koopman h.mp with hU
  -- iterates of the eigenvector
  have hpow : ∀ n : ℕ, (⇑U)^[n] w = fourier (n : ℤ) (((q : ℝ) : Circle1)) • w := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, map_smul, hα, smul_smul]
      congr 1
      rw [fourier_coe_apply, fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add]
      congr 1
      push_cast
      ring
  have hwS : ∀ n : ℕ, ∀ᵐ ω ∂μ, w (S^[n] ω) = fourier (n : ℤ) (((q : ℝ) : Circle1)) * w ω := by
    intro n
    have a1 := koopman_iterate_ae_Lp h.mp w n
    rw [hpow n] at a1
    filter_upwards [a1, Lp.coeFn_smul (fourier (n : ℤ) (((q : ℝ) : Circle1))) w] with ω h1 h2
    rw [← Function.comp_apply (f := (w : Ω → ℂ)), ← h1, h2, Pi.smul_apply, smul_eq_mul]
  -- the spectral measure
  set d : Ω → NNReal := fun ω => ‖w ω‖₊ ^ 2 with hddef
  have hdm : Measurable d := ((Lp.stronglyMeasurable w).measurable.nnnorm).pow_const 2
  have hdint : Integrable (fun ω => ‖w ω‖ ^ 2) μ := (Lp.memLp w).integrable_norm_pow two_ne_zero
  have hlin : ∫⁻ ω, (d ω : ENNReal) ∂μ ≠ ⊤ := by
    have := hdint.lintegral_lt_top
    refine ne_of_lt (lt_of_le_of_lt (le_of_eq ?_) this)
    refine lintegral_congr fun ω => ?_
    simp only [hddef, ENNReal.coe_pow]
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
    rfl
  haveI : IsFiniteMeasure (μ.withDensity fun ω => (d ω : ENNReal)) :=
    isFiniteMeasure_withDensity hlin
  set ρ := (μ.withDensity fun ω => (d ω : ENNReal)).map x with hρdef
  have hρac : ρ ≪ volume :=
    ((withDensity_absolutelyContinuous μ _).map h.meas_x).trans h.x_ac
  have hρpos : ρ (Set.Iic 0) = 0 := by
    rw [hρdef, Measure.map_apply h.meas_x measurableSet_Iic]
    exact withDensity_absolutelyContinuous μ _ (measure_mono_null
      (fun ω (hω : x ω ≤ 0) => show ¬ 0 < x ω from not_lt.mpr hω) (ae_iff.mp h.x_pos))
  have hmeasT : Measurable (twistMap (q : ℝ) τ) := measurable_twistMap _ _
  refine ⟨ρ.map (twistMap (q : ℝ) τ), ⟨inferInstance, fun n => ?_⟩, acRat_map_twist hρac hρpos τ q⟩
  rw [integral_map hmeasT.aemeasurable (fourier _).continuous.aestronglyMeasurable,
    hρdef, integral_map h.meas_x.aemeasurable
      ((fourier _).continuous.comp_aestronglyMeasurable hmeasT.aemeasurable.aestronglyMeasurable),
    integral_withDensity_eq_integral_smul hdm]
  rw [mulZ, inner_toLp_koopman_iterate]
  simp only [fourier_twistMap]
  refine integral_congr_ae ?_
  filter_upwards [h.twist_iterate n, hwS n] with ω h1 h2
  rw [h1, h2, map_mul]
  have hz : conj (Z ω) * Z ω = 1 := by
    rw [Complex.conj_mul', h.norm_Z]; simp
  have hw2 : conj (w ω) * w ω = ((‖w ω‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul']; push_cast; rfl
  rw [NNReal.smul_def, Complex.real_smul]
  simp only [hddef, NNReal.coe_pow, coe_nnnorm]
  calc ((‖w ω‖ ^ 2 : ℝ) : ℂ) * (fourier (n : ℤ) (((q : ℝ) : Circle1)) *
        Complex.exp ((((n : ℝ) * (τ / x ω) : ℝ) : ℂ) * Complex.I))
      = fourier (n : ℤ) (((q : ℝ) : Circle1)) *
          Complex.exp ((((n : ℝ) * (τ / x ω) : ℝ) : ℂ) * Complex.I) * (conj (w ω) * w ω) *
          (conj (Z ω) * Z ω) := by rw [hw2, hz]; push_cast; ring
    _ = conj (Z ω) * conj (w ω) * (Complex.exp ((((n : ℝ) * (τ / x ω) : ℝ) : ℂ) *
          Complex.I) * Z ω * (fourier (n : ℤ) (((q : ℝ) : Circle1)) * w ω)) := by ring

/-- The span of the rational eigenvectors, multiplied by `Z`, stays in the class. -/
theorem hasACRat_mulZ_of_mem_span (hH : MorphicInputs.HerglotzIsometry)
    (hD : MorphicInputs.SpectralDomination) (h : IsTwistModel μ S x A Z τ) {w : Lp ℂ 2 μ}
    (hw : w ∈ Submodule.span ℂ (rationalEigenvectors (koopman h.mp))) :
    HasACRat (koopman h.mp) (h.mulZ w) := by
  induction hw using Submodule.span_induction with
  | mem v hv => exact h.hasACRat_mulZ_eigen hv
  | zero => rw [h.mulZ_zero]; exact hasACRat_zero _
  | add v w _ _ hv hw => rw [h.mulZ_add]; exact hv.add hH hD hw
  | smul c v _ hv => rw [h.mulZ_smul]; exact hv.smul c

/-- Closedness: the closed span, multiplied by `Z`, stays in the class. -/
theorem hasACRat_mulZ_of_mem_eigenspan (hH : MorphicInputs.HerglotzIsometry)
    (hD : MorphicInputs.SpectralDomination) (h : IsTwistModel μ S x A Z τ) {w : Lp ℂ 2 μ}
    (hw : w ∈ rationalEigenspan (koopman h.mp)) : HasACRat (koopman h.mp) (h.mulZ w) := by
  obtain ⟨σ, hσ⟩ := hH _ (koopman h.mp) (h.mulZ w)
  refine ⟨σ, hσ, fun E hE h0 hd => ?_⟩
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
  have hε' : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
  rw [rationalEigenspan, ← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hw
  set δ : ℝ := min 1 ((ε : ℝ) / 2) with hδdef
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨w', hw', hdist⟩ := Metric.mem_closure_iff.mp hw δ hδ
  have hnear := hσ.measure_le_of_near hH hD (h.hasACRat_mulZ_of_mem_span hH hD hw') hE h0 hd
  rw [← h.mulZ_sub, h.norm_mulZ, ← dist_eq_norm] at hnear
  have hd1 : dist w w' ≤ 1 := hdist.le.trans (min_le_left _ _)
  have hd2 : dist w w' ≤ (ε : ℝ) / 2 := hdist.le.trans (min_le_right _ _)
  have hsq : 2 * dist w w' ^ 2 ≤ (ε : ℝ) := by nlinarith [dist_nonneg (x := w) (y := w')]
  calc σ E ≤ ENNReal.ofReal (2 * dist w w' ^ 2) := hnear
    _ ≤ ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_le_ofReal hsq
    _ = 0 + ((ε : NNReal) : ENNReal) := by rw [ENNReal.ofReal_coe_nnreal, zero_add]

/-- Restoring the twist: `ZA` has spectral measure in the class. -/
theorem hasACRat_ZA (hH : MorphicInputs.HerglotzIsometry)
    (hD : MorphicInputs.SpectralDomination) (h : IsTwistModel μ S x A Z τ)
    (hflat : h.ProjectedFlat) (hZA : MemLp (fun ω => Z ω * A ω) 2 μ) :
    HasACRat (koopman h.mp) (hZA.toLp fun ω => Z ω * A ω) := by
  have e1 : hZA.toLp (fun ω => Z ω * A ω) = h.mulZ (h.memLp_A.toLp A) := by
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [MemLp.coeFn_toLp h.memLp_A] with ω hω
    rw [hω]
  have e2 : h.memLp_A.toLp A = h.projCoord +
      rationalProjection (koopman h.mp) (h.memLp_A.toLp A) := by
    rw [projCoord, sub_add_cancel]
  rw [e1, e2, h.mulZ_add]
  refine (h.hasACRat_mulZ_projCoord hflat).add hH hD ?_
  exact h.hasACRat_mulZ_of_mem_eigenspan hH hD
    (Submodule.starProjection_apply_mem _ _)

end IsTwistModel

/-! ### The one-bounded case from the common model -/

/-- Statement, proved (`oneBoundedCommonModel_of` in `CommonModelAssembly.lean`) from the choice
of twists `TwistChoice` and Proposition d:projected-flatness `ProjectedFlatnessModel`.
Paper, proof of d:weight-spectrum for one-bounded weights: the common model
at height one ("A common model and removal of a moving twist": normalized samples with height,
residues and affine arrays, twist `t_j`, `a_j = u_j n^{-it_j}`, `τ = lim t_j/N_j`, invariance,
absolutely continuous height law, (d:phase-coordinate)) together with Proposition
d:projected-flatness transported to height one (`R_c` commutes with height restriction), and the
identification of the original coordinate with `ZA` (equality of all autocorrelations). -/
def OneBoundedCommonModel : Prop :=
  ∀ (N : ℕ → ℕ) (u : ℕ → ℕ → ℂ), Tendsto N atTop atTop →
    (∀ j n, ‖u j n‖ ≤ 1) → (∀ j, CoprimeMultiplicative (u j)) →
    ∀ η : Measure Seq2, IsWeightLimit (fun _ => 1) N u η → MeasurePreserving shift2 η η →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (S : Ω → Ω) (x : Ω → ℝ)
        (A Z : Ω → ℂ) (τ : ℝ) (h : IsTwistModel μ S x A Z τ),
        h.ProjectedFlat ∧ ∀ n : ℕ, ∫ y, conj (y 0) * y n ∂η =
          ∫ ω, conj (Z ω * A ω) * (Z (S^[n] ω) * A (S^[n] ω)) ∂μ

/-- Paper: d:weight-spectrum for one-bounded weights on initial intervals, from the common model
with projected flatness ("Restoring the twist"). This proves
`WeightSpectrumOneBounded` from `OneBoundedCommonModel`. -/
theorem weightSpectrumOneBounded_of (hH : MorphicInputs.HerglotzIsometry)
    (hD : MorphicInputs.SpectralDomination) (hM : OneBoundedCommonModel) :
    WeightSpectrumOneBounded := by
  intro N u hN hb hu η hη hS hB
  obtain ⟨Ω, _, μ, S, x, A, Z, τ, h, hflat, hcorr⟩ := hM N u hN hb hu η hη hS
  haveI := h.prob
  have hZA : MemLp (fun ω => Z ω * A ω) 2 μ :=
    MemLp.of_bound (h.meas_Z.mul h.meas_A).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by rw [norm_mul, h.norm_Z, one_mul]; exact h.norm_A ω)
  obtain ⟨σ, hσ, hr⟩ := h.hasACRat_ZA hH hD hflat hZA
  have hσB : IsSpectralMeasure (koopman hS) (hB.toLp coord0) σ := by
    refine ⟨hσ.1, fun n => ?_⟩
    rw [hσ.2 n, inner_toLp_koopman_iterate, inner_coord0_koopman_iterate, hcorr n]
  obtain ⟨σac, σr, hdec, hac, hr'⟩ := hr.decomp
  refine ⟨σac, σr, ?_, hac, hr'⟩
  rw [← hdec]
  exact hσB

end
end GelfondSarnak.Morphic
