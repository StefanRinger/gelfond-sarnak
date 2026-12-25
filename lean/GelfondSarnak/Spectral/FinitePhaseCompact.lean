import GelfondSarnak.Spectral.PositiveCesaro
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-!
# The compact positive polynomial set in scalar strictness

For a fixed finite orthogonal family of unit phases, the coefficient of
a nonnegative real polynomial is its actual Fourier projection and is
bounded by its integral. A common integral bound therefore puts all such
polynomials in the image of a compact coefficient ball. Intersecting with
pointwise nonnegativity and the original mass interval gives the concrete
compact convex set required by the Cesaro fixed-point argument.

The derivation of a common finite frequency family from an expanding
transfer operator is a separate input and is not asserted here.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators ComplexConjugate Topology

variable {ι X : Type*} [Fintype ι] [DecidableEq ι]
variable [TopologicalSpace X] [CompactSpace X]

/-- Paper: e:scalar. Synthesis in the original continuous-function
space from one finite coefficient vector and one fixed phase family. -/
def finitePhaseSynthesis (χ : ι → C(X, ℂ)) : (ι → ℂ) →L[ℂ] C(X, ℂ) where
  toFun c := ∑ i, c i • χ i
  map_add' c d := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a c := by simp [Pi.smul_apply, smul_smul, Finset.smul_sum]
  cont := continuous_finsetSum Finset.univ
    (fun i _ => (continuous_apply i).smul continuous_const)

/-- Paper: e:scalar. Finite phase synthesis evaluates to the original
finite trigonometric sum at every point. -/
theorem finitePhaseSynthesis_apply (χ : ι → C(X, ℂ)) (c : ι → ℂ) (x : X) :
    finitePhaseSynthesis χ c x = ∑ i, c i * χ i x := by
  simp [finitePhaseSynthesis, ContinuousMap.sum_apply, ContinuousMap.smul_apply]

variable [MeasurableSpace X] [BorelSpace X]
variable (μ : Measure X) [IsFiniteMeasure μ]

private theorem phase_integrable (f : C(X, ℂ)) : Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Paper: e:scalar. Orthogonality recovers every actual coefficient
as the integral of the original polynomial against the conjugate phase. -/
theorem finitePhase_coefficient_integral (χ : ι → C(X, ℂ))
    (horth : ∀ i j, (∫ x, χ j x * conj (χ i x) ∂μ) = if j = i then 1 else 0)
    (c : ι → ℂ) (i : ι) :
    (∫ x, finitePhaseSynthesis χ c x * conj (χ i x) ∂μ) = c i := by
  classical
  simp_rw [finitePhaseSynthesis_apply, Finset.sum_mul]
  rw [integral_finsetSum Finset.univ]
  · simp_rw [mul_assoc, integral_const_mul, horth]
    simp
  · intro j _
    exact ((continuous_const.mul (χ j).continuous).mul
      (Complex.continuous_conj.comp (χ i).continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)

/-- Paper: e:scalar. Every coefficient of a nonnegative real phase
polynomial is bounded by its actual integral, with no coefficient bound
assumed in the hypotheses. -/
theorem finitePhase_coefficient_le_integral (χ : ι → C(X, ℂ))
    (horth : ∀ i j, (∫ x, χ j x * conj (χ i x) ∂μ) = if j = i then 1 else 0)
    (hunit : ∀ i x, ‖χ i x‖ = 1) (c : ι → ℂ)
    (hreal : ∀ x, (finitePhaseSynthesis χ c x).im = 0)
    (hnonneg : ∀ x, 0 ≤ (finitePhaseSynthesis χ c x).re) (i : ι) :
    ‖c i‖ ≤ ∫ x, (finitePhaseSynthesis χ c x).re ∂μ := by
  calc
    ‖c i‖ = ‖∫ x, finitePhaseSynthesis χ c x * conj (χ i x) ∂μ‖ := by
      rw [finitePhase_coefficient_integral μ χ horth]
    _ ≤ ∫ x, ‖finitePhaseSynthesis χ c x * conj (χ i x)‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ = ∫ x, (finitePhaseSynthesis χ c x).re ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [norm_mul, Complex.norm_conj, hunit, mul_one,
        ← Complex.abs_re_eq_norm.mpr (hreal x), abs_of_nonneg (hnonneg x)]

/-- Paper: e:scalar. A bounded ball of finite coefficients has compact
image in the uniform norm of the actual continuous phase polynomials. -/
theorem isCompact_finitePhase_ball (χ : ι → C(X, ℂ)) (C : ℝ) :
    IsCompact (finitePhaseSynthesis χ '' Metric.closedBall (0 : ι → ℂ) C) :=
  (isCompact_closedBall (0 : ι → ℂ) C).image (finitePhaseSynthesis χ).continuous

/-- Paper: e:scalar. The same coefficient-ball image is convex over
the real scalars used in positive transfer and Cesaro averaging. -/
theorem convex_finitePhase_ball (χ : ι → C(X, ℂ)) (C : ℝ) :
    Convex ℝ (finitePhaseSynthesis χ '' Metric.closedBall (0 : ι → ℂ) C) :=
  (convex_closedBall (0 : ι → ℂ) C).linear_image
    ((finitePhaseSynthesis χ).restrictScalars ℝ).toLinearMap

private theorem continuous_phase_real_integral :
    Continuous (fun h : C(X, ℂ) => ∫ x, (h x).re ∂μ) := by
  have hi : Continuous (fun h : C(X, ℂ) => ∫ x, h x ∂μ) := by
    have hc : Continuous (fun h : C(X, ℂ) =>
        ∫ x, (ContinuousMap.toLp 1 μ ℂ h) x ∂μ) :=
      continuous_integral.comp (ContinuousMap.toLp (E := ℂ) 1 μ ℂ).continuous
    convert hc using 1
    ext h
    exact (integral_congr_ae (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) μ h)).symm
  have h := Complex.continuous_re.comp hi
  convert h using 1
  ext f
  exact integral_re (phase_integrable μ f)

/-- Paper: e:scalar. The nonnegative real functions whose actual
integrals lie in the original fixed interval, in the same ambient
continuous-function space as the transfer operator. -/
def positivePhaseMassSlice (δ C : ℝ) : Set C(X, ℂ) :=
  {h | (∀ x, (h x).im = 0 ∧ 0 ≤ (h x).re) ∧
    δ ≤ ∫ x, (h x).re ∂μ ∧ (∫ x, (h x).re ∂μ) ≤ C}

/-- Paper: e:scalar. Pointwise real nonnegativity and both original
integral bounds define a closed constraint set for uniform convergence. -/
theorem isClosed_positivePhaseMassSlice (δ C : ℝ) :
    IsClosed (positivePhaseMassSlice μ δ C) := by
  have hp : IsClosed {h : C(X, ℂ) | ∀ x, (h x).im = 0 ∧ 0 ≤ (h x).re} := by
    simp only [Set.setOf_forall]
    apply isClosed_iInter
    intro x
    exact (isClosed_eq (Complex.continuous_im.comp (continuous_eval_const x))
      continuous_const).inter
      (isClosed_le continuous_const (Complex.continuous_re.comp (continuous_eval_const x)))
  exact hp.inter ((isClosed_le continuous_const (continuous_phase_real_integral μ)).inter
    (isClosed_le (continuous_phase_real_integral μ) continuous_const))

/-- Paper: e:scalar. Nonnegativity and the original mass interval are
preserved by real convex combinations of continuous functions. -/
theorem convex_positivePhaseMassSlice (δ C : ℝ) :
    Convex ℝ (positivePhaseMassSlice μ δ C) := by
  intro f hf g hg a b ha hb hab
  rcases hf with ⟨hfpos, hflo, hfhi⟩
  rcases hg with ⟨hgpos, hglo, hghi⟩
  have hmean : (∫ x, ((a • f + b • g) x).re ∂μ) =
      a * (∫ x, (f x).re ∂μ) + b * (∫ x, (g x).re ∂μ) := by
    have hfi : Integrable (fun x => (f x).re) μ :=
      (Complex.continuous_re.comp f.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hgi : Integrable (fun x => (g x).re) μ :=
      (Complex.continuous_re.comp g.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, Complex.add_re,
      Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    rw [integral_add (hfi.const_mul a) (hgi.const_mul b), integral_const_mul,
      integral_const_mul]
  refine ⟨?_, ?_, ?_⟩
  · intro x
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, Complex.add_re,
      Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    constructor
    · simp only [(hfpos x).1, (hgpos x).1, mul_zero, add_zero]
    · exact add_nonneg (mul_nonneg ha (hfpos x).2) (mul_nonneg hb (hgpos x).2)
  · rw [hmean]
    calc
      δ = a * δ + b * δ := by rw [← add_mul, hab, one_mul]
      _ ≤ a * (∫ x, (f x).re ∂μ) + b * (∫ x, (g x).re ∂μ) :=
        add_le_add (mul_le_mul_of_nonneg_left hflo ha) (mul_le_mul_of_nonneg_left hglo hb)
  · rw [hmean]
    calc
      a * (∫ x, (f x).re ∂μ) + b * (∫ x, (g x).re ∂μ) ≤ a * C + b * C :=
        add_le_add (mul_le_mul_of_nonneg_left hfhi ha) (mul_le_mul_of_nonneg_left hghi hb)
      _ = C := by rw [← add_mul, hab, one_mul]

/-- Paper: e:scalar. A common finite orthogonal phase family and the
actual nonnegative mass bounds produce one compact convex polynomial set
containing every eligible polynomial; compactness is a conclusion here. -/
theorem finitePhase_compact_positive_set (χ : ι → C(X, ℂ))
    (horth : ∀ i j, (∫ x, χ j x * conj (χ i x) ∂μ) = if j = i then 1 else 0)
    (hunit : ∀ i x, ‖χ i x‖ = 1) (δ C : ℝ) (hC : 0 ≤ C) :
    ∃ K : Set C(X, ℂ), IsCompact K ∧ Convex ℝ K ∧
      (∀ c : ι → ℂ, finitePhaseSynthesis χ c ∈ positivePhaseMassSlice μ δ C →
        finitePhaseSynthesis χ c ∈ K) ∧
      K ⊆ positivePhaseMassSlice μ δ C ∧
      (∀ h ∈ K, ∃ c : ι → ℂ, h = finitePhaseSynthesis χ c) := by
  let K := (finitePhaseSynthesis χ '' Metric.closedBall (0 : ι → ℂ) C) ∩
    positivePhaseMassSlice μ δ C
  refine ⟨K, (isCompact_finitePhase_ball χ C).inter_right
    (isClosed_positivePhaseMassSlice μ δ C),
    (convex_finitePhase_ball χ C).inter (convex_positivePhaseMassSlice μ δ C),
    ?_, Set.inter_subset_right, ?_⟩
  · intro c hc
    refine ⟨⟨c, ?_, rfl⟩, hc⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hC]
    intro i
    exact (finitePhase_coefficient_le_integral μ χ horth hunit c
      (fun x => (hc.1 x).1) (fun x => (hc.1 x).2) i).trans hc.2.2
  · rintro h ⟨⟨c, _, hc⟩, _⟩
    exact ⟨c, hc.symm⟩

/-- Paper: e:scalar. A positive transfer orbit with one finite
orthogonal phase family and the original two-sided mass bounds has an
actual nonzero polynomial fixed point in the same phase family. The
compact convex constraint set is constructed, not assumed. -/
theorem finitePhase_positive_transfer_fixed_point (χ : ι → C(X, ℂ))
    (horth : ∀ i j, (∫ x, χ j x * conj (χ i x) ∂μ) = if j = i then 1 else 0)
    (hunit : ∀ i x, ‖χ i x‖ = 1)
    (T : C(X, ℂ) →L[ℝ] C(X, ℂ)) (h₀ : C(X, ℂ))
    (δ C : ℝ) (hδ : 0 < δ) (hC : 0 ≤ C)
    (horbit : ∀ n : ℕ, ∃ c : ι → ℂ,
      (T : C(X, ℂ) → C(X, ℂ))^[n] h₀ = finitePhaseSynthesis χ c)
    (hmass : ∀ n : ℕ,
      (T : C(X, ℂ) → C(X, ℂ))^[n] h₀ ∈ positivePhaseMassSlice μ δ C) :
    ∃ h : C(X, ℂ), T h = h ∧ h ≠ 0 ∧
      h ∈ positivePhaseMassSlice μ δ C ∧ ∃ c : ι → ℂ, h = finitePhaseSynthesis χ c := by
  obtain ⟨K, hKcompact, hKconvex, hcontains, hslice, hphase⟩ :=
    finitePhase_compact_positive_set μ χ horth hunit δ C hC
  have horbitK (n : ℕ) : (T : C(X, ℂ) → C(X, ℂ))^[n] h₀ ∈ K := by
    obtain ⟨c, hc⟩ := horbit n
    rw [hc]
    exact hcontains c (hc ▸ hmass n)
  obtain ⟨h, hh, hfixed⟩ :=
    compact_convex_operator_fixed_point T h₀ hKcompact hKconvex horbitK
  refine ⟨h, hfixed, ?_, hslice hh, hphase h hh⟩
  intro hz
  have hlo := (hslice hh).2.1
  rw [hz] at hlo
  simp only [ContinuousMap.zero_apply, Complex.zero_re, integral_zero] at hlo
  exact (not_le_of_gt hδ) hlo

end GelfondSarnak.Spectral
