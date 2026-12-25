import GelfondSarnak.Spectral.PositiveCesaro
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# The positive mass input in scalar strictness

Jensen's inequality is applied to the logarithm of the actual weighted
orbit product. Invariance of the measure evaluates its logarithmic mean.
If the proposed strict logarithmic inequality fails, the normalized
products have the common positive lower bound `exp (integral (log h0))`.

Logarithmic integrability and almost everywhere nonvanishing are explicit
hypotheses. Their derivation for nonzero trigonometric polynomials, and
the identification with the actual transfer iterates, remain separate
parts of the scalar strictness proof.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators Topology

/-- Paper: e:scalar. The original weighted squared-modulus product
along an actual orbit, before division by the Perron growth. -/
def scalarOrbitWeight {X : Type*} (A : X → X) (D : X → ℂ)
    (h₀ : X → ℝ) (n : ℕ) (x : X) : ℝ :=
  h₀ x * ∏ j ∈ Finset.range n, ‖D (A^[j] x)‖ ^ 2

/-- Paper: e:scalar. The sum of the real logarithms of the original
orbit factors. It is exponentiated only where those factors are positive. -/
def scalarOrbitLogWeight {X : Type*} (A : X → X) (D : X → ℂ)
    (h₀ : X → ℝ) (n : ℕ) (x : X) : ℝ :=
  Real.log (h₀ x) + 2 * ∑ j ∈ Finset.range n, Real.log ‖D (A^[j] x)‖

/-- Paper: e:scalar. Continuous original orbit factors have a
continuous weighted product, including at their zeros. -/
theorem continuous_scalarOrbitWeight {X : Type*} [TopologicalSpace X]
    (A : X → X) (D : X → ℂ) (h₀ : X → ℝ)
    (hA : Continuous A) (hD : Continuous D) (hh₀ : Continuous h₀) (n : ℕ) :
    Continuous (scalarOrbitWeight A D h₀ n) := by
  exact hh₀.mul (continuous_finsetProd (Finset.range n)
    (fun j _ => ((hD.comp (hA.iterate j)).norm.pow 2)))

/-- Paper: e:scalar. Integrable initial logarithms remain integrable
in every finite orbit log product under a measure-preserving map. -/
theorem integrable_scalarOrbitLogWeight {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (A : X → X) (D : X → ℂ) (h₀ : X → ℝ)
    (hA : MeasurePreserving A μ μ)
    (hlogD : Integrable (fun x => Real.log ‖D x‖) μ)
    (hlog₀ : Integrable (fun x => Real.log (h₀ x)) μ) (n : ℕ) :
    Integrable (scalarOrbitLogWeight A D h₀ n) μ := by
  have hcomp (j : ℕ) : Integrable (fun x => Real.log ‖D (A^[j] x)‖) μ :=
    (hA.iterate j).integrable_comp_of_integrable hlogD
  exact hlog₀.add ((integrable_finsetSum (Finset.range n) (fun j _ => hcomp j)).const_mul 2)

/-- Paper: e:scalar. Haar invariance, here stated as measure
preservation, evaluates the actual logarithmic orbit integral exactly. -/
theorem integral_scalarOrbitLogWeight {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (A : X → X) (D : X → ℂ) (h₀ : X → ℝ)
    (hA : MeasurePreserving A μ μ)
    (hlogD : Integrable (fun x => Real.log ‖D x‖) μ)
    (hlog₀ : Integrable (fun x => Real.log (h₀ x)) μ) (n : ℕ) :
    (∫ x, scalarOrbitLogWeight A D h₀ n x ∂μ) =
      (∫ x, Real.log (h₀ x) ∂μ) + 2 * n * ∫ x, Real.log ‖D x‖ ∂μ := by
  have hcomp (j : ℕ) : Integrable (fun x => Real.log ‖D (A^[j] x)‖) μ :=
    (hA.iterate j).integrable_comp_of_integrable hlogD
  have hsum : Integrable
      (fun x => ∑ j ∈ Finset.range n, Real.log ‖D (A^[j] x)‖) μ :=
    integrable_finsetSum (Finset.range n) (fun j _ => hcomp j)
  have htwosum : Integrable
      (fun x => 2 * ∑ j ∈ Finset.range n, Real.log ‖D (A^[j] x)‖) μ :=
    hsum.const_mul 2
  have hmean (j : ℕ) : (∫ x, Real.log ‖D (A^[j] x)‖ ∂μ) =
      ∫ x, Real.log ‖D x‖ ∂μ := by
    have hmeas : AEStronglyMeasurable (fun x => Real.log ‖D x‖)
        (Measure.map A^[j] μ) := by
      simpa only [(hA.iterate j).map_eq] using hlogD.aestronglyMeasurable
    have hm := (integral_map (hA.iterate j).measurable.aemeasurable hmeas).symm
    simpa only [(hA.iterate j).map_eq] using hm
  unfold scalarOrbitLogWeight
  rw [integral_add hlog₀ htwosum, integral_const_mul,
    integral_finsetSum (Finset.range n) (fun j _ => hcomp j)]
  simp_rw [hmean]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- Paper: e:scalar. Almost everywhere positivity of the initial
weight and nonvanishing of the original multiplier recover the actual
weighted product from its logarithmic orbit sum. No value is silently
assigned to a logarithmic singularity. -/
theorem scalarOrbitLogWeight_exp_ae {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (A : X → X) (D : X → ℂ) (h₀ : X → ℝ)
    (hA : MeasurePreserving A μ μ)
    (hD : ∀ᵐ x ∂μ, D x ≠ 0) (hh₀ : ∀ᵐ x ∂μ, 0 < h₀ x) (n : ℕ) :
    (fun x => Real.exp (scalarOrbitLogWeight A D h₀ n x)) =ᵐ[μ]
      scalarOrbitWeight A D h₀ n := by
  have hiter : ∀ᵐ x ∂μ, ∀ j : ℕ, D (A^[j] x) ≠ 0 :=
    ae_all_iff.mpr (fun j => (hA.iterate j).quasiMeasurePreserving.ae hD)
  filter_upwards [hh₀, hiter] with x hx₀ hxD
  unfold scalarOrbitLogWeight scalarOrbitWeight
  rw [Real.exp_add, Real.exp_log hx₀, Finset.mul_sum, Real.exp_sum]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [two_mul, Real.exp_add, Real.exp_log (norm_pos_iff.mpr (hxD j)), pow_two]

/-- Paper: e:scalar. Jensen's inequality gives the exponential lower
bound for the integral of the genuine weighted orbit product. -/
theorem scalarOrbitMass_jensen {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (A : X → X) (D : X → ℂ) (h₀ : X → ℝ)
    (hA : MeasurePreserving A μ μ)
    (hD : ∀ᵐ x ∂μ, D x ≠ 0) (hh₀ : ∀ᵐ x ∂μ, 0 < h₀ x)
    (hlogD : Integrable (fun x => Real.log ‖D x‖) μ)
    (hlog₀ : Integrable (fun x => Real.log (h₀ x)) μ)
    (n : ℕ) (hweight : Integrable (scalarOrbitWeight A D h₀ n) μ) :
    Real.exp ((∫ x, Real.log (h₀ x) ∂μ) +
      2 * n * ∫ x, Real.log ‖D x‖ ∂μ) ≤ ∫ x, scalarOrbitWeight A D h₀ n x ∂μ := by
  have hae := scalarOrbitLogWeight_exp_ae μ A D h₀ hA hD hh₀ n
  have hexp : Integrable (fun x => Real.exp (scalarOrbitLogWeight A D h₀ n x)) μ :=
    hweight.congr hae.symm
  have hj := ConvexOn.map_integral_le convexOn_exp
    Real.continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall (fun x => Set.mem_univ (scalarOrbitLogWeight A D h₀ n x)))
    (integrable_scalarOrbitLogWeight μ A D h₀ hA hlogD hlog₀ n) hexp
  rw [integral_scalarOrbitLogWeight μ A D h₀ hA hlogD hlog₀ n,
    integral_congr_ae hae] at hj
  exact hj

/-- Paper: e:scalar, the positive mass bound when strictness fails.
The actual normalized weighted orbit products have the common positive
lower bound `exp (integral (log h0))`. Logarithmic integrability and almost
everywhere nonvanishing remain explicit hypotheses; deriving them for
nonzero trigonometric polynomials is done in `Spectral/ScalarPolynomialLogInputs.lean`. -/
theorem normalizedScalarMass_lower_bound {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (A : X → X) (D : X → ℂ) (h₀ : X → ℝ)
    (hA : MeasurePreserving A μ μ) (hAc : Continuous A)
    (hDc : Continuous D) (hh₀c : Continuous h₀)
    (hD : ∀ᵐ x ∂μ, D x ≠ 0) (hh₀ : ∀ᵐ x ∂μ, 0 < h₀ x)
    (hlogD : Integrable (fun x => Real.log ‖D x‖) μ)
    (hlog₀ : Integrable (fun x => Real.log (h₀ x)) μ)
    (growth : ℝ) (hgrowth : 0 < growth)
    (hgap : Real.log growth ≤ 2 * ∫ x, Real.log ‖D x‖ ∂μ) :
    0 < Real.exp (∫ x, Real.log (h₀ x) ∂μ) ∧
      ∀ n : ℕ, Real.exp (∫ x, Real.log (h₀ x) ∂μ) ≤
        (growth ^ n)⁻¹ * ∫ x, scalarOrbitWeight A D h₀ n x ∂μ := by
  refine ⟨Real.exp_pos _, ?_⟩
  intro n
  have hweight : Integrable (scalarOrbitWeight A D h₀ n) μ :=
    (continuous_scalarOrbitWeight A D h₀ hAc hDc hh₀c n).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← div_eq_inv_mul]
  apply (le_div_iff₀ (pow_pos hgrowth n)).mpr
  calc
    Real.exp (∫ x, Real.log (h₀ x) ∂μ) * growth ^ n =
        Real.exp ((∫ x, Real.log (h₀ x) ∂μ) + n * Real.log growth) := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hgrowth]
    _ ≤ Real.exp ((∫ x, Real.log (h₀ x) ∂μ) +
        2 * n * ∫ x, Real.log ‖D x‖ ∂μ) := by
      apply Real.exp_le_exp.mpr
      have hn := mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      nlinarith only [hn]
    _ ≤ ∫ x, scalarOrbitWeight A D h₀ n x ∂μ :=
      scalarOrbitMass_jensen μ A D h₀ hA hD hh₀ hlogD hlog₀ n hweight

end GelfondSarnak.Spectral
