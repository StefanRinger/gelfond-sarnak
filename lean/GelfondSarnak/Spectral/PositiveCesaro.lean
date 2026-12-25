import GelfondSarnak.Spectral.ExtendedLogMean
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Sequences

/-!
# A positive fixed point from a compact transfer orbit

Cesaro averages stay inside the original compact convex constraint set.
Their exact telescoping residual tends to zero, so a convergent subsequence
has a fixed limit in that same set. For real continuous functions, this
preserves both pointwise nonnegativity and a positive integral lower bound.

The construction of a compact constraint set for the actual polynomial transfer orbit in the
scalar strictness proof is given elsewhere.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory Filter
open scoped BigOperators Topology

/-- Paper: e:scalar. Cesaro means of an actual continuous linear
operator orbit, with a positive number `n + 1` of summands. -/
def operatorCesaroMean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (x : E) (n : ℕ) : E :=
  ((n + 1 : ℝ)⁻¹) • ∑ k ∈ Finset.range (n + 1), (T : E → E)^[k] x

/-- Paper: e:scalar. Every Cesaro mean remains in the same convex set
as the entire operator orbit. -/
theorem operatorCesaroMean_mem {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (x : E) {K : Set E} (hK : Convex ℝ K)
    (horbit : ∀ n : ℕ, (T : E → E)^[n] x ∈ K) (n : ℕ) :
    operatorCesaroMean T x n ∈ K := by
  have hm : (Finset.range (n + 1)).centerMass (fun _ : ℕ => (1 : ℝ))
      (fun k => (T : E → E)^[k] x) ∈ K :=
    hK.centerMass_mem (fun _ _ => zero_le_one) (by simp; positivity)
      (fun k _ => horbit k)
  simpa [operatorCesaroMean, Finset.centerMass] using hm

private theorem operatorOrbit_sum_residual {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (x : E) (n : ℕ) :
    T (∑ k ∈ Finset.range n, (T : E → E)^[k] x) -
        ∑ k ∈ Finset.range n, (T : E → E)^[k] x =
      (T : E → E)^[n] x - x := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ, map_add]
    calc
      _ = (T (∑ k ∈ Finset.range n, (T : E → E)^[k] x) -
            ∑ k ∈ Finset.range n, (T : E → E)^[k] x) +
          (T ((T : E → E)^[n] x) - (T : E → E)^[n] x) := by abel
      _ = (T : E → E)^[n + 1] x - x := by
        rw [ih, Function.iterate_succ_apply']
        abel

/-- Paper: e:scalar. The exact telescoping residual of the actual
Cesaro mean is the endpoint difference divided by the number of terms. -/
theorem operatorCesaroMean_residual {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (x : E) (n : ℕ) :
    T (operatorCesaroMean T x n) - operatorCesaroMean T x n =
      ((n + 1 : ℝ)⁻¹) • ((T : E → E)^[n + 1] x - x) := by
  unfold operatorCesaroMean
  rw [map_smul, ← smul_sub, operatorOrbit_sum_residual]

/-- Paper: e:scalar. A bounded actual operator orbit has Cesaro
residuals converging to zero in norm. -/
theorem operatorCesaroMean_residual_tendsto {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (x : E) (R : ℝ)
    (hR : ∀ n : ℕ, ‖(T : E → E)^[n] x‖ ≤ R) :
    Tendsto (fun n => T (operatorCesaroMean T x n) - operatorCesaroMean T x n)
      atTop (𝓝 0) := by
  have hx : ‖x‖ ≤ R := by simpa using hR 0
  have hbound (n : ℕ) :
      ‖T (operatorCesaroMean T x n) - operatorCesaroMean T x n‖ ≤
        ((n + 1 : ℝ)⁻¹) * (2 * R) := by
    rw [operatorCesaroMean_residual, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ (n + 1 : ℝ)⁻¹)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      ‖(T : E → E)^[n + 1] x - x‖ ≤ ‖(T : E → E)^[n + 1] x‖ + ‖x‖ :=
        norm_sub_le _ _
      _ ≤ R + R := add_le_add (hR (n + 1)) hx
      _ = 2 * R := by ring
  have hinv : Tendsto (fun n : ℕ => (n + 1 : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  apply squeeze_zero_norm hbound
  simpa only [zero_mul] using hinv.mul_const (2 * R)

/-- Paper: e:scalar, compact fixed-point step. If the actual orbit of
a continuous linear operator lies in a compact convex set, there is a
fixed point in that same constraint set. The orbit itself is not assumed
to converge. -/
theorem compact_convex_operator_fixed_point {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (x : E) {K : Set E}
    (hcompact : IsCompact K) (hconvex : Convex ℝ K)
    (horbit : ∀ n : ℕ, (T : E → E)^[n] x ∈ K) :
    ∃ y ∈ K, T y = y := by
  obtain ⟨R, hR⟩ := hcompact.isBounded.exists_norm_le
  have hres := operatorCesaroMean_residual_tendsto T x R
    (fun n => hR _ (horbit n))
  obtain ⟨y, hy, φ, hφ, hlimit⟩ := hcompact.tendsto_subseq
    (fun n => operatorCesaroMean_mem T x hconvex horbit n)
  refine ⟨y, hy, sub_eq_zero.mp ?_⟩
  have hcontinuous : Tendsto
      (fun n => T (operatorCesaroMean T x (φ n)) - operatorCesaroMean T x (φ n))
      atTop (𝓝 (T y - y)) :=
    ((T.continuous.tendsto y).comp hlimit).sub hlimit
  exact tendsto_nhds_unique hcontinuous (hres.comp hφ.tendsto_atTop)

/-- Paper: e:scalar, positive transfer fixed point. For a real
continuous-function orbit in a compact convex constraint set, both
pointwise nonnegativity and the positive mass lower bound survive the
Cesaro limit. The resulting fixed function is explicitly nonzero. The
construction of the compact polynomial constraint set is not assumed to
be a consequence of the second-moment bound in this theorem. -/
theorem compact_positive_transfer_fixed_point {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    (T : C(X, ℝ) →L[ℝ] C(X, ℝ)) (h₀ : C(X, ℝ))
    {K : Set C(X, ℝ)} (hcompact : IsCompact K) (hconvex : Convex ℝ K)
    (horbit : ∀ n : ℕ, (T : C(X, ℝ) → C(X, ℝ))^[n] h₀ ∈ K)
    (δ : ℝ) (hδ : 0 < δ)
    (hnonneg : ∀ h ∈ K, ∀ x, 0 ≤ h x)
    (hmass : ∀ h ∈ K, δ ≤ ∫ x, h x ∂μ) :
    ∃ h ∈ K, T h = h ∧ h ≠ 0 ∧ (∀ x, 0 ≤ h x) ∧ δ ≤ ∫ x, h x ∂μ := by
  obtain ⟨h, hh, hfixed⟩ :=
    compact_convex_operator_fixed_point T h₀ hcompact hconvex horbit
  refine ⟨h, hh, hfixed, ?_, hnonneg h hh, hmass h hh⟩
  intro hz
  have hm := hmass h hh
  rw [hz] at hm
  simp only [ContinuousMap.zero_apply, integral_zero] at hm
  exact (not_le_of_gt hδ) hm

end GelfondSarnak.Spectral
