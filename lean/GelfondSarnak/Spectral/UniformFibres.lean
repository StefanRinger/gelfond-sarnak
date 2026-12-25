import GelfondSarnak.Spectral.FourierParseval
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.Compact

/-!
# Compact uniformity for a fixed finite family of phases

The same finite family of continuous phases is used at every parameter.
This hypothesis supplies continuity of the actual truncated logarithmic
integrals. Compactness then turns pointwise finite cutoffs into one common
cutoff and one positive margin. Identifying the pointwise cutoff input
with a strict extended logarithmic mean is a separate analytic step.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators Topology

/-- Paper: e:uniform-fibres. The original logarithmic truncation keeps
the literal positive floor `exp (-J)`, including at zero phases. -/
def truncatedLogValue (J : ℕ) (z : ℂ) : ℝ :=
  Real.log (max ‖z‖ (Real.exp (-(J : ℝ))))

/-- Paper: e:uniform-fibres. Every finite logarithmic truncation is
continuous, with no nonvanishing hypothesis on the polynomial. -/
theorem continuous_truncatedLogValue (J : ℕ) : Continuous (truncatedLogValue J) := by
  unfold truncatedLogValue
  exact (continuous_norm.max continuous_const).log
    (fun z => ne_of_gt ((Real.exp_pos _).trans_le (le_max_right ‖z‖ _)))

/-- Paper: e:uniform-fibres. Increasing the cutoff lowers the actual
truncated logarithm, including at a zero of the phase sum. -/
theorem truncatedLogValue_antitone (z : ℂ) : Antitone (fun J => truncatedLogValue J z) := by
  intro J K hJK
  have hexp : Real.exp (-(K : ℝ)) ≤ Real.exp (-(J : ℝ)) :=
    Real.exp_le_exp.mpr (neg_le_neg (Nat.cast_le.mpr hJK))
  exact Real.log_le_log ((Real.exp_pos _).trans_le (le_max_right ‖z‖ _))
    (max_le_max le_rfl hexp)

/-- Paper: e:uniform-fibres. A common finite family of phases fixes the
frequency support while its complex coefficients vary. -/
def finitePhaseLogMoment {ι X : Type*} [Fintype ι]
    [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (χ : ι → C(X, ℂ)) (J : ℕ) (c : ι → ℂ) : ℝ :=
  ∫ x, truncatedLogValue J (∑ i : ι, c i * χ i x) ∂μ

/-- Paper: e:uniform-fibres. The actual truncated logarithmic integral
is continuous in the coefficients of one fixed finite phase family.
The parameter space here is the finite-dimensional coefficient space. -/
theorem continuous_finitePhaseLogMoment {ι X : Type*} [Fintype ι]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (χ : ι → C(X, ℂ)) (J : ℕ) :
    Continuous (finitePhaseLogMoment μ χ J) := by
  change Continuous (fun c : ι → ℂ =>
    ∫ x, truncatedLogValue J (∑ i : ι, c i * χ i x) ∂μ)
  have hsum : Continuous (fun p : (ι → ℂ) × X => ∑ i : ι, p.1 i * χ i p.2) :=
    continuous_finsetSum Finset.univ (fun i _ =>
      ((continuous_apply i).comp continuous_fst).mul
        ((χ i).continuous.comp continuous_snd))
  have htrunc : Continuous
      (fun p : (ι → ℂ) × X => truncatedLogValue J (∑ i : ι, p.1 i * χ i p.2)) :=
    (continuous_truncatedLogValue J).comp hsum
  have hint : Continuous (fun c : ι → ℂ =>
      ∫ x in (Set.univ : Set X), truncatedLogValue J (∑ i : ι, c i * χ i x) ∂μ) :=
    continuous_parametric_integral_of_continuous (μ := μ)
      (f := fun (c : ι → ℂ) (x : X) => truncatedLogValue J (∑ i : ι, c i * χ i x))
      (s := (Set.univ : Set X)) htrunc isCompact_univ
  simpa only [Measure.restrict_univ] using hint

/-- Paper: e:uniform-fibres. The true logarithmic integrals decrease in
the cutoff. Compactness supplies integrability of every finite truncation. -/
theorem finitePhaseLogMoment_antitone {ι X : Type*} [Fintype ι]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (χ : ι → C(X, ℂ)) (c : ι → ℂ) :
    Antitone (fun J => finitePhaseLogMoment μ χ J c) := by
  have hsum : Continuous (fun x : X => ∑ i : ι, c i * χ i x) :=
    continuous_finsetSum Finset.univ (fun i _ => continuous_const.mul (χ i).continuous)
  have hint (J : ℕ) : Integrable
      (fun x : X => truncatedLogValue J (∑ i : ι, c i * χ i x)) μ :=
    ((continuous_truncatedLogValue J).comp hsum).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  intro J K hJK
  exact integral_mono (hint K) (hint J)
    (fun x => truncatedLogValue_antitone _ hJK)

/-- Paper: e:uniform-fibres, compactness step. A decreasing sequence of
continuous functions with a pointwise strict cutoff on a compact space
has one common positive cutoff and one uniform positive margin. -/
theorem compact_antitone_uniform_gap {Y : Type*}
    [TopologicalSpace Y] [CompactSpace Y]
    (F : ℕ → Y → ℝ) (hcont : ∀ J, Continuous (F J))
    (hanti : ∀ y, Antitone (fun J => F J y)) (c : ℝ)
    (hpoint : ∀ y, ∃ J : ℕ, F J y < c) :
    ∃ J : ℕ, 1 ≤ J ∧ ∃ γ : ℝ, 0 < γ ∧ ∀ y, F J y ≤ c - 3 * γ := by
  let U : ℕ → Set Y := fun J => {y | F J y < c}
  have hopen (J : ℕ) : IsOpen (U J) := isOpen_lt (hcont J) continuous_const
  have hcover : (Set.univ : Set Y) ⊆ ⋃ J, U J := by
    intro y _
    obtain ⟨J, hJ⟩ := hpoint y
    exact Set.mem_iUnion.mpr ⟨J, hJ⟩
  have hdir : Directed (· ⊆ ·) U := by
    intro J K
    refine ⟨max J K, ?_, ?_⟩
    · intro y hy
      exact (hanti y (le_max_left J K)).trans_lt hy
    · intro y hy
      exact (hanti y (le_max_right J K)).trans_lt hy
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_directed_cover U hopen hcover hdir
  have hstrict (y : Y) : F (max 1 J) y < c :=
    (hanti y (le_max_right 1 J)).trans_lt (hJ (Set.mem_univ y))
  obtain ⟨δ, hδ, hmargin⟩ := isCompact_univ.exists_forall_le'
    (continuous_const.sub (hcont (max 1 J))).continuousOn
    (fun y _ => sub_pos.mpr (hstrict y))
  refine ⟨max 1 J, le_max_left 1 J, δ / 3, div_pos hδ (by norm_num), ?_⟩
  intro y
  have hy := hmargin y (Set.mem_univ y)
  change δ ≤ c - F (max 1 J) y at hy
  linarith

/-- Paper: e:uniform-fibres, with a common finite phase family. Pointwise
strict truncated logarithmic integrals yield one cutoff and one margin
for every compact coefficient family. The input is pointwise in the
parameter; a common cutoff or a uniform margin is not assumed. -/
theorem finitePhaseLogMoment_uniform_gap {ι X Y : Type*} [Fintype ι]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y]
    (μ : Measure X) [IsFiniteMeasure μ] (χ : ι → C(X, ℂ))
    (c : Y → ι → ℂ) (hc : ∀ i, Continuous (fun y => c y i)) (a : ℝ)
    (hpoint : ∀ y, ∃ J : ℕ, finitePhaseLogMoment μ χ J (c y) < a) :
    ∃ J : ℕ, 1 ≤ J ∧ ∃ γ : ℝ, 0 < γ ∧
      ∀ y, finitePhaseLogMoment μ χ J (c y) ≤ a - 3 * γ := by
  apply compact_antitone_uniform_gap
    (fun J y => finitePhaseLogMoment μ χ J (c y))
  · intro J
    exact (continuous_finitePhaseLogMoment μ χ J).comp (continuous_pi_iff.mpr hc)
  · intro y
    exact finitePhaseLogMoment_antitone μ χ (c y)
  · exact hpoint

end GelfondSarnak.Spectral
