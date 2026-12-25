module

public import GelfondSarnak.Local.OriginalExtendedMeasure
public import GelfondSarnak.Probability.UniformHistories

@[expose] public section

/-! # Original exceptional and offset masses survive the complete drawing extension -/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Local

open Classical Parameters Targets Probability MeasureTheory Set Filter
open scoped BigOperators

/-- Paper: original offset marginals in b:local-window. A bound under the actual conditional drawing
kernel is integrated against every unchanged original input and data mass. -/
theorem originalExtendedMeasure_conditional_bound {shape : LocalShape} {fixed : LocalFixed shape}
    {N : ℝ} {count : ℕ} {δ : Type*} [Fintype δ] [MeasurableSpace δ] [MeasurableSingletonClass δ]
    (data : LocalData shape count) (hpos : ∀ k, 0 < originalInputLength fixed N k)
    (kernel : Fin count → OriginalTreeSample fixed N → FiniteLaw δ)
    (E : Set (OriginalExtendedState fixed N count δ)) (C : ℝ)
    (hbound : ∀ i, 0 < data.mass i → ∀ v,
      (kernel i v).real (fun d => if (i, v, d) ∈ E then 1 else 0) ≤ C) :
    (originalExtendedMeasure data hpos kernel).real E ≤ (∑ i, data.mass i) * C := by
  rw [originalExtendedMeasure_apply, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : data.mass i = 0
  · simp only [hi, zero_mul, le_refl]
  · apply mul_le_mul_of_nonneg_left _ (data.mass_nonneg i)
    exact FiniteLaw.real_le_const _ C (hbound i (lt_of_le_of_ne (data.mass_nonneg i) (Ne.symm hi)))

/-- Paper: b:sp-base. An arbitrary extended good-event restriction preserves the original one-offset
bound without conditioning or renormalizing any kernel. -/
theorem originalExtendedMeasure_conditional_restrict {shape : LocalShape} {fixed : LocalFixed shape}
    {N : ℝ} {count : ℕ} {δ : Type*} [Fintype δ] [MeasurableSpace δ] [MeasurableSingletonClass δ]
    (data : LocalData shape count) (hpos : ∀ k, 0 < originalInputLength fixed N k)
    (kernel : Fin count → OriginalTreeSample fixed N → FiniteLaw δ)
    (good E : Set (OriginalExtendedState fixed N count δ)) (C : ℝ)
    (hbound : ∀ i, 0 < data.mass i → ∀ v,
      (kernel i v).real (fun d => if (i, v, d) ∈ E then 1 else 0) ≤ C) :
    (originalExtendedMeasure data hpos kernel).real (good ∩ E) ≤ (∑ i, data.mass i) * C :=
  (measureReal_mono inter_subset_right).trans
    (originalExtendedMeasure_conditional_bound data hpos kernel E C hbound)

/-- Paper: b:sp-subs, b:sp-base. The all-zero pattern under the complete original extended measure
has exactly the original substituted marginal; all drawing variables integrate out unchanged. -/
theorem originalExtendedMeasure_zeroPattern {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    {count : ℕ} {δ : Type*} [Fintype δ] [MeasurableSpace δ] [MeasurableSingletonClass δ]
    (data : LocalData shape count) (hpos : ∀ k, 0 < originalInputLength fixed N k)
    (kernel : Fin count → OriginalTreeSample fixed N → FiniteLaw δ)
    (label : LocalLabel shape) (arc : CircleArc) :
    (originalExtendedMeasure data hpos kernel).real {p | arc.contains
      (originalOffsetAt grid (data.datum p.1) label
        (actualTreeTranslation fixed hs grid (data.datum p.1) (originalSampleInput fixed N p.2.1)))} =
      zeroPatternOffsetMass fixed hs grid data hpos label arc := by
  rw [originalExtendedMeasure_apply]
  simp only [Set.mem_setOf_eq, FiniteLaw.real_const]
  rfl

/-- Paper: b:sp-base, original offset marginals in b:local-window. The original zero-pattern
offset satisfies its full upper marginal bound under the same extended measure, after any
good-event restriction. Only the substitution cost `massBound*Q^-4` is added. -/
theorem eventually_originalExtended_zeroPattern_bound {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (count : ℕ) (data : LocalData shape count), LocalHypotheses grid data →
      ∀ (hpos : ∀ k, 0 < originalInputLength fixed N k)
      (δ : Type*) [Fintype δ] [MeasurableSpace δ] [MeasurableSingletonClass δ]
      (kernel : Fin count → OriginalTreeSample fixed N → FiniteLaw δ)
      (good : Set (OriginalExtendedState fixed N count δ))
      (label : LocalLabel shape), label ∈ fixed.retained → label ≠ fixed.reference → ∀ arc : CircleArc,
      (originalExtendedMeasure data hpos kernel).real (good ∩ {p | arc.contains
        (originalOffsetAt grid (data.datum p.1) label
          (actualTreeTranslation fixed hs grid (data.datum p.1) (originalSampleInput fixed N p.2.1)))}) ≤
        fixed.offsetBound * (arc.length + ((localRadix fixed (localEpsilon fixed) N : ℝ) ^ 3)⁻¹) +
          fixed.massBound * ((localRadix fixed (localEpsilon fixed) N : ℝ) ^ 4)⁻¹ := by
  filter_upwards [eventually_zeroPatternOffsetMass_comparison fixed hs] with N hcompare
  intro grid count data hh hpos δ _ _ _ kernel good label hlabel hne arc
  apply (measureReal_mono inter_subset_right).trans
  rw [originalExtendedMeasure_zeroPattern]
  apply (hcompare grid count data hh.2.1 hpos label arc).trans
  exact add_le_add (hh.2.2.2 label hlabel hne arc)
    (mul_le_mul_of_nonneg_right hh.1 (by positivity))

/-- Paper: original offset marginals in b:local-window. For every fixed original input tuple and
full uniform history, all later adaptive draws integrate out exactly. The last active original
kernel bounds the full extended unnormalized mass. No present or future uniform coordinate needs to
be averaged first. -/
theorem originalExtendedMeasure_last_active_bound {shape : LocalShape} {fixed : LocalFixed shape}
    {N : ℝ} {count : ℕ} {δ υ : Type*} [Fintype δ] [Fintype υ]
    (data : LocalData shape count) (hpos : ∀ k, 0 < originalInputLength fixed N k)
    (kernels : Fin count → OriginalTreeSample fixed N → CausalDrawingKernel δ υ)
    (n tail : ℕ) [MeasurableSpace (History δ ((n + 1) + tail))]
    [MeasurableSingletonClass (History δ ((n + 1) + tail))]
    (uniforms : Fin count → OriginalTreeSample fixed N → History υ ((n + 1) + tail))
    (event : Fin count → OriginalTreeSample fixed N → History δ (n + 1) → Prop) (C : ℝ)
    (hbound : ∀ i, 0 < data.mass i → ∀ v d,
      (kernels i v n d (historyPrefix (n + 1) tail (uniforms i v)).1).real
        (fun p => if event i v (d, p) then 1 else 0) ≤ C) :
    (originalExtendedMeasure data hpos (fun i v => frozenDrawingLaw (kernels i v) ((n + 1) + tail) (uniforms i v))).real
      {p | event p.1 p.2.1 (historyPrefix (n + 1) tail p.2.2)} ≤ (∑ i, data.mass i) * C := by
  apply originalExtendedMeasure_conditional_bound
  intro i hi v
  change (frozenDrawingLaw (kernels i v) ((n + 1) + tail) (uniforms i v)).real
    (fun d => if event i v (historyPrefix (n + 1) tail d) then 1 else 0) ≤ C
  exact (frozenDrawingLaw_last_active (kernels i v) n tail (uniforms i v)
    (fun d => if event i v d then 1 else 0)).le.trans
      (FiniteLaw.real_le_const _ C (hbound i hi v))

end GelfondSarnak.Local
