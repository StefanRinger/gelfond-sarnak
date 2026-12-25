module

public import GelfondSarnak.Local.OriginalExtendedMarginals
public import GelfondSarnak.Local.FiniteMoments

@[expose] public section

/-! # The original good event and completion of an exact good-event representation -/

set_option autoImplicit false
noncomputable section
namespace GelfondSarnak.Local
open Classical Parameters Targets Probability MeasureTheory Set
open scoped BigOperators

/-- Positive original data mass and the complement of the unchanged original bad event. -/
def originalExtendedGood {shape : LocalShape} {fixed : LocalFixed shape} {N : ℝ} {count : ℕ}
    {δ : Type*} (data : LocalData shape count) (event : Finset (Fin count × Fin (localOuterLength N))) :
    Set (OriginalExtendedState fixed N count δ) :=
  {p | 0 < data.mass p.1 ∧ (p.1, p.2.1 0) ∉ event}

/-- Paper: b:sp-base. Removing zero-mass original data does not alter the original exceptional mass,
under any complete normalized drawing extension. -/
theorem originalExtendedGood_complement_mass {shape : LocalShape} {fixed : LocalFixed shape}
    {N : ℝ} {count : ℕ} {δ : Type*} [Fintype δ] [MeasurableSpace δ] [MeasurableSingletonClass δ]
    (data : LocalData shape count) (hpos : ∀ k, 0 < originalInputLength fixed N k)
    (kernel : Fin count → OriginalTreeSample fixed N → FiniteLaw δ)
    (event : Finset (Fin count × Fin (localOuterLength N))) :
    (originalExtendedMeasure data hpos kernel).real (originalExtendedGood data event)ᶜ =
      localEventMass data N event := by
  rw [← originalExtendedMeasure_event data hpos kernel event]
  rw [originalExtendedMeasure_apply, originalExtendedMeasure_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : 0 < data.mass i
  · apply congrArg (data.mass i * ·)
    apply congrArg (originalTreeLaw fixed N hpos).real
    funext v
    apply congrArg (kernel i v).real
    funext draw
    simp only [originalExtendedGood, Set.mem_compl_iff, Set.mem_setOf_eq, hi,
      true_and, not_not]
  · have hz : data.mass i = 0 := le_antisymm (le_of_not_gt hi) (data.mass_nonneg i)
    simp only [hz, zero_mul]

/-- Paper: b:sp-base. An exact unit-bounded representation on the original good event loses at most
the unchanged bad-event mass after integration. -/
theorem integral_le_of_good_representation {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (f g : Ω → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (E : Set Ω) (heq : ∀ x ∈ E, f x = g x) :
    (∫ x, f x ∂μ) ≤ (∫ x, g x ∂μ) + μ.real Eᶜ := by
  have hE : MeasurableSet E := (Set.toFinite E).measurableSet
  have fi : Integrable f μ := Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hf x).1] using (hf x).2))
  have gi : Integrable g μ := Integrable.of_bound (measurable_of_countable g).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hg x).1] using (hg x).2))
  have ei : Integrable (Eᶜ.indicator (fun _ : Ω => (1 : ℝ))) μ := (integrable_const 1).indicator hE.compl
  have hp (x : Ω) : f x ≤ g x + Eᶜ.indicator (fun _ : Ω => (1 : ℝ)) x := by
    by_cases hx : x ∈ E
    · simp only [Set.indicator_of_notMem (show x ∉ Eᶜ by simpa only [Set.mem_compl_iff, not_not] using hx), add_zero, heq x hx, le_refl]
    · rw [Set.indicator_of_mem hx]
      linarith [(hf x).2, (hg x).1]
  have hi := integral_mono fi (gi.add ei) hp
  change (∫ x, f x ∂μ) ≤ ∫ x, g x + Eᶜ.indicator (fun _ : Ω => (1 : ℝ)) x ∂μ at hi
  rw [integral_add gi ei, integral_indicator hE.compl, setIntegral_const] at hi
  simpa only [smul_eq_mul, mul_one] using hi

end GelfondSarnak.Local
