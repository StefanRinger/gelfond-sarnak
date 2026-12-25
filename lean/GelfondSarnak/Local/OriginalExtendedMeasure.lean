module

public import GelfondSarnak.Local.OriginalDataMeasure
public import GelfondSarnak.Local.ZeroPatternOffsets

@[expose] public section

/-! # The unnormalized original data measure with every original sample and drawing state -/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Local

open Classical Parameters Targets Probability MeasureTheory Set Filter
open scoped BigOperators

/-- The state keeps the original data index, all original input coordinates and the entire drawing
state. -/
abbrev OriginalExtendedState {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (count : ℕ) (δ : Type*) := Fin count × OriginalTreeSample fixed N × δ

/-- The literal original mass times the unchanged original product law and a normalized drawing
kernel. -/
def originalExtendedWeight {shape : LocalShape} {fixed : LocalFixed shape} {N : ℝ} {count : ℕ}
    {δ : Type*} [Fintype δ] (data : LocalData shape count)
    (hpos : ∀ k, 0 < originalInputLength fixed N k)
    (kernel : Fin count → OriginalTreeSample fixed N → FiniteLaw δ)
    (p : OriginalExtendedState fixed N count δ) : ℝ :=
  data.mass p.1 * (originalTreeLaw fixed N hpos).weight p.2.1 * (kernel p.1 p.2.1).weight p.2.2

/-- Paper: original data measures in b:local-window. Every original extended atom has its unchanged
nonnegative mass. -/
theorem originalExtendedWeight_nonneg {shape : LocalShape} {fixed : LocalFixed shape} {N : ℝ} {count : ℕ}
    {δ : Type*} [Fintype δ] (data : LocalData shape count)
    (hpos : ∀ k, 0 < originalInputLength fixed N k)
    (kernel : Fin count → OriginalTreeSample fixed N → FiniteLaw δ)
    (p : OriginalExtendedState fixed N count δ) : 0 ≤ originalExtendedWeight data hpos kernel p :=
  mul_nonneg (mul_nonneg (data.mass_nonneg p.1) ((originalTreeLaw fixed N hpos).nonneg p.2.1))
    ((kernel p.1 p.2.1).nonneg p.2.2)

/-- The complete original extended measure, with no division by the total mass or by a good event.
-/
def originalExtendedMeasure {shape : LocalShape} {fixed : LocalFixed shape} {N : ℝ} {count : ℕ}
    {δ : Type*} [Fintype δ] [MeasurableSpace δ] [MeasurableSingletonClass δ]
    (data : LocalData shape count) (hpos : ∀ k, 0 < originalInputLength fixed N k)
    (kernel : Fin count → OriginalTreeSample fixed N → FiniteLaw δ) :
    Measure (OriginalExtendedState fixed N count δ) :=
  finiteWeightMeasure (originalExtendedWeight data hpos kernel)

instance originalExtendedMeasure_finite {shape : LocalShape} {fixed : LocalFixed shape}
    {N : ℝ} {count : ℕ} {δ : Type*} [Fintype δ] [MeasurableSpace δ] [MeasurableSingletonClass δ]
    (data : LocalData shape count) (hpos : ∀ k, 0 < originalInputLength fixed N k)
    (kernel : Fin count → OriginalTreeSample fixed N → FiniteLaw δ) :
    IsFiniteMeasure (originalExtendedMeasure data hpos kernel) := finiteWeightMeasure_finite _

/-- Paper: original data measures in b:local-window. Integration is exactly the original mass sum
followed by the original input law and the original drawing kernel. -/
theorem originalExtendedMeasure_integral {shape : LocalShape} {fixed : LocalFixed shape}
    {N : ℝ} {count : ℕ} {δ : Type*} [Fintype δ] [MeasurableSpace δ] [MeasurableSingletonClass δ]
    (data : LocalData shape count) (hpos : ∀ k, 0 < originalInputLength fixed N k)
    (kernel : Fin count → OriginalTreeSample fixed N → FiniteLaw δ)
    (f : OriginalExtendedState fixed N count δ → ℝ) :
    (∫ p, f p ∂originalExtendedMeasure data hpos kernel) =
      ∑ i, data.mass i * (originalTreeLaw fixed N hpos).real
        (fun v => (kernel i v).real (fun d => f (i, v, d))) := by
  rw [originalExtendedMeasure, finiteWeightMeasure_integral _ (originalExtendedWeight_nonneg data hpos kernel)]
  simp only [OriginalExtendedState, originalExtendedWeight, Fintype.sum_prod_type,
    FiniteLaw.real, Finset.mul_sum, mul_assoc]

/-- Paper: original data measures in b:local-window. Complex integrals retain precisely the same
original conditional drawing laws. -/
theorem originalExtendedMeasure_complex {shape : LocalShape} {fixed : LocalFixed shape}
    {N : ℝ} {count : ℕ} {δ : Type*} [Fintype δ] [MeasurableSpace δ] [MeasurableSingletonClass δ]
    (data : LocalData shape count) (hpos : ∀ k, 0 < originalInputLength fixed N k)
    (kernel : Fin count → OriginalTreeSample fixed N → FiniteLaw δ)
    (f : OriginalExtendedState fixed N count δ → ℂ) :
    (∫ p, f p ∂originalExtendedMeasure data hpos kernel) =
      ∑ i, (data.mass i : ℂ) * (originalTreeLaw fixed N hpos).complex
        (fun v => (kernel i v).complex (fun d => f (i, v, d))) := by
  rw [originalExtendedMeasure, finiteWeightMeasure_complex _ (originalExtendedWeight_nonneg data hpos kernel)]
  simp only [OriginalExtendedState, originalExtendedWeight, Fintype.sum_prod_type,
    FiniteLaw.complex, Complex.ofReal_mul, Finset.mul_sum, mul_assoc]

/-- Paper: original data measures in b:local-window. The original total mass is unchanged by every
original input and drawing variable. -/
theorem originalExtendedMeasure_mass {shape : LocalShape} {fixed : LocalFixed shape}
    {N : ℝ} {count : ℕ} {δ : Type*} [Fintype δ] [MeasurableSpace δ] [MeasurableSingletonClass δ]
    (data : LocalData shape count) (hpos : ∀ k, 0 < originalInputLength fixed N k)
    (kernel : Fin count → OriginalTreeSample fixed N → FiniteLaw δ) :
    (originalExtendedMeasure data hpos kernel).real univ = ∑ i, data.mass i := by
  have h := originalExtendedMeasure_integral data hpos kernel (fun _ => 1)
  simpa only [integral_const, smul_eq_mul, mul_one, FiniteLaw.real_const] using h

/-- Paper: original data measures in b:local-window. Every normalized original drawing kernel
integrates out exactly for observables of the original input tuple. -/
theorem originalExtendedMeasure_sample_integral {shape : LocalShape} {fixed : LocalFixed shape}
    {N : ℝ} {count : ℕ} {δ : Type*} [Fintype δ] [MeasurableSpace δ] [MeasurableSingletonClass δ]
    (data : LocalData shape count) (hpos : ∀ k, 0 < originalInputLength fixed N k)
    (kernel : Fin count → OriginalTreeSample fixed N → FiniteLaw δ)
    (f : Fin count → OriginalTreeSample fixed N → ℝ) :
    (∫ p, f p.1 p.2.1 ∂originalExtendedMeasure data hpos kernel) =
      ∑ i, data.mass i * (originalTreeLaw fixed N hpos).real (f i) := by
  rw [originalExtendedMeasure_integral]
  simp only [FiniteLaw.real_const]

/-- Paper: original data measures in b:local-window. The complete original sample law preserves the
exact original outer-coordinate mean. -/
theorem originalTreeLaw_root_real {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (hpos : ∀ k, 0 < originalInputLength fixed N k) (f : Fin (localOuterLength N) → ℝ) :
    (originalTreeLaw fixed N hpos).real (fun v => f (v 0)) =
      (∑ x : Fin (localOuterLength N), f x) / localOuterLength N := by
  unfold originalTreeLaw
  rw [FiniteLaw.independentPi_resample_real _ 0]
  simp only [Function.update_self, FiniteLaw.real_const]
  simp only [FiniteLaw.real, FiniteLaw.uniform, Fintype.card_fin]
  change (∑ x : Fin (localOuterLength N), (localOuterLength N : ℝ)⁻¹ * f x) = _
  rw [← Finset.mul_sum]
  ring

/-- Paper: original data measures in b:local-window. Every event retains exactly its original three
nested weighted averages. -/
theorem originalExtendedMeasure_apply {shape : LocalShape} {fixed : LocalFixed shape}
    {N : ℝ} {count : ℕ} {δ : Type*} [Fintype δ] [MeasurableSpace δ] [MeasurableSingletonClass δ]
    (data : LocalData shape count) (hpos : ∀ k, 0 < originalInputLength fixed N k)
    (kernel : Fin count → OriginalTreeSample fixed N → FiniteLaw δ)
    (E : Set (OriginalExtendedState fixed N count δ)) :
    (originalExtendedMeasure data hpos kernel).real E =
      ∑ i, data.mass i * (originalTreeLaw fixed N hpos).real
        (fun v => (kernel i v).real (fun d => if (i, v, d) ∈ E then 1 else 0)) := by
  rw [originalExtendedMeasure, finiteWeightMeasure_event _ (originalExtendedWeight_nonneg data hpos kernel)]
  simp only [OriginalExtendedState, originalExtendedWeight, Fintype.sum_prod_type,
    FiniteLaw.real, Finset.mul_sum, mul_assoc]

/-- Paper: b:sp-marg, b:sp-mix. The extended bad event has exactly its original exceptional mass,
even for an arbitrary normalized kernel depending on the entire original input tuple. -/
theorem originalExtendedMeasure_event {shape : LocalShape} {fixed : LocalFixed shape}
    {N : ℝ} {count : ℕ} {δ : Type*} [Fintype δ] [MeasurableSpace δ] [MeasurableSingletonClass δ]
    (data : LocalData shape count) (hpos : ∀ k, 0 < originalInputLength fixed N k)
    (kernel : Fin count → OriginalTreeSample fixed N → FiniteLaw δ)
    (event : Finset (Fin count × Fin (localOuterLength N))) :
    (originalExtendedMeasure data hpos kernel).real {p | (p.1, p.2.1 0) ∈ event} =
      localEventMass data N event := by
  rw [originalExtendedMeasure_apply]
  simp only [Set.mem_setOf_eq, FiniteLaw.real_const]
  unfold localEventMass
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (data.mass i * ·)
  refine Eq.trans ?_ (originalTreeLaw_root_real fixed N hpos (fun x => if (i, x) ∈ event then 1 else 0))
  apply congrArg (originalTreeLaw fixed N hpos).real
  funext v
  exact ite_cond_congr rfl

end GelfondSarnak.Local
