module

public import GelfondSarnak.Local.OriginalDataMeasure

@[expose] public section

/-! # The original affine data measure with its actual normalized drawing kernel -/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Local

open Classical Targets Probability MeasureTheory Set
open scoped BigOperators

/-- The state keeps the original data index, original outer sample, and all drawing pairs. -/
abbrev AffineExtendedState (N : ℝ) (count : ℕ) (δ : Type*) :=
  Fin count × Fin (localOuterLength N) × δ

/-- The original data mass divided only by the original outer sample length. -/
def affineExtendedWeight {shape : LocalShape} {N : ℝ} {count : ℕ}
    {δ : Type*} [Fintype δ] (data : LocalData shape count)
    (kernel : Fin count → Fin (localOuterLength N) → FiniteLaw δ)
    (p : AffineExtendedState N count δ) : ℝ :=
  data.mass p.1 / (localOuterLength N : ℝ) * (kernel p.1 p.2.1).weight p.2.2

/-- Paper: original data measures in b:local-window. Every affine extended atom has its unchanged
nonnegative original mass. -/
theorem affineExtendedWeight_nonneg {shape : LocalShape} {N : ℝ} {count : ℕ}
    {δ : Type*} [Fintype δ] (data : LocalData shape count)
    (kernel : Fin count → Fin (localOuterLength N) → FiniteLaw δ)
    (p : AffineExtendedState N count δ) : 0 ≤ affineExtendedWeight data kernel p :=
  mul_nonneg (div_nonneg (data.mass_nonneg p.1) (Nat.cast_nonneg _))
    ((kernel p.1 p.2.1).nonneg p.2.2)

/-- The actual original affine measure, without conditioning or normalization by data mass. -/
def affineExtendedMeasure {shape : LocalShape} {N : ℝ} {count : ℕ}
    {δ : Type*} [Fintype δ] [MeasurableSpace δ] [MeasurableSingletonClass δ]
    (data : LocalData shape count)
    (kernel : Fin count → Fin (localOuterLength N) → FiniteLaw δ) :
    Measure (AffineExtendedState N count δ) :=
  finiteWeightMeasure (affineExtendedWeight data kernel)

instance affineExtendedMeasure_finite {shape : LocalShape} {N : ℝ} {count : ℕ}
    {δ : Type*} [Fintype δ] [MeasurableSpace δ] [MeasurableSingletonClass δ]
    (data : LocalData shape count)
    (kernel : Fin count → Fin (localOuterLength N) → FiniteLaw δ) :
    IsFiniteMeasure (affineExtendedMeasure data kernel) := finiteWeightMeasure_finite _

/-- Paper: original data measures in b:local-window. The exact affine Fubini identity retains the
original outer average and actual drawing kernel. -/
theorem affineExtendedMeasure_integral {shape : LocalShape} {N : ℝ} {count : ℕ}
    {δ : Type*} [Fintype δ] [MeasurableSpace δ] [MeasurableSingletonClass δ]
    (data : LocalData shape count)
    (kernel : Fin count → Fin (localOuterLength N) → FiniteLaw δ)
    (f : AffineExtendedState N count δ → ℝ) :
    (∫ p, f p ∂affineExtendedMeasure data kernel) =
      ∑ i, data.mass i * ((∑ x : Fin (localOuterLength N),
        (kernel i x).real (fun d => f (i, x, d))) / localOuterLength N) := by
  rw [affineExtendedMeasure, finiteWeightMeasure_integral _ (affineExtendedWeight_nonneg data kernel)]
  simp only [AffineExtendedState, affineExtendedWeight, Fintype.sum_prod_type,
    FiniteLaw.real, Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro d _
  ring

/-- Paper: original data measures in b:local-window. Complex affine Fubini preserves the same
original normalization. -/
theorem affineExtendedMeasure_complex {shape : LocalShape} {N : ℝ} {count : ℕ}
    {δ : Type*} [Fintype δ] [MeasurableSpace δ] [MeasurableSingletonClass δ]
    (data : LocalData shape count)
    (kernel : Fin count → Fin (localOuterLength N) → FiniteLaw δ)
    (f : AffineExtendedState N count δ → ℂ) :
    (∫ p, f p ∂affineExtendedMeasure data kernel) =
      ∑ i, (data.mass i : ℂ) * ((∑ x : Fin (localOuterLength N),
        (kernel i x).complex (fun d => f (i, x, d))) / (localOuterLength N : ℂ)) := by
  rw [affineExtendedMeasure, finiteWeightMeasure_complex _ (affineExtendedWeight_nonneg data kernel)]
  simp only [AffineExtendedState, affineExtendedWeight, Fintype.sum_prod_type,
    FiniteLaw.complex, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,
    Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro d _
  ring

/-- Paper: original data measures in b:local-window. Normalized drawings preserve precisely the
total original data mass. -/
theorem affineExtendedMeasure_mass {shape : LocalShape} {N : ℝ} {count : ℕ}
    {δ : Type*} [Fintype δ] [MeasurableSpace δ] [MeasurableSingletonClass δ]
    (data : LocalData shape count)
    (kernel : Fin count → Fin (localOuterLength N) → FiniteLaw δ)
    (hZ : 0 < localOuterLength N) :
    (affineExtendedMeasure data kernel).real univ = ∑ i, data.mass i := by
  have hZr : (localOuterLength N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hZ)
  have h := affineExtendedMeasure_integral data kernel (fun _ => 1)
  simpa only [integral_const, smul_eq_mul, mul_one, FiniteLaw.real_const,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_self hZr] using h

/-- Paper: original data measures in b:local-window. The original drawing kernel integrates out
exactly on every original input observable. -/
theorem affineExtendedMeasure_sample_integral {shape : LocalShape} {N : ℝ} {count : ℕ}
    {δ : Type*} [Fintype δ] [MeasurableSpace δ] [MeasurableSingletonClass δ]
    (data : LocalData shape count)
    (kernel : Fin count → Fin (localOuterLength N) → FiniteLaw δ)
    (f : Fin count × Fin (localOuterLength N) → ℝ) :
    (∫ p, f (p.1, p.2.1) ∂affineExtendedMeasure data kernel) =
      ∫ p, f p ∂originalLocalMeasure data N := by
  rw [affineExtendedMeasure_integral, originalLocalMeasure_integral]
  simp only [FiniteLaw.real_const]

/-- Paper: original data measures in b:local-window. Every affine event keeps its original three
nested weighted averages. -/
theorem affineExtendedMeasure_apply {shape : LocalShape} {N : ℝ} {count : ℕ}
    {δ : Type*} [Fintype δ] [MeasurableSpace δ] [MeasurableSingletonClass δ]
    (data : LocalData shape count)
    (kernel : Fin count → Fin (localOuterLength N) → FiniteLaw δ)
    (E : Set (AffineExtendedState N count δ)) :
    (affineExtendedMeasure data kernel).real E =
      ∑ i, data.mass i * ((∑ x : Fin (localOuterLength N),
        (kernel i x).real (fun d => if (i, x, d) ∈ E then 1 else 0)) / localOuterLength N) := by
  have h := affineExtendedMeasure_integral data kernel (E.indicator (fun _ => 1))
  rw [integral_indicator (Set.toFinite E).measurableSet, setIntegral_const] at h
  simpa only [Set.indicator_apply, smul_eq_mul, mul_one] using h

/-- Paper: b:sp-marg, b:sp-mix. Every original affine bad event retains exactly its original
exceptional mass. -/
theorem affineExtendedMeasure_event {shape : LocalShape} {N : ℝ} {count : ℕ}
    {δ : Type*} [Fintype δ] [MeasurableSpace δ] [MeasurableSingletonClass δ]
    (data : LocalData shape count)
    (kernel : Fin count → Fin (localOuterLength N) → FiniteLaw δ)
    (event : Finset (Fin count × Fin (localOuterLength N))) :
    (affineExtendedMeasure data kernel).real {p | (p.1, p.2.1) ∈ event} =
      localEventMass data N event := by
  rw [affineExtendedMeasure_apply]
  simp only [Set.mem_setOf_eq, FiniteLaw.real_const]
  rfl

/-- Paper: original offset marginals in b:local-window. The actual conditional drawing estimate
integrates against unchanged original masses and original outer samples. -/
theorem affineExtendedMeasure_conditional_bound {shape : LocalShape} {N : ℝ} {count : ℕ}
    {δ : Type*} [Fintype δ] [MeasurableSpace δ] [MeasurableSingletonClass δ]
    (data : LocalData shape count)
    (kernel : Fin count → Fin (localOuterLength N) → FiniteLaw δ)
    (hZ : 0 < localOuterLength N) (E : Set (AffineExtendedState N count δ)) (C : ℝ)
    (hbound : ∀ i, 0 < data.mass i → ∀ x,
      (kernel i x).real (fun d => if (i, x, d) ∈ E then 1 else 0) ≤ C) :
    (affineExtendedMeasure data kernel).real E ≤ (∑ i, data.mass i) * C := by
  have hZr : (0 : ℝ) < localOuterLength N := by exact_mod_cast hZ
  rw [affineExtendedMeasure_apply, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : data.mass i = 0
  · simp only [hi, zero_mul, le_refl]
  apply mul_le_mul_of_nonneg_left _ (data.mass_nonneg i)
  apply (div_le_iff₀ hZr).2
  calc
    (∑ x, (kernel i x).real (fun d => if (i, x, d) ∈ E then 1 else 0)) ≤
        ∑ _x : Fin (localOuterLength N), C :=
      Finset.sum_le_sum (fun x _ => hbound i (lt_of_le_of_ne (data.mass_nonneg i) (Ne.symm hi)) x)
    _ = C * localOuterLength N := by simp [mul_comm]

/-- Paper: b:sp-base. Restricting to an arbitrary good event preserves the actual affine drawing
marginal without conditioning. -/
theorem affineExtendedMeasure_conditional_restrict {shape : LocalShape} {N : ℝ} {count : ℕ}
    {δ : Type*} [Fintype δ] [MeasurableSpace δ] [MeasurableSingletonClass δ]
    (data : LocalData shape count)
    (kernel : Fin count → Fin (localOuterLength N) → FiniteLaw δ)
    (hZ : 0 < localOuterLength N) (good E : Set (AffineExtendedState N count δ)) (C : ℝ)
    (hbound : ∀ i, 0 < data.mass i → ∀ x,
      (kernel i x).real (fun d => if (i, x, d) ∈ E then 1 else 0) ≤ C) :
    (affineExtendedMeasure data kernel).real (good ∩ E) ≤ (∑ i, data.mass i) * C :=
  (measureReal_mono inter_subset_right).trans
    (affineExtendedMeasure_conditional_bound data kernel hZ E C hbound)

end GelfondSarnak.Local
