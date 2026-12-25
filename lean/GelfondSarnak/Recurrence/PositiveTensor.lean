module

public import GelfondSarnak.Fourier.PositiveKernelBounds
public import GelfondSarnak.Recurrence.SpectralSelection
public import GelfondSarnak.Differencing.FiniteLaw

@[expose] public section

/-! # Finite positive tests on products of circles

The tensor product retains a positive constant coefficient and coefficient
mass at most one. A small mean therefore detects a nonconstant Fourier mode.
All sums and probability laws in this module are finite.
-/

set_option autoImplicit false

noncomputable section

open Finset Complex
open scoped BigOperators

namespace GelfondSarnak.Recurrence

open Fourier

/-- The finite frequency set of a Fejér test. -/
abbrev Frequency (L : ℕ) := ↥(fejerFrequencies L)

/-- A tensor frequency with one coordinate for each circle. -/
abbrev TupleFrequency (m L : ℕ) := Fin m → Frequency L

/-- The constant frequency in every coordinate. -/
def zeroFrequency (m : ℕ) {L : ℕ} (hL : 0 < L) : TupleFrequency m L :=
  fun _ => ⟨0, zero_mem_fejer_frequencies hL⟩

/-- Product of the nonnegative one-dimensional coefficients. -/
def tupleCoefficient {m L : ℕ} (I : CircleArc) (v : TupleFrequency m L) : ℝ :=
  ∏ i, positiveArcCoefficient L I (v i).val

/-- The character of a finite frequency vector. -/
def tupleCharacter {m L : ℕ} (v : TupleFrequency m L)
    (x : Fin m → UnitAddCircle) : ℂ := ∏ i, fourier (v i).val (x i)

/-- Product of the finite positive kernels. -/
def tupleKernel {m : ℕ} (L : ℕ) (I : CircleArc)
    (x : Fin m → UnitAddCircle) : ℝ := ∏ i, positiveArcKernel L I (x i)

/-- Paper: a:weyl-inverse. -/
theorem tupleCoefficient_nonneg {m L : ℕ} (I : CircleArc) (v : TupleFrequency m L) :
    0 ≤ tupleCoefficient I v :=
  Finset.prod_nonneg (fun _ _ => positiveArcCoefficient_nonneg _ _ _)

/-- Paper: a:weyl-inverse. The tensor coefficient mass is at most one. -/
theorem sum_tupleCoefficient_le_one {m L : ℕ} (hL : 0 < L) (I : CircleArc)
    (hI : 0 < I.length) : (∑ v : TupleFrequency m L, tupleCoefficient I v) ≤ 1 := by
  classical
  unfold tupleCoefficient
  rw [← Fintype.prod_sum (fun (_i : Fin m) (n : Frequency L) =>
    positiveArcCoefficient L I n.val)]
  apply Finset.prod_le_one₀
  · intro i _
    exact Finset.sum_nonneg (fun _ _ => positiveArcCoefficient_nonneg _ _ _)
  · intro i _
    simpa only [Finset.sum_coe_sort] using sum_positiveArcCoefficient_le_one hL I hI

/-- Paper: a:weyl-inverse. The constant term is the product arc volume. -/
theorem tupleCoefficient_zero {m L : ℕ} (hL : 0 < L) (I : CircleArc)
    (hI : 0 < I.length) :
    tupleCoefficient I (zeroFrequency m hL) = I.length ^ m := by
  simp [tupleCoefficient, zeroFrequency, positiveArcCoefficient_zero hL I hI]

/-- Paper: a:weyl-inverse. -/
theorem tupleCharacter_zero {m L : ℕ} (hL : 0 < L)
    (x : Fin m → UnitAddCircle) : tupleCharacter (zeroFrequency m hL) x = 1 := by
  simp [tupleCharacter, zeroFrequency]

/-- Paper: a:weyl-inverse. The tensor test has an exact finite expansion. -/
theorem tupleKernel_expansion {m : ℕ} (L : ℕ) (I : CircleArc)
    (x : Fin m → UnitAddCircle) :
    (tupleKernel L I x : ℂ) =
      ∑ v : TupleFrequency m L, (tupleCoefficient I v : ℂ) * tupleCharacter v x := by
  classical
  unfold tupleKernel
  rw [Complex.ofReal_prod]
  have hsum (i : Fin m) : (positiveArcKernel L I (x i) : ℂ) =
      ∑ n : Frequency L, (positiveArcCoefficient L I n.val : ℂ) * fourier n.val (x i) := by
    rw [positiveArcKernel_expansion]
    exact (Finset.sum_coe_sort (fejerFrequencies L)
      (fun n => (positiveArcCoefficient L I n : ℂ) * fourier n (x i))).symm
  simp_rw [hsum]
  rw [Fintype.prod_sum (fun (i : Fin m) (n : Frequency L) =>
    (positiveArcCoefficient L I n.val : ℂ) * fourier n.val (x i))]
  apply Finset.sum_congr rfl
  intro v _
  simp only [tupleCoefficient, tupleCharacter, Finset.prod_mul_distrib, Complex.ofReal_prod]

/-- Paper: a:weyl-inverse. -/
theorem tupleKernel_nonneg {m : ℕ} (L : ℕ) (I : CircleArc)
    (x : Fin m → UnitAddCircle) : 0 ≤ tupleKernel L I x :=
  Finset.prod_nonneg (fun _ _ => positiveArcKernel_nonneg _ _ _)

/-- Paper: a:weyl-inverse. One far coordinate makes the whole product small. -/
theorem tupleKernel_far_bound {m L : ℕ} (hL : 0 < L) (I : CircleArc)
    (hI : 0 < I.length) (centered : ∀ y ∈ I.toSet, ‖y‖ ≤ I.length / 2)
    (x : Fin m → UnitAddCircle) (hfar : ∃ i, 2 * I.length < ‖x i‖) :
    tupleKernel L I x ≤ 1 / (4 * (L : ℝ) * I.length) := by
  classical
  obtain ⟨i, hi⟩ := hfar
  have hprod := Finset.prod_le_prod_of_subset_of_le_one₀
    (s := {i}) (t := (univ : Finset (Fin m))) (f := fun j => positiveArcKernel L I (x j))
    (by simp) (fun _ _ => positiveArcKernel_nonneg _ _ _)
    (fun j _ _ => positiveArcKernel_le_one hL I hI (x j))
  have hsingle : tupleKernel L I x ≤ positiveArcKernel L I (x i) := by
    simpa only [Finset.prod_singleton, tupleKernel] using hprod
  exact hsingle.trans (positiveArcKernel_far_bound hL I hI centered (x i) hi)

/-- Paper: a:weyl-inverse. Finite expectation commutes with the tensor expansion. -/
theorem tupleKernel_mean_expansion {Ω : Type*} [Fintype Ω] (p : FiniteLaw Ω)
    {m : ℕ} (L : ℕ) (I : CircleArc) (x : Ω → Fin m → UnitAddCircle) :
    (p.real (fun ω => tupleKernel L I (x ω)) : ℂ) =
      ∑ v : TupleFrequency m L,
        (tupleCoefficient I v : ℂ) * p.complex (fun ω => tupleCharacter v (x ω)) := by
  classical
  have hc : (p.real (fun ω => tupleKernel L I (x ω)) : ℂ) =
      p.complex (fun ω => (tupleKernel L I (x ω) : ℂ)) := by
    simp only [FiniteLaw.real, FiniteLaw.complex, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [hc]
  simp_rw [tupleKernel_expansion]
  rw [p.complex_sum]
  simp_rw [p.complex_const_mul]

/-- Paper: a:weyl-inverse. Failure of simultaneous return forces a large
nonconstant Fourier average, with explicit constants and finite frequencies. -/
theorem exists_large_tuple_mode_of_no_return {Ω : Type*} [Fintype Ω]
    (p : FiniteLaw Ω) {m L : ℕ} (hL : 0 < L) (I : CircleArc) (hI : 0 < I.length)
    (centered : ∀ y ∈ I.toSet, ‖y‖ ≤ I.length / 2)
    (x : Ω → Fin m → UnitAddCircle)
    (hfar : ∀ ω, ∃ i, 2 * I.length < ‖x ω i‖)
    (hcutoff : 1 / (4 * (L : ℝ) * I.length) < I.length ^ m / 2) :
    ∃ v : TupleFrequency m L, v ≠ zeroFrequency m hL ∧
      I.length ^ m / 2 < ‖p.complex (fun ω => tupleCharacter v (x ω))‖ := by
  classical
  have hmean_nonneg := p.real_nonneg (fun ω => tupleKernel_nonneg L I (x ω))
  have hmean := p.real_le_const (1 / (4 * (L : ℝ) * I.length))
    (fun ω => tupleKernel_far_bound hL I hI centered (x ω) (hfar ω))
  have hsmall :
      ‖∑ v : TupleFrequency m L, (tupleCoefficient I v : ℂ) *
        p.complex (fun ω => tupleCharacter v (x ω))‖ <
        tupleCoefficient I (zeroFrequency m hL) / 2 := by
    rw [← tupleKernel_mean_expansion p L I x, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hmean_nonneg, tupleCoefficient_zero hL I hI]
    exact hmean.trans_lt hcutoff
  have hzero : p.complex (fun ω => tupleCharacter (zeroFrequency m hL) (x ω)) = 1 := by
    simp only [tupleCharacter_zero, p.complex_const]
  obtain ⟨v, hv, hlarge⟩ := exists_large_nonconstant_mode (zeroFrequency m hL)
    (tupleCoefficient I) (fun v => p.complex (fun ω => tupleCharacter v (x ω)))
    (tupleCoefficient_nonneg I) (sum_tupleCoefficient_le_one hL I hI)
    (by rw [tupleCoefficient_zero hL I hI]; positivity) hzero hsmall
  exact ⟨v, hv, by simpa only [tupleCoefficient_zero hL I hI] using hlarge⟩

end GelfondSarnak.Recurrence
