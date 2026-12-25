import GelfondSarnak.Automata.HaarFourierCorrelation
import GelfondSarnak.Carry.HaarModels
import Mathlib.Analysis.Fourier.ZMod

/-!
# The normalized finite Fourier transform of actual automaton tables

This file keeps the original finite-grid function throughout the Fourier
argument. The character mass of a progression is separated from the
coefficient estimate obtained from its original Haar cube.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical MeasureTheory MeasureTheory.Measure
open scoped BigOperators ComplexConjugate

local instance gridFourierMeasurableAdd (Q : ℕ) [NeZero Q] : MeasurableAdd (ZMod Q) where
  measurable_const_add _ := measurable_of_countable _
  measurable_add_const _ := measurable_of_countable _

local instance gridFourierMeasurableAdd₂ (Q : ℕ) [NeZero Q] : MeasurableAdd₂ (ZMod Q) where
  measurable_add := measurable_of_countable _

/-- The normalized Fourier coefficient on the original residue grid. -/
def normalizedGridFourier {Q : ℕ} [NeZero Q] (f : ZMod Q → ℂ) (frequency : ZMod Q) : ℂ :=
  (Q : ℂ)⁻¹ * ZMod.dft f frequency

/-- The unitary character used by the normalized finite Fourier transform. -/
def gridFourierCharacter {Q : ℕ} [NeZero Q] (frequency : ZMod Q) : AddChar (ZMod Q) ℂ :=
  AddChar.mulShift ZMod.stdAddChar (-frequency)

/-- Paper: b:aut-progressions. Every actual finite-grid Fourier
character has unit norm, including the zero frequency. -/
theorem norm_gridFourierCharacter {Q : ℕ} [NeZero Q] (frequency x : ZMod Q) :
    ‖gridFourierCharacter frequency x‖ = 1 := by
  simp only [gridFourierCharacter, AddChar.mulShift_apply, ZMod.stdAddChar_apply,
    Circle.norm_coe]

/-- Paper: b:aut-progressions. Normalized finite Fourier
coefficients are exactly the original grid Haar integrals. -/
theorem normalizedGridFourier_eq_integral {Q : ℕ} [NeZero Q]
    (f : ZMod Q → ℂ) (frequency : ZMod Q) :
    normalizedGridFourier f frequency =
      ∫ x, f x * gridFourierCharacter frequency x ∂gridHaarMeasure Q := by
  rw [integral_gridHaarMeasure]
  unfold normalizedGridFourier
  rw [ZMod.dft_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  simp only [gridFourierCharacter, AddChar.mulShift_apply, smul_eq_mul]
  rw [show -frequency * x = -(x * frequency) by ring, mul_comm]

/-- Paper: b:aut-progressions. The square of every normalized
Fourier coefficient is bounded by the actual two-point window correlation. -/
theorem normalizedGridFourier_norm_sq_le {Q : ℕ} [NeZero Q]
    (f : ZMod Q → ℂ) (hbound : ∀ x, ‖f x‖ ≤ 1) (frequency : ZMod Q) :
    ‖normalizedGridFourier f frequency‖ ^ 2 ≤
      functionWindowCorrelation (gridHaarMeasure Q) f 1 := by
  rw [normalizedGridFourier_eq_integral]
  exact haar_fourier_norm_sq_le_correlation (gridHaarMeasure Q) f
    (measurable_of_countable _) hbound (gridFourierCharacter frequency)
    (measurable_of_countable _) (norm_gridFourierCharacter frequency)

/-- Paper: b:aut-progressions. Exact Fourier inversion for the
original function uses its normalized coefficients and the original grid. -/
theorem normalizedGridFourier_inversion {Q : ℕ} [NeZero Q]
    (f : ZMod Q → ℂ) (x : ZMod Q) :
    f x = ∑ frequency : ZMod Q,
      ZMod.stdAddChar (x * frequency) * normalizedGridFourier f frequency := by
  have h := congrFun ((ZMod.dft (N := Q)).symm_apply_apply f) x
  rw [ZMod.invDFT_apply, smul_eq_mul, Finset.mul_sum] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro frequency hfrequency
  simp only [smul_eq_mul, normalizedGridFourier]
  rw [mul_comm frequency x]
  ring

/-- Paper: b:aut-progressions. The sum along any actual finite
list of grid points is its exact finite Fourier expansion. -/
theorem sum_eq_normalizedGridFourier {Q : ℕ} [NeZero Q] {ι : Type*}
    (indices : Finset ι) (points : ι → ZMod Q) (f : ZMod Q → ℂ) :
    (∑ i ∈ indices, f (points i)) =
      ∑ frequency : ZMod Q,
        (∑ i ∈ indices, ZMod.stdAddChar (points i * frequency)) *
          normalizedGridFourier f frequency := by
  calc
    _ = ∑ i ∈ indices, ∑ frequency : ZMod Q,
        ZMod.stdAddChar (points i * frequency) * normalizedGridFourier f frequency := by
      apply Finset.sum_congr rfl
      intro i hi
      exact normalizedGridFourier_inversion f (points i)
    _ = _ := by rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]

/-- Paper: b:aut-progressions. A uniform Fourier coefficient
bound controls any actual finite sum by the exact character mass of its
original points. No restriction or conditioning of a measure is used. -/
theorem norm_sum_le_fourier_character_mass {Q : ℕ} [NeZero Q] {ι : Type*}
    (indices : Finset ι) (points : ι → ZMod Q) (f : ZMod Q → ℂ)
    (bound : ℝ) (hbound : ∀ frequency, ‖normalizedGridFourier f frequency‖ ≤ bound) :
    ‖∑ i ∈ indices, f (points i)‖ ≤
      bound * ∑ frequency : ZMod Q,
        ‖∑ i ∈ indices, ZMod.stdAddChar (points i * frequency)‖ := by
  rw [sum_eq_normalizedGridFourier]
  calc
    _ ≤ ∑ frequency : ZMod Q,
        ‖(∑ i ∈ indices, ZMod.stdAddChar (points i * frequency)) *
          normalizedGridFourier f frequency‖ := norm_sum_le _ _
    _ ≤ ∑ frequency : ZMod Q,
        ‖∑ i ∈ indices, ZMod.stdAddChar (points i * frequency)‖ * bound := by
      apply Finset.sum_le_sum
      intro frequency hfrequency
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hbound frequency) (norm_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, mul_comm]

end
end GelfondSarnak.Automata
