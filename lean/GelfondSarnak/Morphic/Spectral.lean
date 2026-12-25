import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Spectral measures of linear isometries

Convention preceding `d:spectral-transport` (Section `sec:morphic`): for an
invariant probability `η`, a measure-preserving map `R` and `F ∈ L²(η)`, the
spectral measure `σ_{F,η,R}` is the finite positive measure on `𝕋 = ℝ/ℤ` with
`∫ e(nt) dσ(t) = ∫ F∘Rⁿ · conj F dη`. For a one-sided system only the
nonnegative autocorrelations are available; they determine the measure.

We work with an arbitrary complex inner product space `H` and a linear isometry
`U` (the Koopman operator of a measure-preserving map, invertible or not).
Mathlib's inner product is conjugate linear in the first argument, so
`∫ F∘Rⁿ · conj F dη = ⟪F, Uⁿ F⟫`.

Absolutely continuous and singular spectral type are defined through the
existence of a spectral measure of the respective type. With this definition
the factor-pullback invariance of the types (part of `d:spectral-transport`)
is proved below for every intertwining linear isometry.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

/-- The circle `𝕋 = ℝ/ℤ`, with Haar probability `volume`. -/
abbrev Circle1 : Type := AddCircle (1 : ℝ)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `σ` is a spectral measure of `v` for the linear isometry `U`:
`∫ e(nt) dσ(t) = ⟪v, Uⁿ v⟫` for every `n ≥ 0`. -/
def IsSpectralMeasure (U : H →ₗᵢ[ℂ] H) (v : H) (σ : Measure Circle1) : Prop :=
  IsFiniteMeasure σ ∧ ∀ n : ℕ, ∫ t, fourier (n : ℤ) t ∂σ = ⟪v, (⇑U)^[n] v⟫_ℂ

/-- `v` has absolutely continuous spectral measure for `U`. -/
def HasACSpectrum (U : H →ₗᵢ[ℂ] H) (v : H) : Prop :=
  ∃ σ : Measure Circle1, IsSpectralMeasure U v σ ∧ σ ≪ (volume : Measure Circle1)

/-- `v` has singular spectral measure for `U`. -/
def HasSingularSpectrum (U : H →ₗᵢ[ℂ] H) (v : H) : Prop :=
  ∃ σ : Measure Circle1, IsSpectralMeasure U v σ ∧ σ ⟂ₘ (volume : Measure Circle1)

/-- The rational points `ℚ/ℤ ⊆ 𝕋`. -/
def rationalPoints : Set Circle1 := Set.range fun q : ℚ => ((q : ℝ) : Circle1)

/-- Eigenvectors of `U` with root-of-unity eigenvalues `e(α)`, `α ∈ ℚ/ℤ`. -/
def rationalEigenvectors (U : H →ₗᵢ[ℂ] H) : Set H :=
  {v | ∃ α ∈ rationalPoints, U v = fourier (1 : ℤ) α • v}

/-- The closed span of all eigenvectors with root-of-unity eigenvalues. -/
def rationalEigenspan (U : H →ₗᵢ[ℂ] H) : Submodule ℂ H :=
  (Submodule.span ℂ (rationalEigenvectors U)).topologicalClosure

instance rationalEigenspan_completeSpace [CompleteSpace H] (U : H →ₗᵢ[ℂ] H) :
    CompleteSpace (rationalEigenspan U) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- The orthogonal projection `𝓡` onto the closed span of the eigenvectors with
root-of-unity eigenvalues (Section `sec:morphic`, proof of `d:main`). -/
def rationalProjection [CompleteSpace H] (U : H →ₗᵢ[ℂ] H) : H →L[ℂ] H :=
  (rationalEigenspan U).starProjection

/-! ### Pullback along intertwining isometries -/

section Pullback

variable {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

theorem iterate_intertwine {U : H →ₗᵢ[ℂ] H} {U' : H' →ₗᵢ[ℂ] H'} (W : H →ₗᵢ[ℂ] H')
    (hW : ∀ v, W (U v) = U' (W v)) (n : ℕ) (v : H) :
    W ((⇑U)^[n] v) = (⇑U')^[n] (W v) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← hW, ih]

/-- Part of Paper: d:spectral-transport (factor pullback). An intertwining
linear isometry preserves autocorrelations, hence spectral measures. -/
theorem IsSpectralMeasure.of_intertwine {U : H →ₗᵢ[ℂ] H} {U' : H' →ₗᵢ[ℂ] H'}
    (W : H →ₗᵢ[ℂ] H') (hW : ∀ v, W (U v) = U' (W v)) {v : H} {σ : Measure Circle1}
    (h : IsSpectralMeasure U v σ) : IsSpectralMeasure U' (W v) σ := by
  refine ⟨h.1, fun n => ?_⟩
  rw [h.2 n, ← iterate_intertwine W hW n v, LinearIsometry.inner_map_map]

/-- Part of Paper: d:spectral-transport. Absolutely continuous spectral type is
preserved under factor pullback. -/
theorem HasACSpectrum.of_intertwine {U : H →ₗᵢ[ℂ] H} {U' : H' →ₗᵢ[ℂ] H'}
    (W : H →ₗᵢ[ℂ] H') (hW : ∀ v, W (U v) = U' (W v)) {v : H}
    (h : HasACSpectrum U v) : HasACSpectrum U' (W v) := by
  obtain ⟨σ, hσ, hac⟩ := h
  exact ⟨σ, hσ.of_intertwine W hW, hac⟩

/-- Part of Paper: d:spectral-transport. Singular spectral type is preserved
under factor pullback. -/
theorem HasSingularSpectrum.of_intertwine {U : H →ₗᵢ[ℂ] H} {U' : H' →ₗᵢ[ℂ] H'}
    (W : H →ₗᵢ[ℂ] H') (hW : ∀ v, W (U v) = U' (W v)) {v : H}
    (h : HasSingularSpectrum U v) : HasSingularSpectrum U' (W v) := by
  obtain ⟨σ, hσ, hs⟩ := h
  exact ⟨σ, hσ.of_intertwine W hW, hs⟩

end Pullback

end

end GelfondSarnak.Morphic
