import GelfondSarnak.Morphic.Spectral

/-!
# Standard spectral theory not available in Mathlib

Mathlib (at the pinned commit) has neither Herglotz's theorem for positive definite sequences nor
spectral measures of unitary operators or isometries. The two facts used by the concluding proofs of
`d:main` and `d:block` are stated here with their sources and proved in
`MorphicInputs/LebesgueDecompositionProof.lean` and `MorphicInputs/RationalSpectralProof.lean`.

Sources.
* Herglotz: Y. Katznelson, *An Introduction to Harmonic Analysis*, 3rd ed.,
  Cambridge 2004, Chapter I, §7 (positive definite sequences, Herglotz's
  theorem): a positive definite sequence is the Fourier–Stieltjes sequence of a
  unique positive measure on `𝕋`.
* Wold decomposition of an isometry into a unitary part and a unilateral
  shift: B. Sz.-Nagy, C. Foiaş, H. Bercovici, L. Kérchy, *Harmonic Analysis of
  Operators on Hilbert Space*, 2nd ed., Springer 2010, Theorem I.1.1.
* Lebesgue decomposition of the spectral measure of a unitary operator,
  `H = H_ac ⊕ H_s` with mutually orthogonal invariant summands, and the
  identification of the spectral subspace of a countable set of atoms with the
  closed span of the corresponding eigenvectors: M. Queffélec, *Substitution
  Dynamical Systems: Spectral Analysis*, 2nd ed., LNM 1294, Springer 2010,
  Chapter 2 (spectral theory of unitary operators, maximal spectral type);
  equivalently M. G. Nadkarni, *Spectral Theory of Dynamical Systems*,
  Birkhäuser 1998, Chapters 1–2.

For an isometry the shift part of the Wold decomposition has absolutely
continuous spectral measures (constant density on each wandering summand), so
both statements below hold for every linear isometry of a Hilbert space; this
is also the content of the paragraph "One-sided points, factors, and tags" of
Appendix E for Koopman operators of one-sided systems.
-/

set_option autoImplicit false

namespace GelfondSarnak.MorphicInputs

open MeasureTheory GelfondSarnak.Morphic
open scoped InnerProductSpace

/-- Statement, proved as `lebesgueSpectralDecomposition_holds` in
`MorphicInputs/LebesgueDecompositionProof.lean` (spectral theory; sources in the module docstring).
For a linear isometry `U` of a complex Hilbert space every vector splits as an absolutely continuous
plus a singular vector, and absolutely continuous vectors are orthogonal to singular vectors. -/
def LebesgueSpectralDecomposition : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : H →ₗᵢ[ℂ] H),
    (∀ v : H, ∃ a s : H, v = a + s ∧ HasACSpectrum U a ∧ HasSingularSpectrum U s) ∧
    (∀ a s : H, HasACSpectrum U a → HasSingularSpectrum U s → ⟪a, s⟫_ℂ = 0)

/-- Statement, proved as `rationalSpectralSubspace_holds` in
`MorphicInputs/RationalSpectralProof.lean` (spectral theory; sources in the module docstring). If
the spectral measure of `v` is an absolutely continuous measure plus a measure carried by `ℚ/ℤ`,
then `v - 𝓡 v` has absolutely continuous spectrum, where `𝓡` is the orthogonal projection onto the
closed span of the eigenvectors with root-of-unity eigenvalues. -/
def RationalSpectralSubspace : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : H →ₗᵢ[ℂ] H) (v : H) (σac σr : Measure Circle1),
    IsSpectralMeasure U v (σac + σr) → σac ≪ (volume : Measure Circle1) →
      σr rationalPointsᶜ = 0 → HasACSpectrum U (v - rationalProjection U v)

end GelfondSarnak.MorphicInputs
