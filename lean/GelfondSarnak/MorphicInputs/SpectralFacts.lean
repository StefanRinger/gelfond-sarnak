import GelfondSarnak.Morphic.Spectral

/-!
# Standard harmonic analysis used in the proof of `d:spectral-transport`

Mathlib has neither the Herglotz–Bochner theorem for positive-definite sequences (the
spectral measure of a vector under an isometry) nor the Fejér–Riesz factorization of
nonnegative trigonometric polynomials. The proof of `d:spectral-transport`
(Section `sec:morphic`, "Approximate square roots of nonnegative continuous functions on
the circle by trigonometric polynomials …", "The finite covering `t ↦ at` preserves …")
uses exactly the following three standard facts. They are stated here as propositions;
`HerglotzProof.lean`, `SpectralDominationProof.lean` and `CoveringAbsContProof.lean`
prove them.

Sources:
* Herglotz–Bochner: Y. Katznelson, *An Introduction to Harmonic Analysis*, 3rd ed.,
  Cambridge 2004, Ch. I, §7.6 (Herglotz); for isometries via the positive-definite sequence
  `n ↦ ⟪v, Uⁿ v⟫`, `⟪v, U^{-n} v⟫ := conj ⟪v, Uⁿ v⟫`: M. G. Nadkarni, *Spectral Theory of
  Dynamical Systems*, Birkhäuser 1998, Ch. 1 and 2.
* Fejér–Riesz and Fejér: Katznelson, Ch. I, §2 (Fejér kernel) and the Fejér–Riesz theorem
  (e.g. B. Simon, *Orthogonal Polynomials on the Unit Circle*, Part 1, AMS 2005,
  Thm. 1.3.4): every nonnegative trigonometric polynomial is `|P|²` for an analytic
  polynomial `P`, and nonnegative continuous functions are uniform limits of nonnegative
  trigonometric polynomials (Fejér means).
* Finite coverings of the circle: the map `t ↦ at` is measure preserving and `a`-to-one
  (elementary measure theory, e.g. P. Walters, *An Introduction to Ergodic Theory*,
  Springer 1982, §1.1).
-/

set_option autoImplicit false

namespace GelfondSarnak.MorphicInputs

noncomputable section

open MeasureTheory GelfondSarnak.Morphic
open scoped InnerProductSpace

/-- Statement, proved as `herglotzIsometry_holds` in
`MorphicInputs/HerglotzProof.lean` (Herglotz–Bochner for isometries; sources in the
module docstring). Every vector of a complex inner product space has a spectral
measure for every linear isometry. -/
def HerglotzIsometry : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (U : H →ₗᵢ[ℂ] H) (v : H),
    ∃ σ : Measure Circle1, IsSpectralMeasure U v σ

/-- Statement, proved as `spectralDomination_holds` in
`MorphicInputs/SpectralDominationProof.lean` (Fejér–Riesz with Fejér's theorem;
sources in the module docstring). If `∫ |P|² dσ₁ ≤ C ∫ |P|² dσ₂` for every analytic
trigonometric polynomial `P(t) = ∑_{k<K} c_k e(kt)`, then `σ₁ ≤ C σ₂`. -/
def SpectralDomination : Prop :=
  ∀ (σ₁ σ₂ : Measure Circle1) [IsFiniteMeasure σ₁] [IsFiniteMeasure σ₂] (C : ℝ), 0 ≤ C →
    (∀ (K : ℕ) (c : ℕ → ℂ),
      ∫ t, ‖∑ k ∈ Finset.range K, c k * fourier (k : ℤ) t‖ ^ 2 ∂σ₁ ≤
        C * ∫ t, ‖∑ k ∈ Finset.range K, c k * fourier (k : ℤ) t‖ ^ 2 ∂σ₂) →
      σ₁ ≤ ENNReal.ofReal C • σ₂

/-- Statement, proved as `coveringAbsCont_holds` in
`MorphicInputs/CoveringAbsContProof.lean` (finite coverings of the circle; source in the
module docstring). If the image of a finite measure under `t ↦ at` (`a ≥ 1`) is
absolutely continuous, so is the measure. -/
def CoveringAbsCont : Prop :=
  ∀ (a : ℕ), 1 ≤ a → ∀ (σ : Measure Circle1) [IsFiniteMeasure σ],
    σ.map (fun t => a • t) ≪ (volume : Measure Circle1) → σ ≪ (volume : Measure Circle1)

end

end GelfondSarnak.MorphicInputs
