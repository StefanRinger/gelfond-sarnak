import GelfondSarnak.Barge.Main
import GelfondSarnak.Unconditional.GRHProved
import GelfondSarnak.MainTheorems.SmallCoefficients
import GelfondSarnak.PisotNumeration.MasterC
import GelfondSarnak.Morphic.Master
import GelfondSarnak.SpectralGap.MasterE
import GelfondSarnak.Effective.Main
import GelfondSarnak.Power.PowerGlobalConclusion
import GelfondSarnak.Transfer.PolynomialGlobalConclusion
import GelfondSarnak.Targets.Theorems
import GelfondSarnak.GRH.PolynomialHigherMinorArcs
import GelfondSarnak.GRH.MangoldtProgressions

/-!
# The master theorems, without hypotheses

The proofs of the master theorems use the following statements as hypotheses. All of them are proved
in the library, and this file inserts the proofs:

* `Pisot.WeakFiniteness` (Barge, ETDS 38 (2018), Corollary 17):
  `Barge.weakFiniteness_holds`.
* `PisotNumeration.CSmallCoefficientsStatement` (Lemma `c:small-coefficients` and `c:negative-frequency`;
  fixed-form Subspace Theorem): `MainTheorems.cSmallCoefficientsStatement_holds`.
* `GRHDirichlet` (Dirichlet GRH; `openai/math`, vendored under `Vendor/OAI/`):
  `Unconditional.grhDirichlet`, and with it the prime number theorem and the cancellation of
  the Möbius function in arithmetic progressions.

Theorem B with its coefficient-uniform form, the main word theorem and Theorem E need none of these
statements; they are restated here. The affine clause of master:B is
`Transfer.rationalAffine_digit_words`, and master:A (i) is
`Arithmetic.common_weight_transfer_progressions`. This file contains the master theorems only; the
other numbered results of the paper are proved in the directories of their sections.
-/

set_option autoImplicit false

namespace GelfondSarnak.MainTheorems

open GelfondSarnak.Morphic

/-- Paper: master:D (Sarnak for morphic sequences, uniform linear orthogonality, factors, block
form). The only hypothesis of `master_D`, Barge's weak finiteness, is proved in
`Barge/Main.lean`. -/
theorem masterD :
    (∀ (P : MorphicPresentation) (D : ℕ), 1 ≤ D → ∀ (F : C(P.OrbitClosure, ℂ)) (u : ℕ → ℂ),
      CoprimeMultiplicative u → ProgressionAperiodic u →
        UniformLinearOrthogonality P D F u) ∧
    (∀ (P : MorphicPresentation) (D : ℕ), 1 ≤ D → ∀ (Y : Type) [TopologicalSpace Y]
      (S : Y → Y) (φ : C(P.OrbitClosure, Y)), Function.Surjective φ →
      (∀ x, φ (P.orbitShift x) = S (φ x)) → ∀ (G : C(Y, ℂ)) (u : ℕ → ℂ),
      CoprimeMultiplicative u → ProgressionAperiodic u →
        FactorUniformLinearOrthogonality S D G u) ∧
    (∀ (P : MorphicPresentation) (D : ℕ), 1 ≤ D → ∀ F : C(P.OrbitClosure, ℂ),
      BlockOrthogonality P D F (fun _ => mobiusC) ∧
        BlockOrthogonality P D F (fun _ => liouvilleC)) :=
  master_D ⟨⟨Barge.weakFiniteness_holds⟩⟩

/-- Paper: master:C (Pisot digit tables, orbit theorems, prime means; parts (i)–(iii) and the
uniform form of (iii)), without hypotheses: weak finiteness (Barge), Dirichlet GRH
(`openai/math`) and Lemma `c:small-coefficients` (Subspace Theorem) are proved. -/
theorem masterC : PisotNumeration.MasterC :=
  PisotNumeration.masterC_holds Barge.weakFiniteness_holds Unconditional.grhDirichlet
    cSmallCoefficientsStatement_holds

/-- Paper: master:E, first sentence: every primitive substitution on two letters has purely
singular spectrum for every nontrivial word output. -/
theorem masterE_binary_purelySingular (σ : Spectral.Substitution (Fin 2))
    (hprim : Spectral.IsPrimitive σ) (b : ℕ) (π : Spectral.WordOutput 2 b)
    (hπ : Spectral.NontrivialOutput π) (μ : MeasureTheory.Measure (ℤ → Fin b))
    (hProbability : MeasureTheory.IsProbabilityMeasure μ)
    (hSupport : μ (Spectral.outputSpaceTwo σ π)ᶜ = 0)
    (hInvariant : MeasureTheory.MeasurePreserving Spectral.shiftTwo μ μ) :
    Spectral.HasPurelySingularSpectrum Spectral.shiftTwo μ :=
  Spectral.primitive_binary_purelySingular_two σ hprim b π hπ μ hProbability hSupport hInvariant

/-- Paper: master:E, last sentence, and e:effective: positive rational savings and computable
constants are found by a terminating search for finite certificates, checked in exact rational
arithmetic, for the full-torus moments, the word estimates and every positive integral line
(first moments, almost sure exponents and all matrix subproducts). -/
theorem masterE_effective {d b : ℕ} (σ : Spectral.Substitution (Fin d)) (θ : ℝ)
    (hprim : Spectral.IsPrimitive σ) (hθ : Spectral.IsPositivePerronValue σ θ)
    (hclass : (Spectral.IrreducibleIncidence σ ∧ Spectral.PisotIncidence σ θ) ∨ d = 2)
    (π : Spectral.WordOutput d b) (hπ : Spectral.NontrivialOutput π) :
    (∃ h : Spectral.EffTerminates σ .torus,
      Spectral.effCheck σ .torus (Spectral.effRun σ .torus h) = true ∧
      0 < (Spectral.effRun σ .torus h).momentSaving ∧
      Spectral.EffBase.torus.Products σ θ ((Spectral.effRun σ .torus h).const σ)
        (Spectral.effRun σ .torus h).rate (Spectral.effRun σ .torus h).gamma ∧
      Spectral.EffBase.torus.MomentBound σ θ ((Spectral.effRun σ .torus h).momentConst σ)
        (Spectral.effRun σ .torus h).momentSaving) ∧
    (∃ h : Spectral.EffWordTerminates σ π,
      Spectral.effWordCheck σ π (Spectral.effWordRun σ π h) = true ∧
      0 < (Spectral.effWord σ π (Spectral.effWordRun σ π h)).epsilon ∧
      0 < (Spectral.effWord σ π (Spectral.effWordRun σ π h)).delta ∧
      Spectral.EffWordBound σ θ π (Spectral.effWord σ π (Spectral.effWordRun σ π h))) ∧
    ∀ u : Fin d → ℕ, (∀ i, 0 < u i) → ∃ h : Spectral.EffTerminates σ (.line u),
      Spectral.effCheck σ (.line u) (Spectral.effRun σ (.line u) h) = true ∧
      0 < (Spectral.effRun σ (.line u) h).momentSaving ∧
      (Spectral.EffBase.line u).Products σ θ ((Spectral.effRun σ (.line u) h).const σ)
        (Spectral.effRun σ (.line u) h).rate (Spectral.effRun σ (.line u) h).gamma ∧
      (Spectral.EffBase.line u).MomentBound σ θ
        ((Spectral.effRun σ (.line u) h).momentConst σ)
        (Spectral.effRun σ (.line u) h).momentSaving :=
  Spectral.effective_savings σ θ hprim hθ hclass π hπ

/-- Paper: master:B. -/
theorem mainTheorem (data : Targets.MainData) : Targets.MainConclusion data :=
  GelfondSarnak.mainTheorem PowerTransfer.allInputs_globalDigitalEstimate data

/-- Paper: b:digital-estimate. -/
theorem digitalEstimateTheorem (data : Targets.GlobalData) (input : Targets.AdmissibleInput) :
    Targets.GlobalConclusion data input :=
  GelfondSarnak.digitalEstimateTheorem PowerTransfer.allInputs_globalDigitalEstimate data input

/-- Paper: b:digital-estimate, b:glob-coefficient-uniformity. -/
theorem digitalEstimateTheorem_coefficientUniform (data : Targets.GlobalData) (degree : ℕ)
    (degree_at_least_two : 2 ≤ degree) (leadingLower coefficientPower : ℝ)
    (leadingLower_pos : 0 < leadingLower) (coefficientPower_pos : 0 < coefficientPower) :
    Targets.CoefficientUniformConclusion data degree leadingLower coefficientPower :=
  GelfondSarnak.digitalEstimateTheorem_coefficientUniform Transfer.polynomial_uniformDigitalEstimate data
    degree degree_at_least_two leadingLower coefficientPower leadingLower_pos coefficientPower_pos

/-- Paper: a:grh-progression (power saving for `μ`, `λ` and `Λ` in progressions). -/
theorem progressionEstimate : GRH.ProgressionEstimate :=
  GRH.progressionEstimate_of_GRH Unconditional.grhDirichlet

/-- Paper: a:polynomial-twist in every degree. -/
theorem polynomialTwistEstimate (degree : ℕ) : GRH.PolynomialTwistEstimate degree :=
  GRH.grh_polynomialTwistEstimate_all_degrees Unconditional.grhDirichlet degree

end GelfondSarnak.MainTheorems
