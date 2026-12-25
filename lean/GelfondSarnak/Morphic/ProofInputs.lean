import GelfondSarnak.Morphic.Empirical
import GelfondSarnak.Morphic.Statements
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import GelfondSarnak.MorphicInputs.SpectralStandard
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import LambertDigits.Correlation.Interface.Basic
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Basic
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.MertensScale
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.QualitativePrimeScale
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.WeightedRoughFourier
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.Dilation
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.ResidueExpansion

/-!
# Statements of Appendix E

Each definition below is a proposition stating one step of Appendix E
(`app:morphic`) or of the concluding proofs in Section `sec:morphic`. The
intermediate theorems take them as hypotheses; the docstrings give the theorems which
prove them. The list follows the order of the appendix:

* `d:transfer-section`: `JointLimitInvariance` (invariance of joint limits,
  "by telescoping between the exceptions"), `ACTransfer` (`d:ac-transfer`);
* `d:weight-section`: `d:weight-spectrum` is `WeightSpectrumRational` in
  `Morphic/WeightIntervals.lean`;
* `d:completion`: `RationalPairing` (`d:rational-pairing`);
* proof of `d:main`: `MainExtraction` (reduction of a failure to a joint
  empirical limit with nonzero pairing);
* proof of `d:block`: `BlockExtraction` (tagged block array with sublinear
  resets) and `TwoPointFlatSpectrum` (flat coordinate spectrum from
  `d:two-point`).

The types of two theorems of `LambertDigits` are abbreviated at the end of this file. The standard
spectral statements are in `GelfondSarnak.MorphicInputs.SpectralStandard`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace

/-- Statement, proved (`jointLimitInvariance`).
Paper: d:joint-limit (sentence after the display): every
joint empirical limit is `T^D × S`-invariant, by telescoping between the
`o(N)` resets. -/
def JointLimitInvariance : Prop :=
  ∀ (P : MorphicPresentation) (D : ℕ) (d : EmpiricalData P), d.Standing → d.FewResets D →
    ∀ ξ : Measure P.JointPoint, IsJointLimit d ξ → MeasurePreserving (P.jointStep D) ξ ξ

/-- Statement, proved (`acTransfer_of`).
Paper: d:ac-transfer (Theorem "The absolutely continuous
part"). For arbitrary uniformly bounded multiplicative arrays, every joint
empirical limit along intervals of positive lower relative length, with `o(N)`
resets and a finite tag constant between resets, satisfies
`∫ F(x) conj(B(y)) dξ = 0` whenever `F ∈ L²(ξ_X)` has absolutely continuous
spectral measure for `T^D` (identity on the tag). No two-point assumption. -/
def ACTransfer : Prop :=
  ∀ (P : MorphicPresentation) (D : ℕ), 1 ≤ D →
    ∀ d : EmpiricalData P, d.Standing → d.FewResets D → d.FiniteTags →
    ∀ ξ : Measure P.JointPoint, IsJointLimit d ξ →
    ∀ (hR : MeasurePreserving (P.sysStep D) (ξ.map Prod.fst) (ξ.map Prod.fst))
      (hB : MemLp coord0 2 (ξ.map Prod.snd)) (F : Lp ℂ 2 (ξ.map Prod.fst)),
      HasACSpectrum (koopman hR) F →
        ⟪pullSnd ξ (hB.toLp coord0), pullFst ξ F⟫_ℂ = 0

/-- Statement, proved (`rationalPairing_of`). Paper: d:rational-pairing. For fixed
bounded multiplicative progression-aperiodic `g`, in joint empirical limits of
`(T^{Dn} y_j, S^n conj g)` over intervals of positive lower relative length, the
rational spectral projection `𝓡B` of the weight coordinate is orthogonal to every
`L²` function of the system variable. -/
def RationalPairing : Prop :=
  ∀ (P : MorphicPresentation) (D : ℕ), 1 ≤ D → ∀ g : ℕ → ℂ,
    CoprimeMultiplicative g → ProgressionAperiodic g →
    ∀ (d : EmpiricalData P) (base : ℕ → P.OrbitClosure), d.Standing →
      (∀ j n, d.point j n = (P.orbitShift^[D * n] (base j), 0)) →
      (∀ j n, d.weight j n = conj (g n)) →
    ∀ ξ : Measure P.JointPoint, IsJointLimit d ξ →
    ∀ (hS : MeasurePreserving shift2 (ξ.map Prod.snd) (ξ.map Prod.snd))
      (hB : MemLp coord0 2 (ξ.map Prod.snd)) (G : Lp ℂ 2 (ξ.map Prod.fst)),
      ⟪pullSnd ξ (rationalProjection (koopman hS) (hB.toLp coord0)), pullFst ξ G⟫_ℂ = 0

/-- Statement, proved (`mainExtraction`).
Paper, proof of d:main (first sentences): uniform
approximation and boundedness reduce a failure of `master:D` to intervals of
limiting relative length `c > 0` with a nonzero limiting normalized sum; the
resulting joint empirical limit `ξ` of `(T^{Dn} y_j, S^n conj g)` has
`∫ F(x) conj(B(y)) dξ ≠ 0`. -/
def MainExtraction : Prop :=
  ∀ (P : MorphicPresentation) (D : ℕ) (F : C(P.OrbitClosure, ℂ)) (g : ℕ → ℂ),
    1 ≤ D → BoundedSeq g → ¬ UniformLinearOrthogonality P D F g →
    ∃ (d : EmpiricalData P) (base : ℕ → P.OrbitClosure),
      Tendsto d.N atTop atTop ∧ (∀ j, 1 ≤ d.lo j) ∧ (∀ j, d.hi j ≤ d.N j) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, c * d.N j ≤ (d.window j).card) ∧
      (∀ j n, d.point j n = (P.orbitShift^[D * n] (base j), 0)) ∧
      (∀ j n, d.weight j n = conj (g n)) ∧
      ∃ ξ : Measure P.JointPoint, IsJointLimit d ξ ∧
        ∃ (hF : MemLp (fun p : P.SysPoint => F p.1) 2 (ξ.map Prod.fst))
          (hB : MemLp coord0 2 (ξ.map Prod.snd)),
          ⟪pullSnd ξ (hB.toLp coord0), pullFst ξ (hF.toLp _)⟫_ℂ ≠ 0

/-- Statement, proved (`blockExtraction`).
Paper, proof of d:block (second paragraph): if `d:block-eq`
fails, select a maximizing point on every block and a tag in `{1,-1,i,-i}`
rotating the block sum; following the point with step `D` and keeping the tag
constant on the block gives a tagged array with at most `J_N - 1 = o(N)`
resets, whose full joint limit (with conjugated weights and observable
`(x,z) ↦ z F(x)`) has nonzero pairing. -/
def BlockExtraction : Prop :=
  ∀ (P : MorphicPresentation) (D : ℕ) (F : C(P.OrbitClosure, ℂ)) (b : ℕ → ℕ → ℂ)
    (C : ℝ), 1 ≤ D → (∀ N n, ‖b N n‖ ≤ C) → ¬ BlockOrthogonality P D F b →
    ∃ (d : EmpiricalData P) (Ns : ℕ → ℕ), StrictMono Ns ∧
      (∀ j, d.N j = Ns j) ∧ (∀ j, d.lo j = 1) ∧ (∀ j, d.hi j = Ns j) ∧
      (∀ j n, d.weight j n = conj (b (Ns j) n)) ∧ d.FewResets D ∧ d.FiniteTags ∧
      ∃ ξ : Measure P.JointPoint, IsJointLimit d ξ ∧
        ∃ (hΦ : MemLp (fun p : P.SysPoint => p.2 * F p.1) 2 (ξ.map Prod.fst))
          (hB : MemLp coord0 2 (ξ.map Prod.snd)),
          ⟪pullSnd ξ (hB.toLp coord0), pullFst ξ (hΦ.toLp _)⟫_ℂ ≠ 0

/-- Statement, proved (`twoPointFlatSpectrum`).
Paper, proof of d:block (first paragraph): under
`d:two-point`, in a full empirical limit the coordinate has spectral measure
`c₀ dt`; each nonzero Fourier coefficient vanishes. -/
def TwoPointFlatSpectrum : Prop :=
  ∀ (P : MorphicPresentation) (d : EmpiricalData P) (b : ℕ → ℕ → ℂ) (Ns : ℕ → ℕ),
    StrictMono Ns → (∀ j, d.lo j = 1) → (∀ j, d.hi j = Ns j) →
    (∀ j n, d.weight j n = conj (b (Ns j) n)) → (∃ C : ℝ, ∀ N n, ‖b N n‖ ≤ C) →
    TwoPointCondition b →
    ∀ ξ : Measure P.JointPoint, IsJointLimit d ξ →
    ∀ (hS : MeasurePreserving shift2 (ξ.map Prod.snd) (ξ.map Prod.snd))
      (hB : MemLp coord0 2 (ξ.map Prod.snd)),
      HasACSpectrum (koopman hS) (hB.toLp coord0)

end

end GelfondSarnak.Morphic

/-! ## Statements of two `LambertDigits` theorems

The two propositions below abbreviate the types of two theorems of `LambertDigits`
(`StefanRinger/erdos-borwein-lambert-digits`, commit
`c71cbfc0124c4b0a50bb669d94f092af56ac11f6`, folder `lean/`); both are proved in
`GelfondSarnak.Morphic.TwoPointInputs` (`qualitativeRoughFourier_holds`,
`residueIndicatorComponents_holds`). -/

namespace GelfondSarnak.Morphic

section
open Finset Filter MeasureTheory
open scoped BigOperators ComplexConjugate
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations

/-- The type of `PrimeReciprocalInput.qualitative_rough_fourier` in the namespace
`LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations`
(`.../TwoPoint/Bounds/QualitativeRoughFourier.lean`; OAI Lemma 12.3 with (12.10), the
qualitative rough multiplier estimate, under Mertens' second theorem
`PrimeReciprocalInput`). Proved in `GelfondSarnak.Morphic.TwoPointInputs` as
`qualitativeRoughFourier_holds`. -/
def QualitativeRoughFourierStatement : Prop :=
  PrimeReciprocalInput →
    ∃ U V : ℝ, 0 < U ∧ 0 < V ∧ ∀ᶠ B : ℝ in atTop,
      ∀ (D h : ℕ), (1 / 2 : ℝ) * Real.exp (B ^ (9999 / 10000 : ℝ)) ≤ D → 0 < h →
      ∀ (Z : Finset ℕ) (c : ℕ → ℂ),
      (∀ z ∈ Z, D ≤ z ∧ z < D + D ∧
        HasNoPrimeFactorBelow (Real.exp (B ^ (9999 / 10000 : ℝ))) z) →
      (∀ z ∈ Z, ‖c z‖ ≤ 1) →
      (∀ θ, ‖weightedRoughFourier Z c h θ‖ ≤
        U * (Real.log B / B ^ (9999 / 10000 : ℝ))) ∧
      (∫ θ, ‖weightedRoughFourier Z c h θ‖ ^ 4 ∂AddCircle.haarAddCircle) ≤
        V / (D : ℝ) * (Real.log B / B ^ (9999 / 10000 : ℝ)) ^ 4

/-- The type of `residue_indicator_eq_components` in the namespace
`LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations`
(`.../TwoPoint/Bounds/ResidueExpansion.lean`; OAI Lemmas 18.2–18.3 with
(18.3)–(18.5), the expansion of a residue indicator into characters and dilation
components). Proved in `GelfondSarnak.Morphic.TwoPointInputs` as
`residueIndicatorComponents_holds`. -/
def ResidueIndicatorComponentsStatement : Prop :=
  ∀ (l b n : ℕ), 0 < l → 0 < n →
    (if n % l = b % l then (1 : ℂ) else 0) =
      ((l / b.gcd l).totient : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ (l / b.gcd l),
          ∑ E ∈ (b.gcd l).primeFactors.powerset,
            (conj (naturalCharacter χ (b / b.gcd l)) * (-1 : ℂ) ^ E.card) *
              dilationComponent (b.gcd l) (naturalCharacter χ) E n

end

end GelfondSarnak.Morphic
