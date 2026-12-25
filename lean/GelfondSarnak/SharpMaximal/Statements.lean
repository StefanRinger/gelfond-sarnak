import GelfondSarnak.SpectralGap.Interface

/-!
# Corollary e:maximal-second-sharp

This file contains the statements. The proofs are in `SharpMaximal/Sharp.lean`
(`maximalSecondSharpCorollary_holds`).

Paper: `sections/spectral-maximal-sharp.tex`, Corollary `e:maximal-second-sharp`
("Maximal second moment and sharper interpolation"):

> For every primitive substitution and every fixed nontrivial word output `π`, including erasing
> outputs, one has `∫_𝕋 A_{H,l}(t)² dt ≤ C_{π,l} H` (`H ≥ 2`, `l ≥ 1`) (e:maximal-second-no-log).
> The maximum in the definition of `A_{H,l}` includes all orbit points, interval origins, and
> one-bounded tables of width `l` before integration. Under the hypotheses of Theorem master:E,
> its strict moment conclusion also holds with the larger saving
> `κ_s^sharp = min {s ε_π, (1 - s/2) δ_π} > 0` (`0 < s < 2`). The exceptional sets, their order
> of choice, and the common carrier are unchanged.

The paper proves the first part with the finite Carleson–Hunt inequality e:maximal-second-sharp.
The Lean proof (`SharpMaximal/LevelMajorant.lean`, `SharpMaximal/SecondMoment.lean`) does not use
it: the prefix sums of a substitution word are dominated by the sum over the levels of the complete
level words, whose `L²` norms form a geometric series.

* `MaximalSecondNoLogStatement`: e:maximal-second-no-log, for the maximal function
  `maximalWordSumTwo`/`maximalWordSumOne` of the paper (eq:main-word-maximum, origin `0`, all orbit
  points and tables) and for the maximal functions `maximalIntervalSumTwo`/`maximalIntervalSumOne`
  which in addition take the supremum over all interval origins.
* `SharpMomentConclusion W`: the strict moment conclusion of master:E (field `moments` of
  `WordSpectralConclusion`) with `κ_s^sharp` in place of `κ_s = κ_s^sharp / 2`, for the
  exponents `ε_π = W.epsilon`, `δ_π = W.delta` of the given word conclusion `W`.
* `MaximalSecondSharpStatement`: every word conclusion `W` of a primitive substitution has the
  sharp moments with its own `ε, δ` (so the exceptional sets, their order of choice and the
  carrier of `W` are literally unchanged).
* `MaximalSecondSharpMasterEStatement`: the corollary in the paper's form: under the hypotheses of
  master:E (as in `MainTheorems.masterE_effective`: primitive with positive Perron value, and irreducible
  Pisot or two letters) there is a word conclusion `W` of master:E which also has the sharp
  moments.
* `MaximalSecondSharpCorollaryStatement`: the conjunction of the three corollary statements.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.SharpMaximal

open MeasureTheory
open GelfondSarnak.Spectral

/-! ## Maximal functions with all interval origins -/

/-- Paper: e:maximal-second-sharp and eq:main-word-maximum. The two-sided maximal function with
the supremum over all orbit points, all interval origins `a ∈ ℤ` and all one-bounded tables of
width `l`, taken before integration. The set is bounded by `H` (`bddAbove_maximalIntervalSumTwo`)
and the function is continuous (`continuous_maximalIntervalSumTwo`), both in
`SharpMaximal/Maximal.lean`. -/
def maximalIntervalSumTwo {d b : ℕ} (σ : Substitution (Fin d)) (π : WordOutput d b)
    (H l : ℕ) (t : FrequencyCircle) : ℝ :=
  sSup {r | ∃ x ∈ outputSpaceTwo σ π, ∃ a : ℤ, ∃ F : (Fin l → Fin b) → ℂ,
    (∀ w, ‖F w‖ ≤ 1) ∧ r = ‖cylinderSumTwo x a H l F t‖}

/-- Paper: e:maximal-second-sharp. The one-sided maximal function with the supremum over all
orbit points, all interval origins `a ∈ ℕ` and all one-bounded tables of width `l`. The set is
bounded by `H` (`bddAbove_maximalIntervalSumOne`) and the function is continuous
(`continuous_maximalIntervalSumOne`). -/
def maximalIntervalSumOne {d b : ℕ} (σ : Substitution (Fin d)) (π : WordOutput d b)
    (H l : ℕ) (t : FrequencyCircle) : ℝ :=
  sSup {r | ∃ x ∈ outputSpaceOne σ π, ∃ a : ℕ, ∃ F : (Fin l → Fin b) → ℂ,
    (∀ w, ‖F w‖ ≤ 1) ∧ r = ‖cylinderSumOne x a H l F t‖}

/-! ## Corollary e:maximal-second-sharp, first part -/

/-- The square of `A` is integrable for Haar measure and `∫ A² ≤ C H`. -/
def SecondMomentBound (A : FrequencyCircle → ℝ) (C : ℝ) (H : ℕ) : Prop :=
  Integrable (fun t => A t ^ 2) circleHaar ∧ (∫ t, A t ^ 2 ∂circleHaar) ≤ C * H

/-- Paper: e:maximal-second-sharp, first sentence, e:maximal-second-no-log. For every primitive
substitution and every nontrivial word output (erasing outputs included) and every width `l ≥ 1`
there is `C_{π,l}` with `∫_𝕋 A_{H,l}(t)² dt ≤ C_{π,l} H` for all `H ≥ 2`, both for the two-sided
and the one-sided system, both for the maximal function of eq:main-word-maximum (origin `0`;
`maximalWordSumTwo`, `maximalWordSumOne`) and for the maximal function that also takes the
supremum over all interval origins (`maximalIntervalSumTwo`, `maximalIntervalSumOne`). -/
def MaximalSecondNoLogStatement : Prop :=
  ∀ (d b : ℕ) (σ : Substitution (Fin d)), IsPrimitive σ →
    ∀ π : WordOutput d b, NontrivialOutput π → ∀ l : ℕ, 1 ≤ l →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, 2 ≤ H →
        SecondMomentBound (maximalWordSumTwo σ π H l) C H ∧
        SecondMomentBound (maximalWordSumOne σ π H l) C H ∧
        SecondMomentBound (maximalIntervalSumTwo σ π H l) C H ∧
        SecondMomentBound (maximalIntervalSumOne σ π H l) C H

/-! ## Corollary e:maximal-second-sharp, second part -/

/-- Paper: e:maximal-second-sharp. The sharp saving `κ_s^sharp = min {s ε, (1 - s/2) δ}`; the
saving of master:E is `maximalMomentSaving ε δ s = κ_s^sharp / 2`. -/
def sharpMomentSaving (ε δ s : ℝ) : ℝ :=
  min (s * ε) ((1 - s / 2) * δ)

/-- `A ^ s` is integrable for Haar measure and `∫ A ^ s ≤ C H ^ (s/2 - κ)`. -/
def MomentBound (A : FrequencyCircle → ℝ) (s C κ : ℝ) (H : ℕ) : Prop :=
  Integrable (fun t => A t ^ s) circleHaar ∧
    (∫ t, A t ^ s ∂circleHaar) ≤ C * (H : ℝ) ^ (s / 2 - κ)

/-- Paper: e:maximal-second-sharp, second sentence. The strict moment conclusion of master:E
(field `moments` of `WordSpectralConclusion`, eq:main-word-moment) with the larger saving
`κ_s^sharp = min {s ε_π, (1 - s/2) δ_π} > 0`, where `ε_π = W.epsilon` and `δ_π = W.delta` are the
exponents of the given word conclusion `W` (whose exceptional sets and carrier are thereby
unchanged). As in master:E the constant depends on `s` and `l` and is chosen before `H`. The
moments are stated for the maximal functions of eq:main-word-maximum and for those with all
interval origins. -/
def SharpMomentConclusion {d b : ℕ} {σ : Substitution (Fin d)} {θ : ℝ} {π : WordOutput d b}
    (W : WordSpectralConclusion σ θ π) : Prop :=
  ∀ s : ℝ, 0 < s → s < 2 → 0 < sharpMomentSaving W.epsilon W.delta s ∧
    ∀ l : ℕ, 1 ≤ l → ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, 2 ≤ H →
      MomentBound (maximalWordSumTwo σ π H l) s C (sharpMomentSaving W.epsilon W.delta s) H ∧
      MomentBound (maximalWordSumOne σ π H l) s C (sharpMomentSaving W.epsilon W.delta s) H ∧
      MomentBound (maximalIntervalSumTwo σ π H l) s C
        (sharpMomentSaving W.epsilon W.delta s) H ∧
      MomentBound (maximalIntervalSumOne σ π H l) s C
        (sharpMomentSaving W.epsilon W.delta s) H

/-- Paper: e:maximal-second-sharp, second part, transfer form. For every primitive substitution
and nontrivial word output, every word conclusion `W` (exceptional sets `E_H` chosen before width,
table, point and origin, common carrier) has the sharp moments with its own exponents. This is
stronger than the paper's sentence, which only concerns the conclusion of master:E. -/
def MaximalSecondSharpStatement : Prop :=
  ∀ (d b : ℕ) (σ : Substitution (Fin d)) (θ : ℝ), IsPrimitive σ →
    ∀ π : WordOutput d b, NontrivialOutput π →
      ∀ W : WordSpectralConclusion σ θ π, SharpMomentConclusion W

/-- Paper: e:maximal-second-sharp, second part, in the paper's form. Under the hypotheses of
master:E (primitive with positive Perron value `θ`, and either irreducible Pisot or on two
letters; the same hypothesis class as `MainTheorems.masterE_effective`) every nontrivial word output has
a word conclusion of master:E (`ε_π, δ_π, E_H`, common carrier) which also satisfies the sharp
moment bounds. -/
def MaximalSecondSharpMasterEStatement : Prop :=
  ∀ (d b : ℕ) (σ : Substitution (Fin d)) (θ : ℝ), IsPrimitive σ → IsPositivePerronValue σ θ →
    ((IrreducibleIncidence σ ∧ PisotIncidence σ θ) ∨ d = 2) →
    ∀ π : WordOutput d b, NontrivialOutput π →
      ∃ W : WordSpectralConclusion σ θ π, SharpMomentConclusion W

/-- Paper: e:maximal-second-sharp, complete. -/
def MaximalSecondSharpCorollaryStatement : Prop :=
  MaximalSecondNoLogStatement ∧ MaximalSecondSharpStatement ∧ MaximalSecondSharpMasterEStatement

end GelfondSarnak.SharpMaximal
