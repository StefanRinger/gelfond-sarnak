import GelfondSarnak.PisotNumeration.CCharCaseB
import Mathlib.NumberTheory.Height.NumberField

/-!
# Case (B): the statement of Lemma `c:small-coefficients`

Paper, Appendix `pisot.tex`, Section `c:pisot-lower`, Lemma `c:small-coefficients`
("Small coefficients in a sum of powers"), with its consequence `c:negative-frequency`.

The paper proves the lemma from the fixed-linear-form Subspace Theorem (Grieve–Wang 2019,
Theorem 2.1). This file states the lemma as `CSmallCoefficientsStatement`, the hypothesis of
the full-preperiod case (B) of Theorem `c:pisot-character`; it is the conjunction of

* `CSmallCoefficientsSum`: the lemma itself. Fix a number field `K`, a prescribed archimedean
  embedding `φ : K → ℂ`, a finite set of places, a positive integer `r` and positive
  `c₀, C₀, δ`. There are `η > 0` and `H₀` such that for `H ≥ H₀`, units `u_i` outside the
  places with `h(u_i) ≤ C₀ H`, `h(u_i/u_j) ≥ c₀ H` (`i ≠ j`), and nonzero `a_i ∈ K` with
  `h(a_i) ≤ η H`,
  `|∑_i a_i u_i| ≥ e^{-δH} max_i |a_i u_i|` at `φ`.
* `CNegativeFrequency`: the consequence `c:negative-frequency`. For a nonintegral Pisot number
  `β` and every `δ > 0` there is `η > 0` (and a threshold `j₀`) with
  `|∑_{σ ≠ 1} ξ(k)^σ β_σ^j| ≥ ρ^j e^{-δj}` for `j ≥ j₀`, `0 < |k| ≤ e^{ηj}`.

## Conventions

* `h` is the absolute logarithmic Weil height (`NumberField.absLogHeight₁`).
* "Units outside a finite set of places": the finite set of places is given by a positive
  integer `m` (the places above `m` and the archimedean places), and the units are the units of
  `𝒪_K[1/m]` (`CNegSUnit m`): nonzero `x` with `m^e x` and `m^e x^{-1}` integral for some `e`.
  Every finite set of places is contained in such a set, and enlarging the set of places only
  enlarges the set of admissible units, so this form is equivalent to the paper's.
* In `c:negative-frequency`, `ξ(k) = ∑_j k_j ξ_j` is the trace-dual element of the integral row
  `k` (`calgXi`), the sum runs over the `ℚ`-embeddings `σ : ℚ(β) → ℂ` other than the
  real one, `ρ = max_{σ ≠ 1} |β_σ|` (`csampRho`), and `|k|` is the sup norm.
* The thresholds may be ineffective (they come from the Subspace Theorem).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

/-- An `S`-unit for the places above `m` (and the archimedean places): a unit of `𝒪_K[1/m]`,
i.e. a nonzero element `x` such that `m^e x` and `m^e x^{-1}` are algebraic integers for some
`e`. -/
def CNegSUnit {K : Type} [Field K] (m : ℕ) (x : K) : Prop :=
  x ≠ 0 ∧ ∃ e : ℕ, IsIntegral ℤ ((m : K) ^ e * x) ∧ IsIntegral ℤ ((m : K) ^ e * x⁻¹)

/-- Paper: c:small-coefficients (the lemma). Fix a number field `K` with a prescribed
archimedean embedding `φ`, a finite set of places (the places above `m ≥ 1`), a positive
integer `r` and positive `c₀, C₀, δ`. There are `η > 0` and `H₀` such that if `H ≥ H₀`, the
`u_i` (`i < r`) are units outside these places, `h(u_i) ≤ C₀ H`, `h(u_i/u_j) ≥ c₀ H` for
`i ≠ j`, `a_i ≠ 0` and `h(a_i) ≤ η H`, then at `φ`
`|∑_i a_i u_i| ≥ e^{-δH} max_i |a_i u_i|`. -/
def CSmallCoefficientsSum : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (φ : K →+* ℂ) (m : ℕ), 0 < m →
  ∀ (r : ℕ), 0 < r → ∀ (c₀ C₀ δ : ℝ), 0 < c₀ → 0 < C₀ → 0 < δ →
  ∃ η H₀ : ℝ, 0 < η ∧ ∀ H : ℝ, H₀ ≤ H →
    ∀ (u a : Fin r → K), (∀ i, CNegSUnit m (u i)) →
      (∀ i, NumberField.absLogHeight₁ (u i) ≤ C₀ * H) →
      (∀ i j, i ≠ j → c₀ * H ≤ NumberField.absLogHeight₁ (u i / u j)) →
      (∀ i, a i ≠ 0) → (∀ i, NumberField.absLogHeight₁ (a i) ≤ η * H) →
      ∀ i, Real.exp (-(δ * H)) * ‖φ (a i * u i)‖ ≤ ‖φ (∑ i', a i' * u i')‖

open Classical in
/-- The negative frequency `∑_{σ ≠ 1} ξ(k)^σ β_σ^j` of `c:negative-frequency` (a complex
number; it is real since the nonreal embeddings come in conjugate pairs). -/
def cnegFreq (β : ℝ) [Fact (IsIntegral ℤ β)] (k : Fin (dimP β) → ℤ) (j : ℕ) : ℂ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Emb β => σ ≠ realEmb β), σ (calgXi β k) * σ (gen β) ^ j

/-- Paper: c:negative-frequency (the consequence of c:small-coefficients). For a nonintegral
Pisot number `β` and every `δ > 0` there are `η > 0` and `j₀` such that
`|∑_{σ ≠ 1} ξ(k)^σ β_σ^j| ≥ ρ^j e^{-δj}` for all `j ≥ j₀` and all integral rows
`0 < |k| ≤ e^{ηj}`. -/
def CNegativeFrequency : Prop :=
  ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j →
    ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ Real.exp (η * j) →
      csampRho β ^ j * Real.exp (-(δ * j)) ≤ ‖cnegFreq β k j‖

/-- Paper: c:small-coefficients (Lemma "Small coefficients in a sum of powers"), including its
consequence c:negative-frequency. This is the only input of case (B) beyond Barge's weak
finiteness; the paper proves it from the fixed-linear-form Subspace Theorem (Grieve–Wang 2019,
Theorem 2.1); proved as `MainTheorems.cSmallCoefficientsStatement_holds`
(`MainTheorems/SmallCoefficients.lean`). -/
def CSmallCoefficientsStatement : Prop :=
  CSmallCoefficientsSum ∧ CNegativeFrequency

end GelfondSarnak.PisotNumeration
