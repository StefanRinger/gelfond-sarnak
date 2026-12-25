import GelfondSarnak.SpectralWords.Statements
import GelfondSarnak.Supplements.Statements

/-!
# Further statements on spectra, second part

This file contains only definitions; every `…Statement` is proved in this directory, see
`SpectralWords/Main.lean`.

* `LinePMomentStatement`, `LineSubproductsExplicitStatement`, `LineStatement`: e:line
  (`appendices/spectral.tex`), with e:line-pmoment and e:subproducts. `LinePMomentStatement`
  is the `p`-moment for **every** spacing `g` with `θ^{hg} > 1 + C/c`
  (`Supplements.MajorantSpacing`).
* `TorusAmplificationStatement`: e:torus-amplification (`appendices/spectral.tex`) with
  the explicit saving `ε_T = -log a₀ / (h (2 g_T - 1))`.
* `PisotSavingsStatement`: the choice e:pisot-savings (`appendices/spectral.tex`).
* `MaximalStrictStatement`: e:maximal-strict (`appendices/spectral.tex`), conditional on
  eq:main-word-exception (`WordEstimate`).
* `CarrierStatement`: e:carrier (`sections/spectral-carrier.tex`), conditional on eq:main-word-exception.

Common hypotheses of e:quantitative (`appendices/spectral.tex`): "`M` is primitive with
irreducible characteristic polynomial, and (e:finite-gap) holds at length `h`. Choose a positive
real trigonometric polynomial `G` such that `G(z) ≥ θ^{-h/2} ‖B_h(z)‖_F`, `0 < a := ∫ G ≤ a₀ < 1`
(e:majorant). Its support `Γ`, the length `h`, and the certified bound `a₀` are the finite
quantitative input." In Lean `G` is a real function with a finite Fourier expansion over `Γ`
(`torusPhase`); the finite gap at length `h` follows from
these hypotheses. `v` is a positive right Perron column.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.SpectralWords

open MeasureTheory
open scoped BigOperators Matrix
open GelfondSarnak.Spectral

/-! ## Explicit constants -/

/-- Paper: e:line-pmoment. The rate `-log a₀ / (h g)`. -/
def lineRate (a₀ : ℝ) (h g : ℕ) : ℝ := -Real.log a₀ / ((h : ℝ) * (g : ℝ))

/-- Paper: e:line. `γ = min((-log a₀)/(2h), (log θ)/4)`. -/
def lineGamma (θ a₀ : ℝ) (h : ℕ) : ℝ := min (-Real.log a₀ / (2 * (h : ℝ))) (Real.log θ / 4)

/-- Paper: e:line. `τ = γ / 8`. -/
def lineTau (θ a₀ : ℝ) (h : ℕ) : ℝ := lineGamma θ a₀ h / 8

/-- Paper: e:line. `δ₀ = τ / (2g)`. -/
def lineDelta0 (θ a₀ : ℝ) (h g : ℕ) : ℝ := lineTau θ a₀ h / (2 * (g : ℝ))

/-- Paper: e:explicit-torus. `ε_T = -log a₀ / (h (2 g_T - 1))`. -/
def torusSaving (a₀ : ℝ) (h g : ℕ) : ℝ := -Real.log a₀ / ((h : ℝ) * (2 * (g : ℝ) - 1))

/-- The majorant hypotheses e:majorant at length `h` with bound `a₀`: `G` is real, positive, a finite trigonometric polynomial with
support in `Γ`, `G ≥ θ^{-h/2} ‖B_h‖_F`, and `∫ G ≤ a₀ < 1`. -/
def IsLineMajorant {d : ℕ} (σ : Substitution (Fin d)) (θ : ℝ) (h : ℕ)
    (G : (Fin d → FrequencyCircle) → ℝ) (Γ : Finset (Fin d → ℤ)) (coeff : (Fin d → ℤ) → ℂ)
    (a₀ : ℝ) : Prop :=
  (∀ z, (G z : ℂ) = ∑ k ∈ Γ, coeff k * torusPhase k z) ∧
  (∀ z, 0 < G z) ∧
  (∀ z, θ ^ (-(h : ℝ) / 2) * frobeniusNorm (additiveFourierProduct σ h z) ≤ G z) ∧
  (∫ z, G z ∂letterTorusHaar d) ≤ a₀ ∧ a₀ < 1

/-- The normalized subproduct `θ^{-m/2} ‖B_m(t M^i u)‖_F` on the line `t ↦ t u`. -/
def lineProduct {d : ℕ} (σ : Substitution (Fin d)) (θ : ℝ) (u : Fin d → ℕ) (i m : ℕ)
    (t : FrequencyCircle) : ℝ :=
  θ ^ (-(m : ℝ) / 2) *
    frobeniusNorm (additiveFourierProduct σ m ((incidenceTorusAction σ)^[i] (fun k => u k • t)))

/-! ## e:line -/

/-- Paper: e:line-pmoment (`appendices/spectral.tex`), for every admissible spacing:

> Fix a strictly positive integral column `u`. There are integers `j₀ ≥ 0, g ≥ 1` such that, with
> `p = 1/g`, `∫_𝕋 (θ^{-(j-i)/2} ‖B_{j-i}(t M^i u)‖)^p dt ≤ C₃ exp(-(-log a₀)/(hg) (j - i))`
> (`0 ≤ i ≤ j`).

Formalization: the bound holds for **every**
`g ≥ 1` with `θ^{hg} > 1 + C/c` (`Supplements.MajorantSpacing`, `c = min_{Γ∖0} |kv|`, `C = max_Γ |kv|`;
vacuous for constant `G`), not only for one `g`; this contains the spacing `θ^{hg} > 1 + 3C/c`
of the remark after e:line. The norm is the Frobenius norm, which dominates the operator norm
(stronger). `m = j - i`. Integrability is included. `j₀` does not occur in the displayed bound
and is omitted. -/
def LinePMomentStatement : Prop :=
  ∀ {d : ℕ} (σ : Substitution (Fin d)) (θ : ℝ), IsPrimitive σ → IsPositivePerronValue σ θ →
    IrreducibleIncidence σ →
    ∀ h : ℕ, 1 ≤ h →
    ∀ (G : (Fin d → FrequencyCircle) → ℝ) (Γ : Finset (Fin d → ℤ)) (coeff : (Fin d → ℤ) → ℂ)
      (a₀ : ℝ), IsLineMajorant σ θ h G Γ coeff a₀ →
    ∀ v : Fin d → ℝ, (∀ i, 0 < v i) →
      (fun i j => (incidenceMatrix σ i j : ℝ)) *ᵥ v = θ • v →
    ∀ g : ℕ, 1 ≤ g → Supplements.MajorantSpacing θ h g v Γ →
    ∀ u : Fin d → ℕ, (∀ i, 0 < u i) →
      ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ i m : ℕ,
        Integrable (fun t => lineProduct σ θ u i m t ^ (1 / (g : ℝ))) circleHaar ∧
        (∫ t, lineProduct σ θ u i m t ^ (1 / (g : ℝ)) ∂circleHaar) ≤
          C₃ * Real.exp (-lineRate a₀ h g * m)

/-- Paper: e:subproducts (`appendices/spectral.tex`), for every admissible spacing:

> Define `γ = min((-log a₀)/(2h), (log θ)/4)`, `τ = γ/8`, `δ₀ = τ/(2g)`. For every `K ≥ 1`,
> outside one Borel set of measure at most `C e^{-δ₀ K}`, all subproducts satisfy
> `‖B_{j-i}(t M^i u)‖ ≤ e^{τK} e^{(½ log θ - γ)(j-i)}` (`0 ≤ i ≤ j ≤ K`). Constants are
> independent of `i, j, K`.

Formalization: as `LinePMomentStatement` (every spacing `g`, Frobenius norm); `m = j - i`. -/
def LineSubproductsExplicitStatement : Prop :=
  ∀ {d : ℕ} (σ : Substitution (Fin d)) (θ : ℝ), IsPrimitive σ → IsPositivePerronValue σ θ →
    IrreducibleIncidence σ →
    ∀ h : ℕ, 1 ≤ h →
    ∀ (G : (Fin d → FrequencyCircle) → ℝ) (Γ : Finset (Fin d → ℤ)) (coeff : (Fin d → ℤ) → ℂ)
      (a₀ : ℝ), IsLineMajorant σ θ h G Γ coeff a₀ →
    ∀ v : Fin d → ℝ, (∀ i, 0 < v i) →
      (fun i j => (incidenceMatrix σ i j : ℝ)) *ᵥ v = θ • v →
    ∀ g : ℕ, 1 ≤ g → Supplements.MajorantSpacing θ h g v Γ →
    ∀ u : Fin d → ℕ, (∀ i, 0 < u i) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, 1 ≤ K → ∃ E : Set FrequencyCircle, MeasurableSet E ∧
        circleHaar E ≤ ENNReal.ofReal (C * Real.exp (-lineDelta0 θ a₀ h g * K)) ∧
        ∀ t, t ∉ E → ∀ i m : ℕ, i + m ≤ K →
          frobeniusNorm (additiveFourierProduct σ m
              ((incidenceTorusAction σ)^[i] (fun k => u k • t))) ≤
            Real.exp (lineTau θ a₀ h * K) * Real.exp ((Real.log θ / 2 - lineGamma θ a₀ h) * m)

/-- Paper: e:line (`appendices/spectral.tex`), Proposition "Separate estimates on a positive
integral line", in the paper's form:

> Fix a strictly positive integral column `u`. There are integers `j₀ ≥ 0, g ≥ 1` such that, with
> `p = 1/g`, (e:line-pmoment) holds (`0 ≤ i ≤ j`). In particular there is a strict first moment on
> this line. Define `γ`, `τ`, `δ₀` … For every `K ≥ 1`, outside one Borel set of measure at most
> `C e^{-δ₀ K}`, all subproducts satisfy (e:subproducts). Constants are independent of `i,j,K`.

Formalization: one `g ≥ 1` (existential, as in the paper) carries the `p`-moment, the strict first
moment `∫ ‖B_n(tu)‖_F ≤ C θ^{n/2} e^{-ε n}` with `ε > 0`, and the subproduct bound with the `δ₀` of
this `g`; Frobenius norm; `j₀` omitted as above. -/
def LineStatement : Prop :=
  ∀ {d : ℕ} (σ : Substitution (Fin d)) (θ : ℝ), IsPrimitive σ → IsPositivePerronValue σ θ →
    IrreducibleIncidence σ →
    ∀ h : ℕ, 1 ≤ h →
    ∀ (G : (Fin d → FrequencyCircle) → ℝ) (Γ : Finset (Fin d → ℤ)) (coeff : (Fin d → ℤ) → ℂ)
      (a₀ : ℝ), IsLineMajorant σ θ h G Γ coeff a₀ →
    ∀ u : Fin d → ℕ, (∀ i, 0 < u i) →
      ∃ g : ℕ, 1 ≤ g ∧
        (∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ i m : ℕ,
          Integrable (fun t => lineProduct σ θ u i m t ^ (1 / (g : ℝ))) circleHaar ∧
          (∫ t, lineProduct σ θ u i m t ^ (1 / (g : ℝ)) ∂circleHaar) ≤
            C₃ * Real.exp (-lineRate a₀ h g * m)) ∧
        (∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ n : ℕ,
          Integrable (fun t => frobeniusNorm (additiveFourierProduct σ n (fun k => u k • t)))
            circleHaar ∧
          (∫ t, frobeniusNorm (additiveFourierProduct σ n (fun k => u k • t)) ∂circleHaar) ≤
            C * θ ^ ((n : ℝ) / 2) * Real.exp (-ε * n)) ∧
        (∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, 1 ≤ K → ∃ E : Set FrequencyCircle, MeasurableSet E ∧
          circleHaar E ≤ ENNReal.ofReal (C * Real.exp (-lineDelta0 θ a₀ h g * K)) ∧
          ∀ t, t ∉ E → ∀ i m : ℕ, i + m ≤ K →
            frobeniusNorm (additiveFourierProduct σ m
                ((incidenceTorusAction σ)^[i] (fun k => u k • t))) ≤
              Real.exp (lineTau θ a₀ h * K) *
                Real.exp ((Real.log θ / 2 - lineGamma θ a₀ h) * m))

/-! ## e:torus-amplification -/

/-- Paper: e:torus-amplification (`appendices/spectral.tex`), Proposition "Amplification on
the full torus":

> Let `v` be a positive right Perron column. If `Γ ≠ {0}`, put `c = min_{k∈Γ∖{0}} |kv| > 0`,
> `C = max_{k∈Γ} |kv|`, and choose `g_T ≥ 1` with `θ^{h g_T} > 1 + C/c`. If `G` is constant, set
> `g_T = 1`. Then `∫ ‖B_n‖_F ≤ C₂ θ^{n/2} e^{-ε_T n}`, `ε_T = -log a₀ / (h (2 g_T - 1))`
> (e:explicit-torus).

Formalization: for every `g_T ≥ 1` with `Supplements.MajorantSpacing θ h g_T v Γ` (exactly
`θ^{h g_T} > 1 + C/c`; vacuous for `Γ ⊆ {0}`, so `g_T = 1` is admissible for constant `G`), for all
`n`, with integrability. -/
def TorusAmplificationStatement : Prop :=
  ∀ {d : ℕ} (σ : Substitution (Fin d)) (θ : ℝ), IsPrimitive σ → IsPositivePerronValue σ θ →
    IrreducibleIncidence σ →
    ∀ h : ℕ, 1 ≤ h →
    ∀ (G : (Fin d → FrequencyCircle) → ℝ) (Γ : Finset (Fin d → ℤ)) (coeff : (Fin d → ℤ) → ℂ)
      (a₀ : ℝ), IsLineMajorant σ θ h G Γ coeff a₀ →
    ∀ v : Fin d → ℝ, (∀ i, 0 < v i) →
      (fun i j => (incidenceMatrix σ i j : ℝ)) *ᵥ v = θ • v →
    ∀ gT : ℕ, 1 ≤ gT → Supplements.MajorantSpacing θ h gT v Γ →
      ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ n : ℕ,
        Integrable (fun z => frobeniusNorm (additiveFourierProduct σ n z)) (letterTorusHaar d) ∧
        (∫ z, frobeniusNorm (additiveFourierProduct σ n z) ∂letterTorusHaar d) ≤
          C₂ * θ ^ ((n : ℝ) / 2) * Real.exp (-torusSaving a₀ h gT * n)

/-! ## e:pisot-savings -/

/-- Paper: e:pisot-savings (`appendices/spectral.tex`):

> In the irreducible situation of Proposition e:line, one may choose
> `ε_π = γ / (2 log θ)`, `δ_π = min(½, δ₀ / (2 log θ)) > 0` (e:pisot-savings),
> because `c = δ₀`, `a = τ = γ/8`, and `ω = ½ log θ - γ ≥ ¼ log θ > 0`.

Formalization: under the hypotheses of e:line, for every spacing `g` as in
`LinePMomentStatement` (the `γ, δ₀` are those of this `g`) and every nontrivial word output `π`
(erasing outputs included), (eq:main-word-exception) holds with these savings: `WordEstimate σ π ε_π δ_π`. -/
def PisotSavingsStatement : Prop :=
  ∀ {d : ℕ} (σ : Substitution (Fin d)) (θ : ℝ), IsPrimitive σ → IsPositivePerronValue σ θ →
    IrreducibleIncidence σ →
    ∀ h : ℕ, 1 ≤ h →
    ∀ (G : (Fin d → FrequencyCircle) → ℝ) (Γ : Finset (Fin d → ℤ)) (coeff : (Fin d → ℤ) → ℂ)
      (a₀ : ℝ), IsLineMajorant σ θ h G Γ coeff a₀ →
    ∀ v : Fin d → ℝ, (∀ i, 0 < v i) →
      (fun i j => (incidenceMatrix σ i j : ℝ)) *ᵥ v = θ • v →
    ∀ g : ℕ, 1 ≤ g → Supplements.MajorantSpacing θ h g v Γ →
    ∀ (b : ℕ) (π : WordOutput d b), NontrivialOutput π →
      0 < lineGamma θ a₀ h / (2 * Real.log θ) ∧
      0 < min (1 / 2) (lineDelta0 θ a₀ h g / (2 * Real.log θ)) ∧
      WordEstimate σ π (lineGamma θ a₀ h / (2 * Real.log θ))
        (min (1 / 2) (lineDelta0 θ a₀ h g / (2 * Real.log θ)))

/-! ## e:maximal-strict and e:carrier -/

/-- Paper: e:maximal-strict (`appendices/spectral.tex`), Theorem "Moments below
order two":

> Suppose that (eq:main-word-exception) holds with positive `ε_π, δ_π` for a word output `π` of a
> primitive substitution. Then (eq:main-word-moment) holds for every `0 < s < 2`.

(eq:main-word-moment): `∫_𝕋 A_{H,l}(t)^s dt ≤ C_{π,l,s} H^{s/2 - κ_s}`,
`κ_s = min{s ε_π, (1 - s/2) δ_π} > 0`.

Formalization: setting of e:maximal-moments (primitive substitution, fixed nontrivial word
output). (eq:main-word-exception) is `WordEstimate σ π ε δ`. The moment bound is stated for the
two-sided and one-sided maximal functions with origin `0` and with all interval origins
(`SharpMaximal.maximalIntervalSum…`), with integrability (`SharpMaximal.MomentBound`). -/
def MaximalStrictStatement : Prop :=
  ∀ (d b : ℕ) (σ : Substitution (Fin d)), IsPrimitive σ →
    ∀ π : WordOutput d b, NontrivialOutput π →
    ∀ ε δ : ℝ, 0 < ε → 0 < δ → WordEstimate σ π ε δ →
    ∀ s : ℝ, 0 < s → s < 2 → 0 < SharpMaximal.sharpMomentSaving ε δ s ∧
      ∀ l : ℕ, 1 ≤ l → ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, 2 ≤ H →
        SharpMaximal.MomentBound (maximalWordSumTwo σ π H l) s C
          (SharpMaximal.sharpMomentSaving ε δ s) H ∧
        SharpMaximal.MomentBound (maximalWordSumOne σ π H l) s C
          (SharpMaximal.sharpMomentSaving ε δ s) H ∧
        SharpMaximal.MomentBound (SharpMaximal.maximalIntervalSumTwo σ π H l) s C
          (SharpMaximal.sharpMomentSaving ε δ s) H ∧
        SharpMaximal.MomentBound (SharpMaximal.maximalIntervalSumOne σ π H l) s C
          (SharpMaximal.sharpMomentSaving ε δ s) H

/-- Paper: e:carrier (`sections/spectral-carrier.tex`):

> Assume (eq:main-word-exception) for a fixed word output, with one exceptional set `E_H` for all widths and
> tables. There is a Borel set `D_π ⊂ 𝕋`, independent of the invariant probability, of Hausdorff
> dimension at most `1 - δ_π`, carrying every spectral measure under every invariant probability
> on `X_π`.

Formalization: (eq:main-word-exception) is `WordEstimate σ π ε δ` with `ε, δ > 0` (its exceptional set depends on
`H` only). `IsCommonSpectralCarrier` includes the existence of the spectral measures and is
stated for the two-sided and the one-sided system with the same `D_π`. -/
def CarrierStatement : Prop :=
  ∀ (d b : ℕ) (σ : Substitution (Fin d)) (π : WordOutput d b) (ε δ : ℝ), 0 < ε → 0 < δ →
    WordEstimate σ π ε δ →
    ∃ D : Set FrequencyCircle, MeasurableSet D ∧ dimH D ≤ ENNReal.ofReal (1 - δ) ∧
      IsCommonSpectralCarrier (outputSpaceTwo σ π) shiftTwo D ∧
      IsCommonSpectralCarrier (outputSpaceOne σ π) shiftOne D

end GelfondSarnak.SpectralWords
