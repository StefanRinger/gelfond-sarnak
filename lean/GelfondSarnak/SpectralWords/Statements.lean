import GelfondSarnak.Effective.Main
import GelfondSarnak.SharpMaximal.Statements
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Further statements on spectra

Statements of the paper on spectra besides theorem E and its parts in `SpectralGap/`. This file
contains only definitions; every `…Statement` is proved in this directory, see
`SpectralWords/Main.lean`.

Paper labels and sources:

* `OrbitsStatement`: e:orbits, `appendices/spectral.tex` ("Uniform distribution of the
  periodic orbits").
* `RadiusStatement`: e:radius, `appendices/spectral.tex` ("Spectral radii on these
  periods").
* `DegreeStatement`: e:degree, `sections/spectral-degree.tex` ("The Pisot degree
  obstruction"), for an arbitrary conjugation-stable number field `K`.
* `WordTransferStatement`: e:word-transfer, `sections/spectral-word-output.tex`
  ("Transfer from simultaneous subproducts"), with the savings `ε_π`, `δ_π` universally
  quantified over the stated ranges.
* `IrreducibleNonunitStatement`: e:irreducible-nonunit, `sections/spectral-nonunit.tex`
  ("Irreducible nonunit incidence matrices"), including its last sentence (terminating
  finite-certificate procedure).
* `MaximalSecondStatement`: e:maximal-second, `appendices/spectral.tex`.

Conventions are those of `Spectral/Statements.lean` and `SpectralGap/Interface.lean`: count-row
incidence matrix `incidenceMatrix σ`, the toral endomorphism `z ↦ M z` is
`incidenceTorusAction σ`, `B_n(z)` is `additiveFourierProduct σ n z`, Haar probabilities
`letterTorusHaar d` and `circleHaar`, the unsuffixed norm `‖·‖` of a matrix is
`euclideanOperatorNorm`, `‖·‖_F` is `frobeniusNorm`, and `A_{H,l}` is `maximalWordSumTwo` /
`maximalWordSumOne`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.SpectralWords

open MeasureTheory Polynomial
open scoped BigOperators Matrix ComplexConjugate
open GelfondSarnak.Spectral

/-! ## Prime-power periodic orbits (Paper: e:pisot-periods) -/

/-- Paper: e:pisot-periods. The count-row incidence matrix `M` over `ℤ`. -/
def integerIncidence {d : ℕ} (σ : Substitution (Fin d)) : Matrix (Fin d) (Fin d) ℤ :=
  (incidenceMatrix σ).map (Nat.cast : ℕ → ℤ)

/-- Paper: e:pisot-periods. "let `L` be the order of `M` modulo `p`": the multiplicative order
of the reduction of `M` in the matrix monoid over `ℤ/pℤ`. For `p ∤ det M` it is positive. -/
def incidenceOrderMod {d : ℕ} (σ : Substitution (Fin d)) (p : ℕ) : ℕ :=
  orderOf ((incidenceMatrix σ).map (Nat.cast : ℕ → ZMod p))

/-- Paper: e:pisot-periods. The period `q_k = L p^k`. -/
def orbitPeriod {d : ℕ} (σ : Substitution (Fin d)) (p k : ℕ) : ℕ :=
  incidenceOrderMod σ p * p ^ k

/-- Paper: e:orbits. The torus point `a w / p^k` for an integer `a` and an integral column
`w`. -/
def orbitPoint {d : ℕ} (p k : ℕ) (a : ℤ) (w : Fin d → ℤ) : Fin d → FrequencyCircle :=
  fun i => ((((a * w i : ℤ) : ℝ) / (p : ℝ) ^ k : ℝ) : FrequencyCircle)

/-- Paper: e:orbits, `appendices/spectral.tex`, Lemma "Uniform distribution of the periodic
orbits". Setting of e:pisot-periods: "Fix an odd prime `p ∤ det M`, let `L` be the order of `M`
modulo `p` … Fix a nonzero integral column `w` and put `q_k = L p^k`."

> For every continuous `f : 𝕋^d → ℂ`,
> `lim_{k→∞} sup_{p∤a} | (1/q_k) ∑_{j=0}^{q_k-1} f(M^j a w/p^k) - ∫_{𝕋^d} f | = 0`.
> Every point `a w/p^k` is fixed by `M^{q_k}`.

Formalization: `σ` primitive on `d ≥ 2` letters with irreducible incidence polynomial (standing
assumptions of e:conventions and e:analytic; hyperbolicity and the Pisot property are not
needed). The limit of the supremum over the integers `a` with `p ∤ a` is written in the
equivalent `ε`-form, uniformly in `a`. The periodicity is stated for every integer `a`. -/
def OrbitsStatement : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ σ : Substitution (Fin d), IsPrimitive σ → IrreducibleIncidence σ →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ (p : ℤ) ∣ (integerIncidence σ).det →
    ∀ w : Fin d → ℤ, w ≠ 0 →
      (∀ f : (Fin d → FrequencyCircle) → ℂ, Continuous f → ∀ ε : ℝ, 0 < ε →
        ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ a : ℤ, ¬ (p : ℤ) ∣ a →
          ‖((orbitPeriod σ p k : ℂ))⁻¹ *
              ∑ j ∈ Finset.range (orbitPeriod σ p k),
                f ((incidenceTorusAction σ)^[j] (orbitPoint p k a w)) -
            ∫ z, f z ∂letterTorusHaar d‖ ≤ ε) ∧
      ∀ (k : ℕ) (a : ℤ),
        (incidenceTorusAction σ)^[orbitPeriod σ p k] (orbitPoint p k a w) = orbitPoint p k a w

/-- Paper: e:radius, `appendices/spectral.tex`, Lemma "Spectral radii on these periods".

> For the preceding points and periods,
> `limsup_{k→∞} sup_{p∤a} (1/q_k) log spr B_{q_k}(a w/p^k) ≤ ½ log θ`.
> For all sufficiently large `k`, a failure of (e:test) at any of these points requires an
> eigenvalue of modulus exactly `θ^{q_k/2}`.

Formalization: same setting as `OrbitsStatement`, with the Perron value `θ`. The first part is
written in the equivalent form: for every `η > 0`, eventually in `k` and uniformly in `a`,
`spr B_{q_k}(a w/p^k) ≤ θ^{q_k/2} e^{η q_k}` (with `spectralRadius ℂ`, the supremum of `‖ν‖`
over the spectrum). The second part uses the hyperbolicity of `M`, the standing assumption of
the periodic test (e:analytic). Pisot implies hyperbolic (`hyperbolicIncidence_of_pisot` in
`SpectralWords/Radius.lean`), so the paper's version for irreducible Pisot matrices follows
directly (`radius_pisot`); a failure of
(e:test) is an equality in `PeriodTest`, and the conclusion is that the failing eigenvalue has
modulus exactly `θ^{q_k/2}` and the multi-index vanishes ("Only zero multi-indices remain"). -/
def RadiusStatement : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (σ : Substitution (Fin d)) (θ : ℝ), IsPrimitive σ →
    IsPositivePerronValue σ θ → IrreducibleIncidence σ →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ (p : ℤ) ∣ (integerIncidence σ).det →
    ∀ w : Fin d → ℤ, w ≠ 0 →
      (∀ η : ℝ, 0 < η → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ a : ℤ, ¬ (p : ℤ) ∣ a →
        spectralRadius ℂ (additiveFourierProduct σ (orbitPeriod σ p k) (orbitPoint p k a w)) ≤
          ENNReal.ofReal (θ ^ ((orbitPeriod σ p k : ℝ) / 2) *
            Real.exp (η * (orbitPeriod σ p k : ℝ)))) ∧
      (HyperbolicIncidence σ → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ a : ℤ, ¬ (p : ℤ) ∣ a →
        ∀ ν ∈ spectrum ℂ (additiveFourierProduct σ (orbitPeriod σ p k) (orbitPoint p k a w)),
        ∀ m : ℂ → ℕ,
          ‖ν‖ * ∏ α ∈ incidenceRoots σ, conjFactor α ^ (orbitPeriod σ p k * m α) =
              θ ^ ((orbitPeriod σ p k : ℝ) / 2) →
            ‖ν‖ = θ ^ ((orbitPeriod σ p k : ℝ) / 2) ∧ ∀ α ∈ incidenceRoots σ, m α = 0)

/-! ## The Pisot degree obstruction (Paper: e:degree) -/

/-- Paper: e:degree. "`θ` is a Pisot unit of degree `d`": a Pisot number (`IsPisotNumber`: a
real algebraic integer `θ > 1` whose other complex conjugates have modulus `< 1`) that is a unit
of the ring of algebraic integers (`θ⁻¹` is an algebraic integer as well), with minimal
polynomial over `ℚ` of degree `d`. -/
def IsPisotUnitOfDegree (θ : ℝ) (d : ℕ) : Prop :=
  IsPisotNumber θ ∧ IsIntegral ℤ θ⁻¹ ∧ (minpoly ℚ θ).natDegree = d

/-- Paper: e:degree, `sections/spectral-degree.tex`, Proposition "The Pisot degree
obstruction".

> Let `θ` be a Pisot unit of degree `d`. Let `K ⊂ ℂ` be a number field stable under complex
> conjugation and such that `[K(θ):K] = d`. If `ν` is algebraic and `ν ν̄ = θ^q`, where `q ≥ 1`,
> then `[K(ν):K] ≥ d`.

Formalization: a number field `K ⊂ ℂ` is an intermediate field of `ℂ/ℚ` of finite dimension over
`ℚ`; `[K(x):K]` is `Module.finrank K K⟮x⟯`; "algebraic" means algebraic over `ℚ`. -/
def DegreeStatement : Prop :=
  ∀ (θ : ℝ) (d : ℕ), IsPisotUnitOfDegree θ d →
  ∀ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K → (∀ x ∈ K, conj x ∈ K) →
    Module.finrank K (IntermediateField.adjoin K {(θ : ℂ)}) = d →
    ∀ ν : ℂ, IsAlgebraic ℚ ν → ∀ q : ℕ, 1 ≤ q → ν * conj ν = (θ : ℂ) ^ q →
      d ≤ Module.finrank K (IntermediateField.adjoin K {ν})

/-! ## Transfer from simultaneous subproducts (Paper: e:word-transfer) -/

/-- Paper: eq:main-word-exception (eq:main-word-exception) for fixed savings `ε_π = ε`, `δ_π = δ`.

> There exist a constant `C_π` and constants `(C_{π,l})_{l≥1}` with the following property. For
> every integer `H ≥ 2` there is one Borel set `E_H ⊂ 𝕋`, chosen before `l, x, F`, with
> `|E_H| ≤ C_π H^{-δ_π}`, `A_{H,l}(t) ≤ C_{π,l} H^{1/2-ε_π}` (`t ∉ E_H`, `l ≥ 1`).
> The same estimate holds on every interval of `H` consecutive integer times.

Both the two-sided and the one-sided system are included, and the bound is stated both for the
maximal function `A_{H,l}` (origin `0`) and for every individual cylinder sum with arbitrary
interval origin, orbit point and one-bounded table. The set `E_H` depends on `H` only; the
constants are chosen before `H`. -/
def WordEstimate {d b : ℕ} (σ : Substitution (Fin d)) (π : WordOutput d b) (ε δ : ℝ) : Prop :=
  ∃ (Cπ : ℝ) (Cl : ℕ → ℝ) (E : ℕ → Set FrequencyCircle),
    0 ≤ Cπ ∧ (∀ l, 0 ≤ Cl l) ∧ (∀ H, MeasurableSet (E H)) ∧
    (∀ H : ℕ, 2 ≤ H → circleHaar (E H) ≤ ENNReal.ofReal (Cπ * (H : ℝ) ^ (-δ))) ∧
    ∀ H l : ℕ, 2 ≤ H → 1 ≤ l → ∀ t, t ∉ E H →
      maximalWordSumTwo σ π H l t ≤ Cl l * (H : ℝ) ^ (1 / 2 - ε) ∧
      maximalWordSumOne σ π H l t ≤ Cl l * (H : ℝ) ^ (1 / 2 - ε) ∧
      (∀ x ∈ outputSpaceTwo σ π, ∀ (a : ℤ) (F : (Fin l → Fin b) → ℂ), (∀ v, ‖F v‖ ≤ 1) →
        ‖cylinderSumTwo x a H l F t‖ ≤ Cl l * (H : ℝ) ^ (1 / 2 - ε)) ∧
      (∀ x ∈ outputSpaceOne σ π, ∀ (a : ℕ) (F : (Fin l → Fin b) → ℂ), (∀ v, ‖F v‖ ≤ 1) →
        ‖cylinderSumOne x a H l F t‖ ≤ Cl l * (H : ℝ) ^ (1 / 2 - ε))

/-- Paper: e:word-transfer, `sections/spectral-word-output.tex`, Proposition "Transfer from
simultaneous subproducts".

> Let `σ` be any primitive substitution and let the fixed output `π` have positive length column
> `u`. Suppose that, for every `K ≥ 1`, outside a set of measure `C e^{-cK}`,
> `‖B_{j-i}(t M^i u)‖ ≤ C e^{aK} e^{ω(j-i)}` (`0 ≤ i ≤ j ≤ K`), (e:generic-subproducts)
> where `c > 0`, `a ≥ 0`, `ω > 0`, and `a + ω < ½ log θ`. Then (eq:main-word-exception) holds for any fixed
> `0 < ε_π < ½ - (a+ω)/log θ`, `0 < δ_π < c/log θ`. The exceptional set is independent of
> `l, x, F` and of the interval position.

Formalization: `u = (|π(i)|)_i` with every `|π(i)| > 0`; the line `t u` is `fun i => u i • t`
and `t M^i u` is its image under the `i`-th iterate of `z ↦ M z`; `j - i = m`. The norm is the
Euclidean operator norm (unsuffixed norm of the paper). The exceptional set of the hypothesis is
not required to be measurable (outer measure); this only weakens the hypothesis. `θ` is the
Perron value (`IsPositivePerronValue`). The conclusion is `WordEstimate σ π ε δ` for every pair
`(ε, δ)` in the stated ranges, with the exceptional sets depending on `H` only. -/
def WordTransferStatement : Prop :=
  ∀ (d b : ℕ) (σ : Substitution (Fin d)) (θ : ℝ), IsPrimitive σ → IsPositivePerronValue σ θ →
  ∀ π : WordOutput d b, (∀ i, 0 < (π i).length) →
  ∀ C c a ω : ℝ, 0 < c → 0 ≤ a → 0 < ω → a + ω < Real.log θ / 2 →
    (∀ K : ℕ, 1 ≤ K → ∃ E : Set FrequencyCircle,
      circleHaar E ≤ ENNReal.ofReal (C * Real.exp (-c * K)) ∧
      ∀ t, t ∉ E → ∀ i m : ℕ, i + m ≤ K →
        euclideanOperatorNorm (additiveFourierProduct σ m
            ((incidenceTorusAction σ)^[i] (fun k => (π k).length • t))) ≤
          C * Real.exp (a * K) * Real.exp (ω * m)) →
    ∀ ε δ : ℝ, 0 < ε → ε < 1 / 2 - (a + ω) / Real.log θ → 0 < δ → δ < c / Real.log θ →
      WordEstimate σ π ε δ

/-! ## Irreducible nonunit incidence matrices (Paper: e:irreducible-nonunit) -/

/-- Paper: e:effective and the last sentence of e:irreducible-nonunit. The conclusion of
`Spectral.effective_savings` (and `MainTheorems.masterE_effective`) for one word output: the executable
searches terminate, their certificates pass the exact rational check `effCheck` /
`effWordCheck`, and the rational savings and constants computed from them are valid for all
matrix subproducts, the first moments and the almost sure exponent on the full torus and on the
line of every positive integral column, and in the word estimates with their moments and the
common carrier (`EffWordBound`). -/
def EffectiveSavingsConclusion {d b : ℕ} (σ : Substitution (Fin d)) (θ : ℝ)
    (π : WordOutput d b) : Prop :=
  (∃ h : EffTerminates σ .torus,
    effCheck σ .torus (effRun σ .torus h) = true ∧
    0 < (effRun σ .torus h).momentSaving ∧
    EffBase.torus.Products σ θ ((effRun σ .torus h).const σ) (effRun σ .torus h).rate
      (effRun σ .torus h).gamma ∧
    EffBase.torus.MomentBound σ θ ((effRun σ .torus h).momentConst σ)
      (effRun σ .torus h).momentSaving) ∧
  (∃ h : EffWordTerminates σ π,
    effWordCheck σ π (effWordRun σ π h) = true ∧
    0 < (effWord σ π (effWordRun σ π h)).epsilon ∧ 0 < (effWord σ π (effWordRun σ π h)).delta ∧
    EffWordBound σ θ π (effWord σ π (effWordRun σ π h))) ∧
  ∀ u : Fin d → ℕ, (∀ i, 0 < u i) → ∃ h : EffTerminates σ (.line u),
    effCheck σ (.line u) (effRun σ (.line u) h) = true ∧
    0 < (effRun σ (.line u) h).momentSaving ∧
    (EffBase.line u).Products σ θ ((effRun σ (.line u) h).const σ)
      (effRun σ (.line u) h).rate (effRun σ (.line u) h).gamma ∧
    (EffBase.line u).MomentBound σ θ ((effRun σ (.line u) h).momentConst σ)
      (effRun σ (.line u) h).momentSaving

/-- Paper: e:irreducible-nonunit, `sections/spectral-nonunit.tex`, Corollary "Irreducible
nonunit incidence matrices".

> Let `σ` be primitive on `d ≥ 2` letters, and suppose that the characteristic polynomial of its
> incidence matrix `M` is irreducible over `ℚ` and `|det M| ≥ 2`. Then the full-torus estimate
> (eq:main-torus-moment) holds, as does (eq:main-binary-line) for every fixed positive integral
> column `u`. For every fixed nontrivial word output `π`, including erasing outputs, the word
> estimates (eq:main-word-exception)–(eq:main-word-moment) and the common-carrier assertion of
> Theorem master:E hold. In particular `E_H` is chosen before the cylinder width, table, orbit
> point and interval origin, and `D_π` is independent of the invariant probability. Positive
> rational savings and computable constants are obtained by a terminating finite-certificate
> procedure.

Formalization: the analytic part is `SubstitutionSpectralConclusion` (torus moment and
almost sure exponent, line moment and exponent for every positive integral column, and
`WordSpectralConclusion` for every nontrivial output: `E_H` before width, table, point and origin,
moments with `κ_s`, one carrier `D_π` with `dim_H D_π ≤ 1 - δ_π` for all invariant
probabilities, one- and two-sided). The last sentence is `EffectiveSavingsConclusion`, the same
form as e:effective. `θ` is the Perron value. The hypothesis `d ≥ 2` of the paper is not
needed and is omitted (the statement is stronger). -/
def IrreducibleNonunitStatement : Prop :=
  ∀ (d : ℕ) (σ : Substitution (Fin d)) (θ : ℝ), IsPrimitive σ → IsPositivePerronValue σ θ →
    IrreducibleIncidence σ → 2 ≤ |(rationalIncidence σ).det| →
    SubstitutionSpectralConclusion σ θ ∧
    ∀ (b : ℕ) (π : WordOutput d b), NontrivialOutput π → EffectiveSavingsConclusion σ θ π

/-! ## The maximal second moment (Paper: e:maximal-second) -/

/-- Paper: e:maximal-second, `appendices/spectral.tex` (e:maximal-second-sharp).

> For every primitive substitution and every fixed nontrivial word output,
> `∫_𝕋 A_{H,l}(t)² dt ≤ C_{π,l} H (log(2H))²`. No spectral gap assumption is required.

Formalization: for every width `l ≥ 1` there is `C_{π,l}`, chosen before `H`, with the bound for
all `H ≥ 2`, including integrability of `A_{H,l}²`; both for the two-sided and the one-sided
system, and both for `A_{H,l}` (origin `0`) and for the maximal functions over all interval
origins (`SharpMaximal.maximalIntervalSumTwo`, `SharpMaximal.maximalIntervalSumOne`). -/
def MaximalSecondStatement : Prop :=
  ∀ (d b : ℕ) (σ : Substitution (Fin d)), IsPrimitive σ →
    ∀ π : WordOutput d b, NontrivialOutput π → ∀ l : ℕ, 1 ≤ l →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, 2 ≤ H →
        SharpMaximal.SecondMomentBound (maximalWordSumTwo σ π H l)
          (C * Real.log (2 * H) ^ 2) H ∧
        SharpMaximal.SecondMomentBound (maximalWordSumOne σ π H l)
          (C * Real.log (2 * H) ^ 2) H ∧
        SharpMaximal.SecondMomentBound (SharpMaximal.maximalIntervalSumTwo σ π H l)
          (C * Real.log (2 * H) ^ 2) H ∧
        SharpMaximal.SecondMomentBound (SharpMaximal.maximalIntervalSumOne σ π H l)
          (C * Real.log (2 * H) ^ 2) H

end GelfondSarnak.SpectralWords
