import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Strong MOMO and the properties P1, P2, P3

The definitions of El Abdalaoui, Kułaga-Przymus, Lemańczyk and de la Rue, *Möbius disjointness
for models of an ergodic system and beyond* (arXiv:1704.03506), on which `cor:momo-models`
rests.

* `StrongMOMO T u` is the strong MOMO property of the topological system `(X, T)` relative to
  the arithmetic function `u` (Definition 6, formula (4) there).
* `QuasiGeneric T x μ` says that `μ` is a weak limit point of the empirical measures
  `N⁻¹ ∑_{n < N} δ_{T^n x}` (the set `Q-gen(x)`).
* `MeasurablyIsomorphic μ T κ R` is isomorphism of measure-preserving systems modulo null sets.
* `UniquelyErgodic T ν` says that `ν` is the only `T`-invariant Borel probability measure.
* `PropertyP1`, `PropertyP2`, `PropertyP3` are the three properties of a measure-preserving
  system `(Z, κ, R)` relative to `u`.
* `ModelsConvergeUniformly` is the uniform convergence in all uniquely ergodic models displayed
  in `cor:momo-models`.

A topological dynamical system is a continuous self-map of a compact metrizable space with its
Borel σ-algebra. All properties depend on the topology only, so no metric is fixed. Sums start
at `n = 0` as in the article.
-/

set_option autoImplicit false

namespace GelfondSarnak.UniqueErgodicModels

open Filter Topology MeasureTheory TopologicalSpace
open scoped BigOperators ENNReal

/-- The strong MOMO property (Möbius orthogonality on moving orbits) of `(X, T)` relative to `u`,
arXiv:1704.03506, Definition 6: for all integers `0 = b_0 < b_1 < b_2 < ⋯` with
`b_{k+1} - b_k → ∞`, all points `x_k ∈ X` and all `f ∈ C(X)`,
`(1 / b_K) ∑_{k < K} |∑_{b_k ≤ n < b_{k+1}} f(T^{n - b_k} x_k) u(n)| → 0` as `K → ∞`. -/
def StrongMOMO {X : Type*} [TopologicalSpace X] (T : X → X) (u : ℕ → ℂ) : Prop :=
  ∀ b : ℕ → ℕ, b 0 = 0 → StrictMono b → Tendsto (fun k => b (k + 1) - b k) atTop atTop →
    ∀ (x : ℕ → X) (f : C(X, ℂ)),
      Tendsto (fun K : ℕ => (b K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        ‖∑ n ∈ Finset.Ico (b k) (b (k + 1)), f (T^[n - b k] (x k)) * u n‖) atTop (𝓝 0)

/-- `x` is quasi-generic for the probability measure `μ`: along some sequence `N_i → ∞` the
empirical measures `N_i⁻¹ ∑_{0 ≤ n < N_i} δ_{T^n x}` converge weakly to `μ`. -/
def QuasiGeneric {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (T : X → X) (x : X)
    (μ : Measure X) : Prop :=
  IsProbabilityMeasure μ ∧ ∃ N : ℕ → ℕ, Tendsto N atTop atTop ∧ ∀ h : C(X, ℝ),
    Tendsto (fun i => (N i : ℝ)⁻¹ * ∑ n ∈ Finset.range (N i), h (T^[n] x)) atTop
      (𝓝 (∫ y, h y ∂μ))

/-- Measure-theoretic isomorphism of `(X, μ, T)` and `(Z, κ, R)`: there are measure-preserving
maps `φ : X → Z` and `ψ : Z → X`, inverse to each other almost everywhere, with
`φ ∘ T = R ∘ φ` almost everywhere. -/
def MeasurablyIsomorphic {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (μ : Measure X) (T : X → X) (κ : Measure Z) (R : Z → Z) : Prop :=
  ∃ (φ : X → Z) (ψ : Z → X), MeasurePreserving φ μ κ ∧ MeasurePreserving ψ κ μ ∧
    (∀ᵐ x ∂μ, ψ (φ x) = x) ∧ (∀ᵐ z ∂κ, φ (ψ z) = z) ∧ ∀ᵐ x ∂μ, φ (T x) = R (φ x)

/-- `ν` is the unique `T`-invariant probability measure. -/
def UniquelyErgodic {X : Type*} [MeasurableSpace X] (T : X → X) (ν : Measure X) : Prop :=
  IsProbabilityMeasure ν ∧ MeasurePreserving T ν ν ∧
    ∀ ν' : Measure X, IsProbabilityMeasure ν' → MeasurePreserving T ν' ν' → ν' = ν

/-- The convex hull `conv(ρ_1, …, ρ_t)` of a finite list of measures. -/
def finiteConvexHull {X : Type*} [MeasurableSpace X] {t : ℕ} (ρ : Fin t → Measure X) :
    Set (Measure X) :=
  {μ | ∃ c : Fin t → ℝ≥0∞, ∑ j, c j = 1 ∧ μ = ∑ j, c j • ρ j}

section Properties

universe v w

variable {Z : Type w} [MeasurableSpace Z] (κ : Measure Z) (R : Z → Z) (u : ℕ → ℂ)

/-- Property P1 of `(Z, κ, R)` relative to `u`: some topological system `(Y, S)` has the strong
MOMO property and carries an invariant probability measure `ν` with
`(Y, B(Y), ν, S) ≅ (Z, κ, R)`. -/
def PropertyP1 : Prop :=
  ∃ (Y : Type v) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : MetrizableSpace Y)
    (_ : MeasurableSpace Y) (_ : BorelSpace Y) (S : Y → Y) (ν : Measure Y),
    Continuous S ∧ StrongMOMO S u ∧ IsProbabilityMeasure ν ∧ MeasurePreserving S ν ν ∧
      MeasurablyIsomorphic ν S κ R

/-- Property P2 of `(Z, κ, R)` relative to `u`: let `(X, T)` be any topological system, `x ∈ X`,
and let `ρ_1, …, ρ_t` be invariant probability measures, each making `(X, T)` isomorphic to
`(Z, κ, R)`. If every measure for which `x` is quasi-generic lies in `conv(ρ_1, …, ρ_t)`, then
`N⁻¹ ∑_{n < N} f(T^n x) u(n) → 0` for every `f ∈ C(X)`. -/
def PropertyP2 : Prop :=
  ∀ (X : Type v) [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [MeasurableSpace X]
    [BorelSpace X] (T : X → X), Continuous T → ∀ (x : X) (t : ℕ) (ρ : Fin t → Measure X),
    (∀ j, IsProbabilityMeasure (ρ j) ∧ MeasurePreserving T (ρ j) (ρ j) ∧
      MeasurablyIsomorphic (ρ j) T κ R) →
    (∀ μ : Measure X, QuasiGeneric T x μ → μ ∈ finiteConvexHull ρ) →
    ∀ f : C(X, ℂ), Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, f (T^[n] x) * u n)
      atTop (𝓝 0)

/-- Property P3 of `(Z, κ, R)` relative to `u`: every uniquely ergodic model `(Y, S)` of
`(Z, κ, R)` has the strong MOMO property. -/
def PropertyP3 : Prop :=
  ∀ (Y : Type v) [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (S : Y → Y) (ν : Measure Y), Continuous S → UniquelyErgodic S ν →
    MeasurablyIsomorphic ν S κ R → StrongMOMO S u

/-- The displayed conclusion of `cor:momo-models`: every uniquely ergodic model `(Y, S)` of
`(Z, κ, R)` satisfies `sup_{y ∈ Y} |N⁻¹ ∑_{n < N} g(S^n y) u(n)| → 0` for every `g ∈ C(Y)`. -/
def ModelsConvergeUniformly : Prop :=
  ∀ (Y : Type v) [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (S : Y → Y) (ν : Measure Y), Continuous S → UniquelyErgodic S ν →
    MeasurablyIsomorphic ν S κ R → ∀ g : C(Y, ℂ),
      Tendsto (fun N : ℕ => ⨆ y : Y, ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, g (S^[n] y) * u n‖)
        atTop (𝓝 0)

end Properties

end GelfondSarnak.UniqueErgodicModels
