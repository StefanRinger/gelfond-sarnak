import GelfondSarnak.Morphic.SameComponentTagged
import GelfondSarnak.Morphic.IncidenceRecurrence
import GelfondSarnak.Morphic.RationalTransfer
import Mathlib.FieldTheory.Minpoly.Basic

/-!
# The geometric alternatives and the primitive pair estimates (`d:returns`, `d:primitive-pairs`)

Paper, Appendix E, subsections `d:returns` and `d:primitive-pairs`. The proof of
`d:same-component` (Theorem "Two speeds on the same component") splits as follows.

* From the proof of d:same-component: "It suffices to annihilate the absolutely
  continuous part in the slower coordinate: its remaining singular part is orthogonal
  to the faster absolutely continuous part." The orthogonality across spectral types
  is `CrossTypeOrthogonality`.
* If the second largest modulus `ρ` of the roots of the return-length recurrence is at least
  one (and in the periodic case), the configurations in Perron subdivisions give the
  geometric pair bound `d:geometric-pair-bound`, hence the vanishing of slow absolutely
  continuous pairings for all `p < q`. If `ρ < 1`, the return-word recoding
  `d:return-recoding` realizes the measure on a primitive output system with length relation
  `(M')^{i₀} f_Λ(M') u' = 0`, where `Λ` is an integer `k ≥ 2` or a nonintegral Pisot number.
  This dichotomy, with everything between `d:return-space` and `d:return-recoding`, is
  `ReturnLengthAlternative`.
* Integral `Λ`: Lemma `d:integral-pair` (`IntegralPair`).
* Nonintegral Pisot `Λ`: Theorem `d:pisot-pair` (`PisotPair`, proved in the paper with the
  finite-machine constructions of Appendix C).

`SameComponentPairs.lean` proves `SameComponentX` from these four statements.

Formalization: one-sided orbit closures as everywhere in this branch. The singular norm
`‖F_s‖₂` of the paper is the distance `acDist` of `F` to the absolutely continuous vectors
(equal to `‖F_s‖₂` under the Lebesgue decomposition into orthogonal closed subspaces).
In `PisotPair` the marginals of `τ` are assumed dominated by `ν` (in the paper this is
automatic: `T^{Dp}`-invariant probabilities of the uniquely ergodic system are `≤ Dp ν`);
this only weakens the statement.
-/

set_option autoImplicit false

open MeasureTheory Filter ComplexConjugate
open scoped ENNReal InnerProductSpace

namespace GelfondSarnak.Morphic

noncomputable section

/-! ### Primitive presentations, Perron roots, length relations, Pisot numbers -/

namespace MorphicPresentation

variable (P : MorphicPresentation)

/-- Primitivity: some power of the substitution has every letter in every image. -/
def Primitive : Prop := ∃ k : ℕ, 1 ≤ k ∧ ∀ a b : P.Letter, b ∈ P.letterIter k a

/-- `β` is the Perron root of the incidence matrix: it has a positive eigenvector. -/
def PerronRoot (β : ℝ) : Prop :=
  ∃ r : P.Letter → ℝ, (∀ a, 0 < r a) ∧ (P.incidence.map (Int.cast : ℤ → ℝ)).mulVec r = β • r

/-- The length relation `M^{i₀} f(M) u = 0` for the output-length column `u`. -/
def LengthRelation (f : Polynomial ℤ) (i0 : ℕ) : Prop :=
  (P.incidence ^ i0 * Polynomial.aeval P.incidence f).mulVec (P.tileLen 0) = 0

end MorphicPresentation

/-- A Pisot number: a real algebraic integer `β > 1` whose other conjugates lie strictly
inside the unit disk (integers `≥ 2` included). -/
def IsPisot (β : ℝ) : Prop :=
  IsIntegral ℤ β ∧ 1 < β ∧
    ∀ z : ℂ, Polynomial.aeval z (minpoly ℤ β) = 0 → z ≠ (β : ℂ) → ‖z‖ < 1

/-! ### Pure point projection and distance to the absolutely continuous vectors -/

section Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- All eigenvectors of `U` (eigenvalues on the unit circle). -/
def eigenvectors (U : H →ₗᵢ[ℂ] H) : Set H := {v | ∃ α : Circle1, U v = fourier (1 : ℤ) α • v}

/-- The closed span of all eigenvectors (the discrete-spectrum subspace). -/
def ppEigenspan (U : H →ₗᵢ[ℂ] H) : Submodule ℂ H :=
  (Submodule.span ℂ (eigenvectors U)).topologicalClosure

instance ppEigenspan_completeSpace [CompleteSpace H] (U : H →ₗᵢ[ℂ] H) :
    CompleteSpace (ppEigenspan U) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- The orthogonal projection `F ↦ F_pp` onto the discrete-spectrum subspace. -/
def ppProjection [CompleteSpace H] (U : H →ₗᵢ[ℂ] H) : H →L[ℂ] H :=
  (ppEigenspan U).starProjection

/-- `‖F_s‖₂`: the distance from `v` to the absolutely continuous vectors. -/
def acDist (U : H →ₗᵢ[ℂ] H) (v : H) : ℝ := Metric.infDist v {w | HasACSpectrum U w}

/-- Absolutely continuous vectors have no discrete part. -/
theorem ppProjection_eq_zero_of_hasACSpectrum [CompleteSpace H] {U : H →ₗᵢ[ℂ] H}
    {a : H} (ha : HasACSpectrum U a) : ppProjection U a = 0 := by
  have hmem : a ∈ (ppEigenspan U)ᗮ := by
    rw [ppEigenspan, Submodule.orthogonal_closure, Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction (p := fun u _ => ⟪u, a⟫_ℂ = 0) ?_ ?_ ?_ ?_ hu
    · rintro v ⟨α, hv⟩
      rw [inner_eq_zero_symm]
      exact inner_eq_zero_of_hasACSpectrum_of_eigen ha hv
    · simp
    · intro x y _ _ hx hy
      rw [inner_add_left, hx, hy, add_zero]
    · intro c x _ hx
      rw [inner_smul_left, hx, mul_zero]
  rw [ppProjection, Submodule.starProjection_apply,
    Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr hmem]
  rfl

theorem acDist_eq_zero_of_hasACSpectrum {U : H →ₗᵢ[ℂ] H} {a : H} (ha : HasACSpectrum U a) :
    acDist U a = 0 :=
  Metric.infDist_zero_of_mem ha

theorem acDist_le (U : H →ₗᵢ[ℂ] H) (v w : H) : acDist U v ≤ acDist U w + dist v w :=
  Metric.infDist_le_infDist_add_dist

end Spectral

/-! ### Vanishing of absolutely continuous pairings -/

/-- For `T^a × T^b`-invariant probabilities with marginals dominated by `μ`, every
`F ∈ L²(μ)` with absolutely continuous `T`-spectrum in the first coordinate pairs to zero
with every `G ∈ L²(μ)` in the second coordinate. -/
def ACPairsVanish (P : MorphicPresentation) (μ : Measure P.OrbitClosure)
    (hμ : MeasurePreserving P.orbitShift μ μ) (a b : ℕ) : Prop :=
  ∀ (τ : Measure (P.OrbitClosure × P.OrbitClosure)) [IsProbabilityMeasure τ],
    MeasurePreserving (Prod.map (P.orbitShift^[a]) (P.orbitShift^[b])) τ τ →
    ∀ K : ℝ≥0∞, K ≠ ∞ → τ.map Prod.fst ≤ K • μ → τ.map Prod.snd ≤ K • μ →
    ∀ (F G : P.OrbitClosure → ℂ) (hF : MemLp F 2 μ), MemLp G 2 μ →
      HasACSpectrum (koopman hμ) (hF.toLp F) → ∫ z, F z.1 * conj (G z.2) ∂τ = 0

/-! ### The statements -/

/-- Statement, proved (`crossTypeOrthogonality_of` in `CrossType.lean`, from the standard
spectral statements). Paper, proof of d:same-component: "its remaining singular
part is orthogonal to the faster absolutely continuous part". For a `T^a × T^b`-invariant
probability with marginals dominated by `μ`, an absolutely continuous `F` in the first
coordinate and a singular `G` in the second pair to zero. -/
def CrossTypeOrthogonality : Prop :=
  ∀ (P : MorphicPresentation) (μ : Measure P.OrbitClosure) [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving P.orbitShift μ μ) (a b : ℕ), 1 ≤ a → 1 ≤ b →
    ∀ (τ : Measure (P.OrbitClosure × P.OrbitClosure)) [IsProbabilityMeasure τ],
    MeasurePreserving (Prod.map (P.orbitShift^[a]) (P.orbitShift^[b])) τ τ →
    ∀ K : ℝ≥0∞, K ≠ ∞ → τ.map Prod.fst ≤ K • μ → τ.map Prod.snd ≤ K • μ →
    ∀ (F G : P.OrbitClosure → ℂ) (hF : MemLp F 2 μ) (hG : MemLp G 2 μ),
      HasACSpectrum (koopman hμ) (hF.toLp F) → HasSingularSpectrum (koopman hμ) (hG.toLp G) →
      ∫ z, F z.1 * conj (G z.2) ∂τ = 0

/-- Statement, proved (`returnLengthAlternative_of` in `ReturnPeriodic.lean`) from its aperiodic
case `ReturnLengthAlternativeAperiodic` (`ReturnSpace.lean`); the periodic case is
`acPairsVanish_of_periodic`. Paper, subsection d:returns: d:return-space, the return-length
recurrence (d:return-asymptotic, d:return-eigen, d:prefix-error), d:translation-configurations,
d:prefix-graphs, d:local-modulus, d:neutral-diameters, d:neutral-multidepth,
d:geometric-pair-bound (case `ρ ≥ 1`, and the periodic case), d:return-trace, d:active-gaps
and d:return-recoding (case `ρ < 1`), on `X_w`. For every ergodic invariant probability `μ`
either the absolutely continuous pairings in the slower coordinate vanish for all
`1 ≤ p < q` and all `D`, or `μ` is the image of an invariant probability of a primitive
nonerasing output system embedded in `X_w` whose length column satisfies
`(M')^{i₀} f_Λ(M') u' = 0`, with `Λ = k ≥ 2` an integer or `Λ` a nonintegral Pisot Perron
root. (The recoded output system is a subshift of the decorated system; composing with the
letter map of `d:components` embeds it in `X_w`.) -/
def ReturnLengthAlternative : Prop :=
  ∀ (P : MorphicPresentation) (μ : Measure P.OrbitClosure) [IsProbabilityMeasure μ]
    (hμ : Ergodic P.orbitShift μ),
    (∀ D : ℕ, 1 ≤ D → ∀ p q : ℕ, 1 ≤ p → p < q →
      ACPairsVanish P μ hμ.toMeasurePreserving (D * p) (D * q)) ∨
    ∃ (P' : MorphicPresentation) (e : P'.OrbitClosure → P.OrbitClosure)
      (ν : Measure P'.OrbitClosure),
      P'.Nonerasing ∧ P'.Primitive ∧ Continuous e ∧ Function.Injective e ∧
      (∀ x, e (P'.orbitShift x) = P.orbitShift (e x)) ∧ IsProbabilityMeasure ν ∧
      MeasurePreserving P'.orbitShift ν ν ∧ ν.map e = μ ∧
      ((∃ k : ℕ, 2 ≤ k ∧ ∃ i0 : ℕ,
          P'.LengthRelation (Polynomial.X - Polynomial.C (k : ℤ)) i0) ∨
        (∃ β : ℝ, IsPisot β ∧ (∀ n : ℤ, (n : ℝ) ≠ β) ∧ P'.PerronRoot β ∧
          ∃ i0 : ℕ, P'.LengthRelation (minpoly ℤ β) i0))

/-- Statement, proved (`integralPair_of` in `IntegralPairReduction.lean`) from its
finite-machine part `IntegralCenteredApproximation`, with the spectral part
(`d:progression-projection`, unique ergodicity of primitive systems) proved.
Paper: d:integral-pair. Let `M` be the primitive incidence
matrix of a substitution with nonerasing output and `M^{i₀}(M − kI)u = 0` for an integer
`k ≥ 2`. On its output system with invariant probability `ν` there is a threshold `p₀`,
independent of `D, F, G`, such that for primes `p₀ < p < q` and continuous `F, G`
`limsup_N sup_{x,y} |N⁻¹ ∑_{n<N} F(T^{Dpn}x) conj G(T^{Dqn}y)| ≤ D √(pq) ‖F_s‖₂ ‖G‖₂`
(stated with an arbitrary `ε > 0` for the upper limit). -/
def IntegralPair : Prop :=
  ∀ (P : MorphicPresentation), P.Nonerasing → P.Primitive → ∀ k : ℕ, 2 ≤ k → ∀ i0 : ℕ,
    P.LengthRelation (Polynomial.X - Polynomial.C (k : ℤ)) i0 →
    ∀ (ν : Measure P.OrbitClosure) [IsProbabilityMeasure ν]
      (hν : MeasurePreserving P.orbitShift ν ν),
    ∃ p₀ : ℕ, ∀ D : ℕ, 1 ≤ D → ∀ p q : ℕ, p.Prime → q.Prime → p₀ < p → p < q →
    ∀ (F G : C(P.OrbitClosure, ℂ)) (ε : ℝ), 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ x y : P.OrbitClosure,
        ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
            F (P.orbitShift^[D * p * n] x) * conj (G (P.orbitShift^[D * q * n] y))‖ ≤
          D * Real.sqrt (p * q) * acDist (koopman hν) (ContinuousMap.toLp 2 ν ℂ F) *
            ‖ContinuousMap.toLp 2 ν ℂ G‖ + ε

/-- Statement, proved as `pisotPair_of_digits` in `Morphic/PisotDigits.lean` (Appendix E,
Theorem d:pisot-pair, proved in the paper with the finite-machine constructions of
Appendix C). Let `M` be primitive with nonintegral Pisot Perron root `β` and
`M^{i₀} f_β(M) u = 0` for the output-length column `u`. On its output system `(X, T, ν)`
there is `p₀`, independent of `D`, such that every `T^{Dp} × T^{Dq}`-invariant
probability `τ` (marginals dominated by `ν`), for distinct primes `p, q > p₀`, satisfies
`∫ F(x) conj G(y) dτ = ∫ F_pp(x) conj G_pp(y) dτ` for `F, G ∈ L²(ν)`. -/
def PisotPair : Prop :=
  ∀ (P : MorphicPresentation), P.Nonerasing → P.Primitive → ∀ β : ℝ, IsPisot β →
    (∀ n : ℤ, (n : ℝ) ≠ β) → P.PerronRoot β → ∀ i0 : ℕ, P.LengthRelation (minpoly ℤ β) i0 →
    ∀ (ν : Measure P.OrbitClosure) [IsProbabilityMeasure ν]
      (hν : MeasurePreserving P.orbitShift ν ν),
    ∃ p₀ : ℕ, ∀ D : ℕ, 1 ≤ D → ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → p₀ < p → p₀ < q →
    ∀ (τ : Measure (P.OrbitClosure × P.OrbitClosure)) [IsProbabilityMeasure τ],
      MeasurePreserving (Prod.map (P.orbitShift^[D * p]) (P.orbitShift^[D * q])) τ τ →
    ∀ K : ℝ≥0∞, K ≠ ∞ → τ.map Prod.fst ≤ K • ν → τ.map Prod.snd ≤ K • ν →
    ∀ (F G : P.OrbitClosure → ℂ) (hF : MemLp F 2 ν) (hG : MemLp G 2 ν),
      ∫ z, F z.1 * conj (G z.2) ∂τ =
        ∫ z, (ppProjection (koopman hν) (hF.toLp F) : P.OrbitClosure → ℂ) z.1 *
          conj ((ppProjection (koopman hν) (hG.toLp G) : P.OrbitClosure → ℂ) z.2) ∂τ

end

end GelfondSarnak.Morphic
