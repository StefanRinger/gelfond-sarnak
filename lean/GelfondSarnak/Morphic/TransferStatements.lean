import GelfondSarnak.Morphic.Extraction
import Mathlib.Dynamics.Ergodic.Ergodic

/-!
# Statements for the proof of `d:ac-transfer` (Appendix E, `d:transfer-section`)

The proof of `d:ac-transfer` first passes to a subsequence along which
`|I_N|/N → c > 0` and the full empirical measure
`ρ = lim N⁻¹ ∑_{n ≤ N} δ_{x_{N,n}}` exists, puts `ν = D⁻¹ ∑_{r<D} T^r_* ρ` and uses
`ξ_X ≤ c⁻¹ ρ ≤ (D/c) ν` (`d:empirical-domination`). It then proves the claim for
`F ∈ L²(ν)` with absolutely continuous `T`-spectrum ("the transfer on an invertible
model") and transports it to `F ∈ L²(ξ_X)` by `d:spectral-transport`.

Here `T` acts on the tagged system `X_w × ℂ` as `T × id` (`sysStep 1`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace BoundedContinuousFunction ENNReal

variable {P : MorphicPresentation}

namespace EmpiricalData

/-- The same tagged points over the full range `[1, N_j]`. -/
def full (d : EmpiricalData P) : EmpiricalData P where
  N := d.N
  lo _ := 1
  hi := d.N
  point := d.point
  weight := d.weight

end EmpiricalData

/-- The full empirical limit `ρ = lim_j N_j⁻¹ ∑_{n ≤ N_j} δ_{x_{j,n}}` of the tagged
points (weak convergence against bounded continuous functions). -/
def IsFullLimit (d : EmpiricalData P) (ρ : Measure P.SysPoint) : Prop :=
  IsProbabilityMeasure ρ ∧ ∀ f : P.SysPoint →ᵇ ℂ,
    Tendsto (fun j => ((d.N j : ℂ))⁻¹ * ∑ n ∈ Finset.Icc 1 (d.N j), f (d.point j n)) atTop
      (𝓝 (∫ x, f x ∂ρ))

/-- `ν = D⁻¹ ∑_{r < D} (T^r × id)_* ρ`. -/
def averagedMeasure (D : ℕ) (ρ : Measure P.SysPoint) : Measure P.SysPoint :=
  (D : ℝ≥0∞)⁻¹ • ∑ r ∈ Finset.range D, ρ.map (P.sysStep r)

/-- Statement, proved (`spectralTransport_of`).
Paper: d:spectral-transport (Lemma "Change of measure and
power"), last clause. Let `ν` be `R`-invariant, `ξ` be `R^a`-invariant, `a ≥ 1`,
`ξ ≪ ν` and `r = dξ/dν`. If `F ∈ L²(ξ)` has absolutely continuous `R^a`-spectrum,
then `F 1_{r ≥ 1/m} ∈ L²(ν)` has absolutely continuous `R`-spectrum. (The `L²(ξ)`
convergence `F 1_{r ≥ 1/m} → F` is proved separately.) -/
def SpectralTransport : Prop :=
  ∀ (Z : Type) [MeasurableSpace Z] (R S : Z → Z) (a : ℕ), 1 ≤ a → (∀ z, S z = R^[a] z) →
    ∀ (ν ξ : Measure Z) [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
      (hR : MeasurePreserving R ν ν) (hS : MeasurePreserving S ξ ξ), ξ ≪ ν →
    ∀ (F : Z → ℂ) (hF : MemLp F 2 ξ), HasACSpectrum (koopman hS) (hF.toLp F) →
    ∀ m : ℕ, 1 ≤ m →
      ∃ hFm : MemLp ({z | (m : ℝ≥0∞)⁻¹ ≤ ξ.rnDeriv ν z}.indicator F) 2 ν,
        HasACSpectrum (koopman hR) (hFm.toLp _)

/-- Statement, proved (`acTransferInvariant_of`).
Paper, proof of d:ac-transfer, paragraph "The transfer on an invertible model":
along data with `|I_j|/N_j → c > 0` and a full empirical limit `ρ`, every
`G ∈ L²(ν)`, `ν = D⁻¹ ∑_{r<D} T^r_* ρ`, with absolutely continuous `T`-spectrum
satisfies `∫ G(x) conj(B(y)) dξ = 0` for the joint limit `ξ`. (Ergodic
decomposition, `d:multiples-marginal`, `d:same-component` and `a:prime-transfer`
enter here.) -/
def ACTransferInvariant : Prop :=
  ∀ (P : MorphicPresentation) (D : ℕ), 1 ≤ D →
    ∀ d : EmpiricalData P, d.Standing → d.FewResets D → d.FiniteTags →
    ∀ ξ : Measure P.JointPoint, IsJointLimit d ξ →
    ∀ ρ : Measure P.SysPoint, IsFullLimit d ρ →
    ∀ c : ℝ, 0 < c → Tendsto (fun j => ((d.window j).card : ℝ) / d.N j) atTop (𝓝 c) →
    ∀ (hν : MeasurePreserving (P.sysStep 1) (averagedMeasure D ρ) (averagedMeasure D ρ))
      (G : P.SysPoint → ℂ) (hG : MemLp G 2 (averagedMeasure D ρ)),
      HasACSpectrum (koopman hν) (hG.toLp G) →
        ∫ z, conj (z.2 0) * G z.1 ∂ξ = 0

/-- Statement, proved (`finiteErgodicDecomposition_of`).
Paper: d:tile-frequencies ("There are finitely many ergodic
invariant probabilities on `X`") together with the standard ergodic decomposition,
on the tagged one-sided system: every `T`-invariant probability carried by finitely
many tags is a finite sum of pieces on disjoint invariant Borel sets `X_i` of
positive mass whose normalized restrictions are ergodic (proof of d:ac-transfer:
"Write `ν = ∑ a_i ν_i` for the finite ergodic list. Choose disjoint invariant Borel
sets `X_i` …"). -/
def FiniteErgodicDecomposition : Prop :=
  ∀ (P : MorphicPresentation) (ν : Measure P.SysPoint) [IsProbabilityMeasure ν],
    MeasurePreserving (P.sysStep 1) ν ν →
    (∃ T : Set ℂ, T.Finite ∧ ν {p | p.2 ∉ T} = 0) →
    ∃ (k : ℕ) (A : Fin k → Set P.SysPoint), (∀ i, MeasurableSet (A i)) ∧
      (∀ i, P.sysStep 1 ⁻¹' A i = A i) ∧ Pairwise (fun i i' => Disjoint (A i) (A i')) ∧
      ν (⋃ i, A i)ᶜ = 0 ∧
      ∀ i, 0 < ν (A i) ∧ Ergodic (P.sysStep 1) ((ν (A i))⁻¹ • ν.restrict (A i))

/-- Statement, proved (`sameComponentRestricted_of`).
Paper: d:same-component (Theorem "Two speeds on the same
component"), in the restricted form used in the proof of d:ac-transfer: for an
invariant Borel set `A` on which `ν` is ergodic there is `p₀` such that for distinct
primes `p, q > p₀` and every `T^{Dp} × T^{Dq}`-invariant finite measure `τ` with
marginals `≤ K ν`, and every `F ∈ L²(ν)` with absolutely continuous `T`-spectrum,
`∫ (1_A F)(x) conj((1_A F)(y)) dτ = 0` (restrict `τ` to `A × A`, normalize, and apply
d:same-component to the ergodic `ν_A`). -/
def SameComponentRestricted : Prop :=
  ∀ (P : MorphicPresentation) (D : ℕ), 1 ≤ D →
    ∀ (ν : Measure P.SysPoint) [IsProbabilityMeasure ν]
      (hν : MeasurePreserving (P.sysStep 1) ν ν), (∃ T : Set ℂ, T.Finite ∧ ν {p | p.2 ∉ T} = 0) →
      ∀ (A : Set P.SysPoint), MeasurableSet A →
      P.sysStep 1 ⁻¹' A = A → 0 < ν A → Ergodic (P.sysStep 1) ((ν A)⁻¹ • ν.restrict A) →
    ∃ p₀ : ℕ, ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → p₀ < p → p₀ < q →
    ∀ (τ : Measure (P.SysPoint × P.SysPoint)) [IsFiniteMeasure τ],
      MeasurePreserving (Prod.map (P.sysStep (D * p)) (P.sysStep (D * q))) τ τ →
    ∀ K : ℝ≥0∞, K ≠ ∞ → τ.map Prod.fst ≤ K • ν → τ.map Prod.snd ≤ K • ν →
    ∀ (F : P.SysPoint → ℂ) (hF : MemLp F 2 ν), HasACSpectrum (koopman hν) (hF.toLp F) →
      ∫ z, A.indicator F z.1 * conj (A.indicator F z.2) ∂τ = 0

/-- Statement, proved (`multiplesMarginal_of`).
Paper: d:multiples-marginal. Along data with `o(N)` resets and
a full empirical limit `ρ`, there is a finite set `E` (the union of the finite prime
sets of d:rational-primes) such that for every `h ≥ 1` whose prime divisors avoid `E`,
`(h/N) ∑_{m ≤ N/h} δ_{x_{N,hm}} → ρ`. -/
def MultiplesMarginal : Prop :=
  ∀ (P : MorphicPresentation) (D : ℕ), 1 ≤ D →
    ∀ d : EmpiricalData P, d.Standing → d.FewResets D → d.FiniteTags →
    ∀ ρ : Measure P.SysPoint, IsFullLimit d ρ →
    ∃ E : Finset ℕ, ∀ h : ℕ, 1 ≤ h → (∀ p : ℕ, p.Prime → p ∣ h → p ∉ E) →
      ∀ f : P.SysPoint →ᵇ ℂ, Tendsto (fun j => (h : ℂ) / d.N j *
        ∑ m ∈ Finset.Icc 1 (d.N j / h), f (d.point j (h * m))) atTop (𝓝 (∫ x, f x ∂ρ))

end

end GelfondSarnak.Morphic
