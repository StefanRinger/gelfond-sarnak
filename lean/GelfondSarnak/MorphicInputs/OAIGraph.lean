import GelfondSarnak.Morphic.Statements
import Mathlib.Analysis.SpecialFunctions.Pow.Real


/-!
# OAI Proposition 10.1 and Lemma 11.2 with the normalization (10.1)–(10.6)

OAI = *Ordinary two-point correlations of multiplicative functions* (preprint, `openai/math`,
commit `3344da59991ed94f9ba711217b29c1d760badfa6`,
`preprints/Ordinary-two-point-correlations-of-multiplicative-functions-September-24-2026/`),
Sections 10 and 11. The paper uses both statements in the proof of Proposition d:projected-flatness
("We specify the external graph normalization exactly. [...] use [OAI, (10.1)–(10.6)]"), with
`ξ` of the paper in the role of OAI's `τ` and `B₀` in the role of `B`.

Normalization (10.1): `ε = 10⁻⁴, η = ε/100, κ = 400/η, A = exp(2κ), c_* = ε/100`, and
`θ = β_Z² = 1/4`. (10.2): core band `C = {p : B^{1−η} < log p ≤ B}`, center band
`Z = {p : B^{1−ε} < log p ≤ B^{1−η}}`, `S = C ∪ Z`, `P₀ = exp(B^{1−ε})`; `v_C = ∑_{p∈C} 1/p`.
(10.3): an admissible divisor family is a collection of squarefree products of primes in `S`
with `d > 1`, `H < d ≤ τH`, `1 ≤ H ≤ exp(C₀B)`, `ω(d) ≤ J = ⌈C₀ log B⌉`. (10.4): a permitted
cutoff `w_d : ℤ → [0, 1]` is a function of the residues `x mod p`, `p ∈ C`, vanishing unless
`k_d(x) = #{p ∈ C : p ∣ x, p ∤ d} ≥ v_C − T√v_C`. (10.5): the edge weight
`g_d(x, y) = w_d(x) w_d(y) A^{ω_C(d)} 1_{d_C ∣ x} ∏_{p ∣ d, p ∈ Z} (1_{p∣x} − θ/p)`.
(10.6): `L₀ = ∏_{p∈C} (1 + A/p) ∏_{p∈Z} (1 + 1/p)`.

The two results are stated in the wording of the preprint. Proposition 10.1 is proved in
`Morphic/OAITraceAssembly.lean`, Lemma 11.2 in `MorphicInputs/OAIMassProof.lean`.
-/

set_option autoImplicit false

namespace GelfondSarnak.MorphicInputs

noncomputable section

open Filter
open scoped BigOperators

/-- (10.1) `ε = 10⁻⁴`. -/
def oaiEps : ℝ := 1 / 10000

/-- (10.1) `η = ε/100`. -/
def oaiEta : ℝ := oaiEps / 100

/-- (10.1) `κ = 400/η`. -/
def oaiKappa : ℝ := 400 / oaiEta

/-- (10.1) `A = exp(2κ)`. -/
def oaiA : ℝ := Real.exp (2 * oaiKappa)

/-- (10.1) `c_* = ε/100`. -/
def oaiCstar : ℝ := oaiEps / 100

/-- `θ = β_Z² = 1/4`. -/
def oaiTheta : ℝ := 1 / 4

/-- (10.2) The core band `C = {p : B^{1−η} < log p ≤ B}`. -/
def coreBand (B : ℝ) : Finset ℕ :=
  (Finset.range (⌊Real.exp B⌋₊ + 1)).filter fun p =>
    p.Prime ∧ B ^ (1 - oaiEta) < Real.log p ∧ Real.log p ≤ B

/-- (10.2) The center band `Z = {p : B^{1−ε} < log p ≤ B^{1−η}}`. -/
def centerBand (B : ℝ) : Finset ℕ :=
  (Finset.range (⌊Real.exp B⌋₊ + 1)).filter fun p =>
    p.Prime ∧ B ^ (1 - oaiEps) < Real.log p ∧ Real.log p ≤ B ^ (1 - oaiEta)

/-- (10.2) `S = C ∪ Z`. -/
def bandSet (B : ℝ) : Finset ℕ := coreBand B ∪ centerBand B

/-- (10.2) `P₀ = exp(B^{1−ε})`. -/
def oaiP0 (B : ℝ) : ℝ := Real.exp (B ^ (1 - oaiEps))

/-- `v_C = ∑_{p∈C} 1/p`. -/
def coreMass (B : ℝ) : ℝ := ∑ p ∈ coreBand B, (1 : ℝ) / p

/-- (10.6) `L₀ = ∏_{p∈C} (1 + A/p) ∏_{p∈Z} (1 + 1/p)`. -/
def oaiL0 (B : ℝ) : ℝ :=
  (∏ p ∈ coreBand B, (1 + oaiA / p)) * ∏ p ∈ centerBand B, (1 + 1 / (p : ℝ))

/-- `ω_C(d)`, the number of core primes dividing `d`. -/
def omegaCore (B : ℝ) (d : ℕ) : ℕ := (d.primeFactors ∩ coreBand B).card

/-- `d_C = ∏_{p ∣ d, p ∈ C} p`. -/
def coreDivisor (B : ℝ) (d : ℕ) : ℕ := ∏ p ∈ d.primeFactors ∩ coreBand B, p

/-- (10.4) `k_d(x) = #{p ∈ C : p ∣ x, p ∤ d}`. -/
def coreCount (B : ℝ) (d : ℕ) (x : ℤ) : ℕ :=
  ((coreBand B).filter fun p : ℕ => (p : ℤ) ∣ x ∧ ¬ p ∣ d).card

/-- (10.3) An admissible divisor family at scale `B` with parameters `τ, C₀` and lower endpoint
`H`: squarefree products of primes in `S` with `d > 1`, `H < d ≤ τH`, `1 ≤ H ≤ exp(C₀B)`,
`ω(d) ≤ J = ⌈C₀ log B⌉`. -/
def IsAdmissibleFamily (B τ C₀ H : ℝ) (D : Finset ℕ) : Prop :=
  1 ≤ H ∧ H ≤ Real.exp (C₀ * B) ∧
    ∀ d ∈ D, Squarefree d ∧ (∀ p ∈ d.primeFactors, p ∈ bandSet B) ∧ 1 < d ∧ H < d ∧
      (d : ℝ) ≤ τ * H ∧ (d.primeFactors.card : ℤ) ≤ ⌈C₀ * Real.log B⌉

/-- (10.4) A permitted cutoff for `d`: values in `[0, 1]`, a function of the residues `x mod p`,
`p ∈ C`, vanishing unless `k_d(x) ≥ v_C − T√v_C`. -/
def IsPermittedCutoff (B T : ℝ) (d : ℕ) (w : ℤ → ℝ) : Prop :=
  (∀ x, 0 ≤ w x ∧ w x ≤ 1) ∧
    (∀ x y : ℤ, (∀ p ∈ coreBand B, (x : ZMod p) = (y : ZMod p)) → w x = w y) ∧
    ∀ x, (coreCount B d x : ℝ) < coreMass B - T * Real.sqrt (coreMass B) → w x = 0

/-- (10.5) The edge weight
`g_d(x, y) = w_d(x) w_d(y) A^{ω_C(d)} 1_{d_C ∣ x} ∏_{p ∣ d, p ∈ Z} (1_{p∣x} − θ/p)`. -/
def edgeWeight (B : ℝ) (d : ℕ) (w : ℤ → ℝ) (x y : ℤ) : ℝ :=
  w x * w y * oaiA ^ omegaCore B d * (if (coreDivisor B d : ℤ) ∣ x then 1 else 0) *
    ∏ p ∈ d.primeFactors ∩ centerBand B, ((if (p : ℤ) ∣ x then 1 else 0) - oaiTheta / p)

/-- Statement, proved as `oaiDivisorGraphEstimate_of_highTrace` in
`Morphic/OAITraceAssembly.lean` (literature: OAI, Proposition 10.1, "Divisor graph estimate",
inequality (10.8)). Fix `h ≥ 1, 1 < τ < 2, C₀ ≥ 1, T > 0`, and use (10.1)–(10.6). For every
sufficiently large `B`, every admissible family `D`, all permitted cutoffs `w_d`, all
coefficients `|a_d| ≤ 1`, and all `F, G : ℕ → 𝔻`, `limsup_{X→∞} |X⁻¹ ∑_{1≤x≤X} ∑_{d∈D} a_d
F(x) G(x+hd) g_d(x, x+hd)| ≪ L₀
B^{−1−c_*/2}`; the implied constant and the threshold for `B` depend only on `h, τ, C₀,
T` (the upper limit is stated with an arbitrary `δ > 0`). -/
def OAIDivisorGraphEstimate : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∀ τ : ℝ, 1 < τ → τ < 2 → ∀ C₀ : ℝ, 1 ≤ C₀ → ∀ T : ℝ, 0 < T →
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℝ in atTop,
      ∀ (H : ℝ) (D : Finset ℕ), IsAdmissibleFamily B τ C₀ H D →
      ∀ w : ℕ → ℤ → ℝ, (∀ d ∈ D, IsPermittedCutoff B T d (w d)) →
      ∀ a : ℕ → ℂ, (∀ d, ‖a d‖ ≤ 1) →
      ∀ F G : ℕ → ℂ, (∀ x, ‖F x‖ ≤ 1) → (∀ x, ‖G x‖ ≤ 1) →
      ∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℕ in atTop,
        ‖(X : ℂ)⁻¹ * ∑ x ∈ Finset.Icc 1 X, ∑ d ∈ D,
            a d * F x * G (x + h * d) *
              (edgeWeight B d (w d) (x : ℤ) ((x + h * d : ℕ) : ℤ) : ℂ)‖ ≤
          K * oaiL0 B * B ^ (-1 - oaiCstar / 2) + δ

/-- Statement, proved as `oaiDivisorIntervalMass_holds` in `MorphicInputs/OAIMassProof.lean`
(literature: OAI, Lemma 11.2, "A divisor interval carrying positive mass", (11.5)–(11.6)). Let
`f₁, f₂ : ℕ → ℂ` be one-bounded multiplicative functions with `f₁(1) = f₂(1) = 1` and
`∑_p (1 − |f_i(p)|)/p < ∞` (11.1). Fix `1 < τ < 2`. There are constants `C₀ ≥ 1` and `c > 0`
such that for every sufficiently large `B` one can choose `1 ≤ H ≤ exp(C₀B)` and a family `D`
of squarefree `S`-products with `H < d ≤ τH`, `d > 1`, `ω(d) ≤ J = ⌈C₀ log B⌉`,
`|f₁(d) f₂(d)| ≥ 1/2` (11.5) and `∑_{d∈D} A^{ω_C(d)}/d ≥ c L₀/B` (11.6). -/
def OAIDivisorIntervalMass : Prop :=
  ∀ f₁ f₂ : ℕ → ℂ, (∀ n, ‖f₁ n‖ ≤ 1) → (∀ n, ‖f₂ n‖ ≤ 1) →
    Morphic.CoprimeMultiplicative f₁ → Morphic.CoprimeMultiplicative f₂ →
    f₁ 1 = 1 → f₂ 1 = 1 →
    Summable (fun p : Nat.Primes => (1 - ‖f₁ p‖) / (p : ℝ)) →
    Summable (fun p : Nat.Primes => (1 - ‖f₂ p‖) / (p : ℝ)) →
    ∀ τ : ℝ, 1 < τ → τ < 2 → ∃ C₀ c : ℝ, 1 ≤ C₀ ∧ 0 < c ∧ ∀ᶠ B : ℝ in atTop,
      ∃ (H : ℝ) (D : Finset ℕ), IsAdmissibleFamily B τ C₀ H D ∧
        (∀ d ∈ D, (1 / 2 : ℝ) ≤ ‖f₁ d * f₂ d‖) ∧
        c * oaiL0 B / B ≤ ∑ d ∈ D, oaiA ^ omegaCore B d / (d : ℝ)

end

end GelfondSarnak.MorphicInputs
