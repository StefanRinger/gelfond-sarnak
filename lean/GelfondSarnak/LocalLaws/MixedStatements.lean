import Mathlib.Data.Nat.Fib.Zeckendorf
import GelfondSarnak.PisotNumeration.Interface
import GelfondSarnak.Transfer.BilinearExceptions
import GelfondSarnak.Transfer.TentWeights
import GelfondSarnak.Transfer.RowWeyl
import GelfondSarnak.Differencing.Interval

/-!
# Mixed Zeckendorf and ordinary-base laws: statements

Paper, Appendix `pisot-laws.tex`, Sections `cllt:mixed-results` through
`cllt:mixed-inversion`. This file contains only definitions and statements; the
statements are proved in the files `Mixed*` of this directory, see `MixedLawsFinal.lean`.

## Paper statements

* `MixedJointLLTStatement`: Theorem `cllt:jointLLT` (joint local limit).
* `MixedJointLargeStatement`, `MixedJointLargeSingleStatement`, `MixedCharacterStatement`:
  Theorem `cllt:jointlarge` (mixed character bounds, eq. `cllt:jointbound`, and its last
  sentence).
* `MixedJointWordsStatement`: Corollary `cllt:jointwords`.
* `MixedSparseStatement`: Lemma `cllt:sparse` (near cancellation).
* `MixedArithmeticModesStatement`: Lemma `cllt:jointminor` (arithmetic modes).
* `MixedMomentsStatement`: Lemma `cllt:jointmom` (growing mixed moments).

## Unnamed steps of the proofs

* `MixedWeightMeanStatement`: eq. `cllt:jointweight` (Section `cllt:mixed-translation`, the mixed
  weight and its mean, with the rational shift `β` of case Q).
* `MixedBoxBoundsStatement`: the dyadic Type I and Type II box bounds that Sections
  `cllt:mixed-translation`, `cllt:mixed-tests` and `cllt:jointtree` (up to "Arithmetic transfer")
  produce: case Z (`D_z`) and case Q (`D_q`).
* `MixedTransferStatement`: paragraph "Arithmetic transfer" of Section `cllt:jointtree`.
* `MixedOffCentreStatement`: the off-centre bound of Section `cllt:mixed-inversion`.
* `MixedModelStatement`: the model bounds of Section `cllt:mixed-inversion` (even moments and the
  Gaussian characteristic function of the comparison model).
* `MixedCentralComparisonStatement`: the moment comparison of Section `cllt:mixed-inversion`
  (error `O(u_* L^{-6})` for the central characteristic function).
* `MixedCentralGaussStatement`: eq. `cllt:jointgauss`, in the strengthened form with central
  error `O(u_* w + L^{-5})` that the inversion uses.

## Linear forms in logarithms

The proof of `cllt:sparse` uses the lower bound `Baker.bakerGoldenWeak_holds`
(`Baker/MainFinal.lean`), which is proved in this library.

## Conventions

* `P : ℚ[X]` with `IntValuedPos P` (integer values at the positive integers, the paper's
  hypothesis); the integer value at `n` is `intEval P n = ⌊P(n)⌋`.
* `z(y)` is `zeckSum y = (Nat.zeckendorf y).length`; Mathlib's `Nat.fib i` is the paper's `F_i`
  (`F_1 = F_2 = 1`), and `Nat.zeckendorf` uses indices `i ≥ 2` without adjacent ones.
  `s_q(y)` is `GelfondSarnak.digitSum q y`.
* Completion: at a negative argument both digit sums are zero (`Int.toNat`), as in the paper.
* The sample is `1 ≤ n ≤ ⌊X⌋` (weight `unit`) or the primes `p ≤ X` (weight `prime`), with
  denominator `B(X) = ⌊X⌋` or `π(X)` (`sampleSize`), and `L = s log X`.
* Characters `e(t) = eR t`, `‖t‖ = distZ t`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.Targets GelfondSarnak.Arithmetic GelfondSarnak.Transfer
open scoped BigOperators ComplexConjugate

/-! ## 1. The two numeration systems -/

/-- Paper: `cllt:mixed-results`. The golden ratio `φ = (1 + √5)/2`. -/
def mixedPhi : ℝ := (1 + Real.sqrt 5) / 2

/-- Paper: `cllt:mixed-results`. The Zeckendorf digit sum `z(y)`: the number of binary digits
one of `y` at the Fibonacci places `F_i`, `i ≥ 2`, `F_1 = F_2 = 1`, without adjacent ones. -/
def zeckSum (y : ℕ) : ℕ := (Nat.zeckendorf y).length

/-- The Zeckendorf digit `δ_i(y) ∈ {0, 1}` at the place `F_i` (zero for `i ≤ 1`). -/
def zeckDigit (y i : ℕ) : ℕ := if i ∈ Nat.zeckendorf y then 1 else 0

/-- The ordinary base-`q` digit of `y` of weight `q^j`. -/
def ordDigit (q y j : ℕ) : ℕ := y / q ^ j % q

/-- The completed Zeckendorf digit sum of an integer argument (zero for negative arguments). -/
def zeckZ (v : ℤ) : ℕ := zeckSum v.toNat

/-- The completed base-`q` digit sum `s_q` of an integer argument (zero for negative arguments). -/
def ordZ (q : ℕ) (v : ℤ) : ℕ := digitSum q v.toNat

/-- Paper: `cllt:mixed-results`. `P` takes integer values at the positive integers. -/
def IntValuedPos (P : Polynomial ℚ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ m : ℤ, P.eval (n : ℚ) = m

/-! ## 2. Samples, lengths and the Gaussian main term -/

/-- The sample weight: `unit` for all positive integers, `prime` for the primes. -/
def sampleWeight (primeStarts : Bool) : ArithmeticWeight :=
  if primeStarts then .prime else .unit

/-- Paper: `cllt:mixed-results`. `B(X) = ⌊X⌋` or `π(X)`. -/
def sampleSize (primeStarts : Bool) (X : ℝ) : ℝ :=
  if primeStarts then (primeCount ⌊X⌋₊ : ℝ) else (⌊X⌋₊ : ℝ)

/-- The complex sample average `𝔼_X F = B(X)^{-1} ∑_{n in sample} F(n)`. -/
def sampleMean (primeStarts : Bool) (X : ℝ) (F : ℕ → ℂ) : ℂ :=
  ((sampleSize primeStarts X : ℝ) : ℂ)⁻¹ *
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ((sampleWeight primeStarts).value n : ℂ) * F n

/-- The real sample average. -/
def sampleMeanR (primeStarts : Bool) (X : ℝ) (F : ℕ → ℝ) : ℝ :=
  (sampleSize primeStarts X)⁻¹ *
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (sampleWeight primeStarts).value n * F n

open Classical in
/-- The sample probability of an event, with denominator `B(X)`. -/
def sampleProb (primeStarts : Bool) (X : ℝ) (E : ℕ → Prop) : ℝ :=
  sampleMeanR primeStarts X (fun n => if E n then 1 else 0)

/-- Paper: `cllt:mixed-results`. `L = s log X`. -/
def mixedL (s : ℕ) (X : ℝ) : ℝ := (s : ℝ) * Real.log X

/-- `L_z = L / log φ`. -/
def mixedLz (s : ℕ) (X : ℝ) : ℝ := mixedL s X / Real.log mixedPhi

/-- `L_q = L / log q`. -/
def mixedLq (q s : ℕ) (X : ℝ) : ℝ := mixedL s X / Real.log (q : ℝ)

/-- `μ_z = 1/(φ² + 1)`. -/
def mixedMuZ : ℝ := 1 / (mixedPhi ^ 2 + 1)

/-- `v_z = φ³/(φ² + 1)³`. -/
def mixedVarZ : ℝ := mixedPhi ^ 3 / (mixedPhi ^ 2 + 1) ^ 3

/-- `μ_q = (q − 1)/2`. -/
def mixedMuQ (q : ℕ) : ℝ := ((q : ℝ) - 1) / 2

/-- `v_q = (q² − 1)/12`. -/
def mixedVarQ (q : ℕ) : ℝ := ((q : ℝ) ^ 2 - 1) / 12

/-- `G(k; m, V) = e^{-(k-m)²/(2V)} / √(2πV)`. -/
def mixedGauss (k m V : ℝ) : ℝ :=
  Real.exp (-(k - m) ^ 2 / (2 * V)) / Real.sqrt (2 * Real.pi * V)

open Classical in
/-- Paper: `cllt:mixed-results`. `R_b(X)`: the proportion of the sample with
`P(n) ≡ b (mod q − 1)`, all inputs included (also those with `P(n) < 0`). -/
def mixedResidueMass (P : Polynomial ℚ) (q : ℕ) (primeStarts : Bool) (X : ℝ) (b : ℤ) : ℝ :=
  sampleProb primeStarts X (fun n => intEval P n ≡ b [ZMOD ((q : ℤ) - 1)])

/-! ## 3. Theorem `cllt:jointLLT` -/

/-- Paper: Theorem `cllt:jointLLT` (Joint local limit). "In either sample, for every `η > 0`,
uniformly in integers `a, b`,
`Pr(z(P(n)) = a, s_q(P(n)) = b) = d_q R_b(X) G(a; μ_z L_z, v_z L_z) G(b; μ_q L_q, v_q L_q)
+ O_{η,P,q}(L^{-3/2+η})`", with `d_q = q − 1`, `L = s log X`. -/
def MixedJointLLTStatement : Prop :=
  ∀ P : Polynomial ℚ, IntValuedPos P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
  ∀ q : ℕ, 2 ≤ q → ∀ primeStarts : Bool, ∀ η : ℝ, 0 < η →
    ∃ C X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ a b : ℤ,
      |sampleProb primeStarts X (fun n =>
          (zeckZ (intEval P n) : ℤ) = a ∧ (ordZ q (intEval P n) : ℤ) = b) -
        ((q : ℝ) - 1) * mixedResidueMass P q primeStarts X b *
          mixedGauss a (mixedMuZ * mixedLz P.natDegree X) (mixedVarZ * mixedLz P.natDegree X) *
          mixedGauss b (mixedMuQ q * mixedLq q P.natDegree X)
            (mixedVarQ q * mixedLq q P.natDegree X)| ≤
        C * mixedL P.natDegree X ^ (-(3 / 2 : ℝ) + η)

/-! ## 4. Theorem `cllt:jointlarge` and Corollary `cllt:jointwords` -/

/-- Paper: `cllt:mixed-results`. The mixed phase
`f(n) = e(D(n) + ∑_{j ∈ S_z} θ_j z(P(n+j)) + ∑_a ∑_{j ∈ S_a} α_{aj} s_{q_a}(P(n+j)))`,
with the completion convention at negative arguments. -/
def mixedPhase (P : Polynomial ℚ) {r : ℕ} (q : Fin r → ℕ) (Sz : Finset ℕ) (S : Fin r → Finset ℕ)
    (θ : ℕ → ℝ) (α : Fin r → ℕ → ℝ) (D : Polynomial ℝ) (n : ℕ) : ℂ :=
  eR (D.eval (n : ℝ) + ∑ j ∈ Sz, θ j * (zeckZ (intEval P (n + j)) : ℝ) +
    ∑ a : Fin r, ∑ j ∈ S a, α a j * (ordZ (q a) (intEval P (n + j)) : ℝ))

/-- The weighted sum `∑_{n ∈ I ∩ 𝒫} h(n) f(n)` over the positive integers `n ≤ X` of the cut. -/
def mixedCharSum (P : Polynomial ℚ) {r : ℕ} (q : Fin r → ℕ) (Sz : Finset ℕ) (S : Fin r → Finset ℕ)
    (θ : ℕ → ℝ) (α : Fin r → ℕ → ℝ) (D : Polynomial ℝ) (w : ArithmeticWeight)
    (cut : ProgressionCut) (X : ℝ) : ℂ :=
  ∑ n ∈ cut.indices ⌊X⌋₊, (w.value n : ℂ) * mixedPhase P q Sz S θ α D n

/-- Paper: Theorem `cllt:jointlarge` (Mixed character bounds), eq. `cllt:jointbound`.
"Allow `s ≥ 2`, or `s = 1` with `|S_z| = 1`. There is `c > 0` such that uniformly in the
frequencies, coefficients of `D`, interval `I ⊂ [1, X]`, arithmetic progression `𝒫` and
`h ∈ ℋ`, `|∑_{n ∈ I ∩ 𝒫} h(n) f(n)| ≪ X log⁶(2X) exp(−c D_z² log X)`",
`D_z = max_{j ∈ S_z} ‖θ_j‖`. The maximum is written as a bound for every `j₀ ∈ S_z`
(equivalent). The bases are distinct (`Function.Injective q`); `r = 0` is allowed. The twist
degree is bounded by an arbitrary fixed `d₀`. -/
def MixedJointLargeStatement : Prop :=
  ∀ P : Polynomial ℚ, IntValuedPos P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
  ∀ (r : ℕ) (q : Fin r → ℕ), (∀ a, 2 ≤ q a) → Function.Injective q →
  ∀ (Sz : Finset ℕ) (S : Fin r → Finset ℕ), Sz.Nonempty → (∀ a, (S a).Nonempty) →
  (2 ≤ P.natDegree ∨ Sz.card = 1) → ∀ d₀ : ℕ,
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ X : ℝ, 2 ≤ X → ∀ (w : ArithmeticWeight) (cut : ProgressionCut),
        1 ≤ cut.lower → cut.upper ≤ X →
      ∀ (θ : ℕ → ℝ) (α : Fin r → ℕ → ℝ) (D : Polynomial ℝ), D.natDegree ≤ d₀ →
      ∀ j₀ ∈ Sz,
        ‖mixedCharSum P q Sz S θ α D w cut X‖ ≤
          C * X * Real.log (2 * X) ^ 6 * Real.exp (-(c * distZ (θ j₀) ^ 2 * Real.log X))

/-- Paper: Theorem `cllt:jointlarge`, last sentence. "If `r = 1` and `S_z = S_1 = {0}`, one
can replace `D_z` by `max(D_z, D_q)`", `D_q = ‖(q − 1) α‖`; here for every `s ≥ 1` (the case
`s = 1` is allowed since `|S_z| = 1`). The maximum is written as the two bounds. -/
def MixedJointLargeSingleStatement : Prop :=
  ∀ P : Polynomial ℚ, IntValuedPos P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
  ∀ q : ℕ, 2 ≤ q → ∀ d₀ : ℕ,
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ X : ℝ, 2 ≤ X → ∀ (w : ArithmeticWeight) (cut : ProgressionCut),
        1 ≤ cut.lower → cut.upper ≤ X →
      ∀ (θ α : ℝ) (D : Polynomial ℝ), D.natDegree ≤ d₀ →
        ‖mixedCharSum P (fun _ : Fin 1 => q) {0} (fun _ => {0}) (fun _ => θ) (fun _ _ => α)
            D w cut X‖ ≤
          C * X * Real.log (2 * X) ^ 6 * Real.exp (-(c * distZ θ ^ 2 * Real.log X)) ∧
        ‖mixedCharSum P (fun _ : Fin 1 => q) {0} (fun _ => {0}) (fun _ => θ) (fun _ _ => α)
            D w cut X‖ ≤
          C * X * Real.log (2 * X) ^ 6 *
            Real.exp (-(c * distZ (((q : ℝ) - 1) * α) ^ 2 * Real.log X))

/-- Paper: Theorem `cllt:jointlarge`, both assertions. -/
def MixedCharacterStatement : Prop :=
  MixedJointLargeStatement ∧ MixedJointLargeSingleStatement

open Classical in
/-- The weighted count of `n` in the sample with prescribed residues of
`z(P(n+j)) mod m_z` (`j ∈ S_z`) and of `s_{q_a}(P(n+j)) mod m_a` (`j ∈ S_a`). -/
def mixedWordCount (P : Polynomial ℚ) {r : ℕ} (q : Fin r → ℕ) (Sz : Finset ℕ)
    (S : Fin r → Finset ℕ) (mz : ℕ) (m : Fin r → ℕ) (ρz : ℕ → ZMod mz)
    (ρ : (a : Fin r) → ℕ → ZMod (m a)) (primeStarts : Bool) (X : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (sampleWeight primeStarts).value n *
    if (∀ j ∈ Sz, ((zeckZ (intEval P (n + j)) : ℕ) : ZMod mz) = ρz j) ∧
        (∀ a : Fin r, ∀ j ∈ S a, ((ordZ (q a) (intEval P (n + j)) : ℕ) : ZMod (m a)) = ρ a j)
    then 1 else 0

/-- Paper: Corollary `cllt:jointwords` (Joint words). "Let `s ≥ 2` and choose fixed moduli
`m_z, m_a ≥ 2` with `gcd(m_a, q_a − 1) = 1`. At integer or prime starts impose one arbitrary
residue of `z(P(n+j)) mod m_z` for each `j ∈ S_z` and of `s_{q_a}(P(n+j)) mod m_a` for each
`a, j ∈ S_a`. The count is `B(X) m_z^{-|S_z|} ∏_a m_a^{-|S_a|} + O(X^{1-c'})` for some `c' > 0`.
This also holds for `s = 1` and `r = 1`, `S_z = S_1 = {0}`." -/
def MixedJointWordsStatement : Prop :=
  ∀ P : Polynomial ℚ, IntValuedPos P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
  ∀ (r : ℕ) (q : Fin r → ℕ), (∀ a, 2 ≤ q a) → Function.Injective q →
  ∀ (Sz : Finset ℕ) (S : Fin r → Finset ℕ), Sz.Nonempty → (∀ a, (S a).Nonempty) →
  (2 ≤ P.natDegree ∨ (r = 1 ∧ Sz = {0} ∧ ∀ a, S a = {0})) →
  ∀ (mz : ℕ) (m : Fin r → ℕ), 2 ≤ mz → (∀ a, 2 ≤ m a ∧ Nat.Coprime (m a) (q a - 1)) →
  ∀ primeStarts : Bool, ∃ c' : ℝ, 0 < c' ∧ ∃ C : ℝ, ∀ X : ℝ, 2 ≤ X →
    ∀ (ρz : ℕ → ZMod mz) (ρ : (a : Fin r) → ℕ → ZMod (m a)),
      |mixedWordCount P q Sz S mz m ρz ρ primeStarts X -
        sampleSize primeStarts X * ((mz : ℝ) ^ Sz.card)⁻¹ *
          ∏ a : Fin r, ((m a : ℝ) ^ (S a).card)⁻¹| ≤
        C * X ^ (1 - c')

/-! ## 5. Central frequencies: Lemmas `cllt:sparse` and `cllt:jointminor` -/

/-- Paper: `cllt:jointcentral`. `w = L^{δ₀}`, `δ₀ = η/3`. -/
def mixedW (η L : ℝ) : ℝ := L ^ (η / 3)

/-- Paper: `cllt:jointcentral`. `D₁ = ⌊exp((log L)³)⌋`. -/
def mixedD1 (L : ℝ) : ℕ := ⌊Real.exp (Real.log L ^ 3)⌋₊

/-- Paper: eq. `cllt:jointmodes`. A mode of one retained digit: `zeck h a b` is the mode
`λ = φ^{-h}(a + b/φ)` of the Zeckendorf digit `δ_{h−1}` (height `h log φ`), `ord j c` the mode
`λ = q^{-j} c` of the ordinary digit of weight `q^{j−1}` (height `j log q`). -/
inductive MixedMode where
  | zeck (h : ℕ) (a b : ℤ)
  | ord (j : ℕ) (c : ℤ)
  deriving DecidableEq

namespace MixedMode

/-- The frequency `λ` of a mode. -/
def freq (q : ℕ) : MixedMode → ℝ
  | zeck h a b => (mixedPhi ^ h)⁻¹ * ((a : ℝ) + (b : ℝ) / mixedPhi)
  | ord j c => (c : ℝ) / (q : ℝ) ^ j

/-- The logarithmic height `H = h log φ` or `H = j log q`. -/
def height (q : ℕ) : MixedMode → ℝ
  | zeck h _ _ => (h : ℝ) * Real.log mixedPhi
  | ord j _ => (j : ℝ) * Real.log (q : ℝ)

/-- The retained digit of a mode (system and index); the paper's "height" as a label. -/
def level : MixedMode → Bool × ℕ
  | zeck h _ _ => (false, h)
  | ord j _ => (true, j)

/-- The coefficient range of eq. `cllt:jointmodes`:
`0 < max(|a|, |b|) ≤ D₁` and `1 ≤ |c| ≤ D₁`. -/
def CoeffOK (D₁ : ℕ) : MixedMode → Prop
  | zeck _ a b => 0 < max |a| |b| ∧ max |a| |b| ≤ (D₁ : ℤ)
  | ord _ c => 1 ≤ |c| ∧ |c| ≤ (D₁ : ℤ)

/-- An admissible mode: height in `[w, L − w]` and coefficients as in `cllt:jointmodes`. -/
def Admissible (q : ℕ) (η L : ℝ) (μ : MixedMode) : Prop :=
  mixedW η L ≤ μ.height q ∧ μ.height q ≤ L - mixedW η L ∧ μ.CoeffOK (mixedD1 L)

end MixedMode

open Classical in
/-- The total weight of the ordered lists of `t` modes from `M` (weight `∏ ω(μ_i)`) whose sum
`S` satisfies `0 < |S| < exp(−L + w/2)`. -/
def mixedNearWeight (q : ℕ) (η L : ℝ) (t : ℕ) (M : Finset MixedMode) (ω : MixedMode → ℝ) : ℝ :=
  ∑ l ∈ Fintype.piFinset (fun _ : Fin t => M),
    if 0 < |∑ i, (l i).freq q| ∧ |∑ i, (l i).freq q| < Real.exp (-L + mixedW η L / 2)
    then ∏ i, ω (l i) else 0

/-- Paper: Lemma `cllt:sparse` (Near cancellation). Fix `0 < η < 1/4`. At each height attach
nonnegative weights to its admissible modes, of total mass at most `(log L)^{10}`; `t` modes,
`1 ≤ t ≤ C₀ log L` for any fixed `C₀ > 0`, repeated heights and modes allowed. "The total
weight of all lists with `0 < |S| < exp(−L + w/2)` is at most
`L^{t/2} exp(−c (log L)²/log log L)` for some `c > 0` depending on `η` and the fixed data, for
sufficiently large `X` depending also on `C₀`." Stated for every real `L ≥ L₀` (the lemma
depends on `X` only through `L = s log X`). -/
def MixedSparseStatement : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ η : ℝ, 0 < η → η < 1 / 4 →
    ∃ c : ℝ, 0 < c ∧ ∀ C₀ : ℝ, 0 < C₀ → ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L →
      ∀ t : ℕ, 1 ≤ t → (t : ℝ) ≤ C₀ * Real.log L →
      ∀ (M : Finset MixedMode) (ω : MixedMode → ℝ),
        (∀ μ ∈ M, μ.Admissible q η L) → (∀ μ, 0 ≤ ω μ) →
        (∀ ℓ : Bool × ℕ, ∑ μ ∈ M.filter (fun μ => μ.level = ℓ), ω μ ≤ Real.log L ^ 10) →
        mixedNearWeight q η L t M ω ≤
          L ^ ((t : ℝ) / 2) * Real.exp (-(c * Real.log L ^ 2 / Real.log (Real.log L)))

/-- Paper: Lemma `cllt:jointminor` (Arithmetic modes). With `E_b = {P(n) ≡ b (mod q − 1)}`,
`L = s log X`, `w = L^{η/3}` (`0 < η < 1/4`): "If `e^{-L+w/2} ≤ |α| ≤ e^{-w/2}` then
`|𝔼_X 1_{E_b} e(α P(n))| ≪ exp(−c w)`. This also holds with the indicator omitted." -/
def MixedArithmeticModesStatement : Prop :=
  ∀ P : Polynomial ℚ, IntValuedPos P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
  ∀ q : ℕ, 2 ≤ q → ∀ primeStarts : Bool, ∀ η : ℝ, 0 < η → η < 1 / 4 →
    ∃ c : ℝ, 0 < c ∧ ∃ C X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ (b : ℤ) (α : ℝ),
      Real.exp (-mixedL P.natDegree X + mixedW η (mixedL P.natDegree X) / 2) ≤ |α| →
      |α| ≤ Real.exp (-(mixedW η (mixedL P.natDegree X) / 2)) →
        ‖sampleMean primeStarts X (fun n =>
            if intEval P n ≡ b [ZMOD ((q : ℤ) - 1)] then eR (α * (intEval P n : ℝ)) else 0)‖ ≤
          C * Real.exp (-(c * mixedW η (mixedL P.natDegree X))) ∧
        ‖sampleMean primeStarts X (fun n => eR (α * (intEval P n : ℝ)))‖ ≤
          C * Real.exp (-(c * mixedW η (mixedL P.natDegree X)))

/-! ## 6. Retained digits, the comparison model and Lemma `cllt:jointmom` -/

open Classical in
/-- The retained Zeckendorf heights: `h` with `w ≤ h log φ ≤ L − w` (digit `δ_{h−1}`). -/
def zeckRetained (η L : ℝ) : Finset ℕ :=
  (Finset.range (⌊L / Real.log mixedPhi⌋₊ + 1)).filter fun h =>
    mixedW η L ≤ (h : ℝ) * Real.log mixedPhi ∧ (h : ℝ) * Real.log mixedPhi ≤ L - mixedW η L

open Classical in
/-- The retained ordinary heights: `j` with `w ≤ j log q ≤ L − w` (digit of weight `q^{j−1}`). -/
def ordRetained (q : ℕ) (η L : ℝ) : Finset ℕ :=
  (Finset.range (⌊L / Real.log (q : ℝ)⌋₊ + 1)).filter fun j =>
    mixedW η L ≤ (j : ℝ) * Real.log (q : ℝ) ∧ (j : ℝ) * Real.log (q : ℝ) ≤ L - mixedW η L

/-- Paper: Lemma `cllt:jointmom`. The centred retained sum
`Z = a₁ ∑_{w ≤ h log φ ≤ L−w} (δ_{h−1} − μ_z) + a₂ ∑_{w ≤ j log q ≤ L−w} (d_{j−1} − μ_q)`
for a Zeckendorf digit function `δ` (index ↦ digit) and an ordinary digit function `d`
(position ↦ digit). -/
def mixedZ (q : ℕ) (η L a₁ a₂ : ℝ) (δ d : ℕ → ℕ) : ℝ :=
  a₁ * ∑ h ∈ zeckRetained η L, ((δ (h - 1) : ℝ) - mixedMuZ) +
    a₂ * ∑ j ∈ ordRetained q η L, ((d (j - 1) : ℝ) - mixedMuQ q)

/-- Paper: eq. `cllt:fibonacci-chain`. The transition probabilities of the Haar circle digits:
`P₀₀ = φ^{-1}`, `P₀₁ = φ^{-2}`, `P₁₀ = 1`, `P₁₁ = 0`. -/
def goldenTrans : Bool → Bool → ℝ
  | false, false => mixedPhi⁻¹
  | false, true => (mixedPhi ^ 2)⁻¹
  | true, false => 1
  | true, true => 0

/-- The law of the circle digits at the indices `1, …, H + 1` under Haar measure
(`cllt:fibonacci-chain`, "starting with digit zero at index one"): the word `w` lists the digit
at index `k + 1` in position `k`. -/
def goldenWordProb (H : ℕ) (w : Fin (H + 1) → Bool) : ℝ :=
  (if w 0 = false then 1 else 0) * ∏ k : Fin H, goldenTrans (w k.castSucc) (w k.succ)

/-- The digit at index `i` of a word (zero outside `1 ≤ i ≤ H + 1`). -/
def goldenWordDigit {H : ℕ} (w : Fin (H + 1) → Bool) (i : ℕ) : ℕ :=
  if h : 1 ≤ i ∧ i ≤ H + 1 then (if w ⟨i - 1, by omega⟩ then 1 else 0) else 0

/-- Paper: Section "Comparison of mixed moments". The comparison model `𝔼₀`: Zeckendorf
digits with the Haar circle law (`cllt:fibonacci-chain`) at the indices `1, …, H + 1`, and
independent ordinary digits, uniform on `[q]`, at the positions `0, …, J − 1`, independent of the
circle. Complex version. -/
def mixedModelMeanC (q H J : ℕ) (F : (ℕ → ℕ) → (ℕ → ℕ) → ℂ) : ℂ :=
  ∑ w : Fin (H + 1) → Bool, ∑ d : Fin J → Fin q,
    ((goldenWordProb H w * ((q : ℝ) ^ J)⁻¹ : ℝ) : ℂ) *
      F (goldenWordDigit w) (fun j => if h : j < J then ((d ⟨j, h⟩ : Fin q) : ℕ) else 0)

/-- The comparison model `𝔼₀`, real version. -/
def mixedModelMean (q H J : ℕ) (F : (ℕ → ℕ) → (ℕ → ℕ) → ℝ) : ℝ :=
  ∑ w : Fin (H + 1) → Bool, ∑ d : Fin J → Fin q,
    goldenWordProb H w * ((q : ℝ) ^ J)⁻¹ *
      F (goldenWordDigit w) (fun j => if h : j < J then ((d ⟨j, h⟩ : Fin q) : ℕ) else 0)

/-- The model length on the Zeckendorf side (covers every retained index `h − 1`). -/
def zeckModelLength (L : ℝ) : ℕ := ⌊L / Real.log mixedPhi⌋₊ + 1

/-- The model length on the ordinary side (covers every retained position `j − 1`). -/
def ordModelLength (q : ℕ) (L : ℝ) : ℕ := ⌊L / Real.log (q : ℝ)⌋₊ + 1

/-- Paper: Lemma `cllt:jointmom` (Growing mixed moments). "Let `a₁, a₂ ∈ [−1, 1]` … in either
model. For any fixed `C₀ > 0` and `1 ≤ t ≤ C₀ log L`,
`|𝔼_X 1_{E_b} (Z/√L)^t − R_b(X) 𝔼₀ (Z/√L)^t| ≪ exp(−c (log L)²/log log L)`." The arithmetic
digits are those of the completed value `P(n)` (zero digits at negative inputs). The constant
`c` is chosen before `C₀` (as in `cllt:sparse`, from which it comes); this order is needed for
`a:central-comparison`, where the moment order `⌈C₁ log L⌉` is chosen after `c`. -/
def MixedMomentsStatement : Prop :=
  ∀ P : Polynomial ℚ, IntValuedPos P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
  ∀ q : ℕ, 2 ≤ q → ∀ primeStarts : Bool, ∀ η : ℝ, 0 < η → η < 1 / 4 →
    ∃ c : ℝ, 0 < c ∧ ∀ C₀ : ℝ, 0 < C₀ → ∃ C X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      ∀ (b : ℤ) (a₁ a₂ : ℝ), |a₁| ≤ 1 → |a₂| ≤ 1 →
      ∀ t : ℕ, 1 ≤ t → (t : ℝ) ≤ C₀ * Real.log (mixedL P.natDegree X) →
        |sampleMeanR primeStarts X (fun n =>
            if intEval P n ≡ b [ZMOD ((q : ℤ) - 1)] then
              (mixedZ q η (mixedL P.natDegree X) a₁ a₂ (zeckDigit (intEval P n).toNat)
                  (ordDigit q (intEval P n).toNat) /
                Real.sqrt (mixedL P.natDegree X)) ^ t
            else 0) -
          mixedResidueMass P q primeStarts X b *
            mixedModelMean q (zeckModelLength (mixedL P.natDegree X))
              (ordModelLength q (mixedL P.natDegree X)) (fun δ d =>
                (mixedZ q η (mixedL P.natDegree X) a₁ a₂ δ d /
                  Real.sqrt (mixedL P.natDegree X)) ^ t)| ≤
          C * Real.exp (-(c * Real.log (mixedL P.natDegree X) ^ 2 /
            Real.log (Real.log (mixedL P.natDegree X))))

/-! ## 7. Mixed local inversion: the unnamed steps -/

/-- Paper: Section `cllt:mixed-inversion`, the off-centre hypothesis: "On the fixed
progressions making up `E_b`, Theorem `cllt:jointlarge` gives
`O_{P,q}(L^7 exp(−c' L max(‖θ‖², ‖d_q α‖²)))`." -/
def MixedOffCentreStatement : Prop :=
  ∀ P : Polynomial ℚ, IntValuedPos P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
  ∀ q : ℕ, 2 ≤ q → ∀ primeStarts : Bool,
    ∃ c : ℝ, 0 < c ∧ ∃ C X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ (b : ℤ) (θ α : ℝ),
      ‖sampleMean primeStarts X (fun n =>
          if intEval P n ≡ b [ZMOD ((q : ℤ) - 1)] then
            eR (θ * (zeckZ (intEval P n) : ℝ) + α * (ordZ q (intEval P n) : ℝ))
          else 0)‖ ≤
        C * mixedL P.natDegree X ^ 7 *
          Real.exp (-(c * mixedL P.natDegree X *
            max (distZ θ ^ 2) (distZ (((q : ℝ) - 1) * α) ^ 2)))

/-- Paper: Section `cllt:mixed-inversion`, the bounds for the comparison model:
`𝔼₀|Z|^{2r} ≤ 8 (C L)^r r!` (`r ≥ 1`, uniformly in `|a₁|, |a₂| ≤ 1`), and, for
`|θ|, |α| ≤ T₀ = C_* √(log L / L)`, the model characteristic function of the centred retained
sums is the centred Gaussian factor of eq. `cllt:jointgauss` up to `O(u_* w)`,
`u_* = max(|θ|, |α|)` ("Their product equals the centered Gaussian factor … up to
`O(u_* + L u_*³ + w u_*²) = O(u_* w)` … and restores the lengths `L_z, L_q`"). -/
def MixedModelStatement : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ η : ℝ, 0 < η → η < 1 / 4 → ∀ Cstar : ℝ, 0 < Cstar →
    ∃ C L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L →
      (∀ (a₁ a₂ : ℝ), |a₁| ≤ 1 → |a₂| ≤ 1 → ∀ r : ℕ, 1 ≤ r →
        mixedModelMean q (zeckModelLength L) (ordModelLength q L)
            (fun δ d => |mixedZ q η L a₁ a₂ δ d| ^ (2 * r)) ≤
          8 * (C * L) ^ r * (r.factorial : ℝ)) ∧
      (∀ θ α : ℝ, |θ| ≤ Cstar * Real.sqrt (Real.log L / L) →
        |α| ≤ Cstar * Real.sqrt (Real.log L / L) →
        ‖mixedModelMeanC q (zeckModelLength L) (ordModelLength q L)
            (fun δ d => eR (mixedZ q η L θ α δ d)) -
          (Real.exp (-(2 * Real.pi ^ 2 * (mixedVarZ * (L / Real.log mixedPhi) * θ ^ 2 +
            mixedVarQ q * (L / Real.log (q : ℝ)) * α ^ 2))) : ℂ)‖ ≤
          C * max |θ| |α| * mixedW η L)

/-- Paper: Section `cllt:mixed-inversion`, the moment comparison: Lemma
`a:central-comparison` (directional version) with Lemma `cllt:jointmom` gives "an error
`O(u_* L^{-6})` for the central characteristic function", uniformly for
`|θ|, |α| ≤ T₀ = C_* √(log L/L)`, `u_* = max(|θ|, |α|)`, with the selector `1_{E_b}` and the
multiplier `R_b(X)`. -/
def MixedCentralComparisonStatement : Prop :=
  ∀ P : Polynomial ℚ, IntValuedPos P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
  ∀ q : ℕ, 2 ≤ q → ∀ primeStarts : Bool, ∀ η : ℝ, 0 < η → η < 1 / 4 →
  ∀ Cstar : ℝ, 0 < Cstar →
    ∃ C X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ (b : ℤ) (θ α : ℝ),
      |θ| ≤ Cstar * Real.sqrt (Real.log (mixedL P.natDegree X) / mixedL P.natDegree X) →
      |α| ≤ Cstar * Real.sqrt (Real.log (mixedL P.natDegree X) / mixedL P.natDegree X) →
        ‖sampleMean primeStarts X (fun n =>
            if intEval P n ≡ b [ZMOD ((q : ℤ) - 1)] then
              eR (mixedZ q η (mixedL P.natDegree X) θ α (zeckDigit (intEval P n).toNat)
                (ordDigit q (intEval P n).toNat))
            else 0) -
          (mixedResidueMass P q primeStarts X b : ℂ) *
            mixedModelMeanC q (zeckModelLength (mixedL P.natDegree X))
              (ordModelLength q (mixedL P.natDegree X))
              (fun δ d => eR (mixedZ q η (mixedL P.natDegree X) θ α δ d))‖ ≤
          C * max |θ| |α| * mixedL P.natDegree X ^ (-(6 : ℝ))

/-- Paper: eq. `cllt:jointgauss`, in the strengthened form proved at the end of its proof
("in fact with central error `O(u_* w + L^{-5})`"): uniformly for
`|θ|, |α| ≤ T₀ = C_* √(log L / L)`,
`𝔼_X 1_{E_b} e(θ z(P(n)) + α s_q(P(n))) = R_b(X) e(θ μ_z L_z + α μ_q L_q)
exp(−2π²(v_z L_z θ² + v_q L_q α²)) + O_{C_*}(u_* w + L^{-5})`. -/
def MixedCentralGaussStatement : Prop :=
  ∀ P : Polynomial ℚ, IntValuedPos P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
  ∀ q : ℕ, 2 ≤ q → ∀ primeStarts : Bool, ∀ η : ℝ, 0 < η → η < 1 / 4 →
  ∀ Cstar : ℝ, 0 < Cstar →
    ∃ C X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ (b : ℤ) (θ α : ℝ),
      |θ| ≤ Cstar * Real.sqrt (Real.log (mixedL P.natDegree X) / mixedL P.natDegree X) →
      |α| ≤ Cstar * Real.sqrt (Real.log (mixedL P.natDegree X) / mixedL P.natDegree X) →
        ‖sampleMean primeStarts X (fun n =>
            if intEval P n ≡ b [ZMOD ((q : ℤ) - 1)] then
              eR (θ * (zeckZ (intEval P n) : ℝ) + α * (ordZ q (intEval P n) : ℝ))
            else 0) -
          (mixedResidueMass P q primeStarts X b : ℂ) *
            eR (θ * mixedMuZ * mixedLz P.natDegree X + α * mixedMuQ q * mixedLq q P.natDegree X) *
            (Real.exp (-(2 * Real.pi ^ 2 * (mixedVarZ * mixedLz P.natDegree X * θ ^ 2 +
              mixedVarQ q * mixedLq q P.natDegree X * α ^ 2))) : ℂ)‖ ≤
          C * (max |θ| |α| * mixedW η (mixedL P.natDegree X) +
            mixedL P.natDegree X ^ (-(5 : ℝ)))

/-! ## 8. The mixed weight and its mean (Section `cllt:mixed-translation`) -/

/-- Paper: `cllt:mixed-translation`, `K = 10^8 (s + r + 1)^6 4^s`. -/
def mixedK (r s : ℕ) : ℕ := 10 ^ 8 * (s + r + 1) ^ 6 * 4 ^ s

/-- Paper: `cllt:mixed-translation`, "The mixed weight and its mean". For constrained rows
`R'` with values `R'(y)` and orders `j_{R'}`, the step `d = D' u` (`D' = B₀ D₀`) and
`ρ_{R'} = N^{-100(s+5) j_{R'}}`:
`𝒲(y, u) = ∏_{R'} ∏_{k=1}^{j_{R'}} ρ_{R'}^{-1} K_{ρ_{R'}}(R'(y) d^k)`, `K_ρ(t) = (1 − ‖t‖/ρ)_+`;
`cw = 2` gives `𝒲₂` (doubled radii, with their normalization). -/
def mixedRowWeight {κ : Type} [Fintype κ] (cw N : ℝ) (s : ℕ) (order : κ → ℕ) (value : κ → ℝ)
    (Dst : ℕ) (u : ℤ) : ℝ :=
  ∏ R : κ, ∏ k ∈ Finset.Icc 1 (order R),
    normalizedTent (cw * N ^ (-(100 * ((s : ℝ) + 5) * (order R : ℝ))))
      (((value R * ((Dst : ℝ) * (u : ℝ)) ^ k : ℝ) : UnitAddCircle))

/-- Paper: eq. `cllt:jointweight`. At every `y` satisfying the row condition
(`c:row-independence`: every nonzero integral combination of all rows, constrained `value` and
reserved `resv`, of maximum coefficient at most `N^{K²}` has distance at least `N^{-K⁴}` from
`ℤ`), for `β` rational with denominator dividing `M_b` (`M_b ≤ N^{s+2}`; `β = 0` in case Z)
and integral `|a_i| ≤ N^{4+2r}`:
`𝔼_{u ∈ [U]} 𝒲(y, u) e(u(β + ∑ a_i R_i^*(y))) = 1_{β ∈ ℤ, a = 0} + O(N^{-20K})`,
"The same holds for `𝒲₂`." Here `U ≥ N^{K^{11}}`, `D' = B₀ D₀ ≤ N^{2r+s+3}`, at most
`2(s+1)²` rows of orders in `[1, s]`; the error is at most `N^{-20K}` for large `N`. -/
def MixedWeightMeanStatement : Prop :=
  ∀ (r s : ℕ), 1 ≤ s →
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
    ∀ (κ ρ : Type) [Fintype κ] [Fintype ρ], Fintype.card κ + Fintype.card ρ ≤ 2 * (s + 1) ^ 2 →
    ∀ order : κ → ℕ, (∀ R, 1 ≤ order R ∧ order R ≤ s) →
    ∀ (value : κ → ℝ) (resv : ρ → ℝ),
      RowNonresonance (Sum.elim value resv) (N ^ ((mixedK r s : ℝ) ^ 2))
        (N ^ (-((mixedK r s : ℝ) ^ 4))) →
    ∀ (Dst Mb : ℕ), 1 ≤ Dst → (Dst : ℝ) ≤ N ^ ((2 * r + s + 3 : ℕ) : ℝ) →
      1 ≤ Mb → (Mb : ℝ) ≤ N ^ ((s + 2 : ℕ) : ℝ) →
    ∀ U : ℕ, N ^ ((mixedK r s : ℝ) ^ 11) ≤ U → ∀ cw : ℝ, cw = 1 ∨ cw = 2 →
    ∀ β : ℚ, (β * Mb).den = 1 → ∀ a : ρ → ℤ, (∀ i, |(a i : ℝ)| ≤ N ^ ((4 + 2 * r : ℕ) : ℝ)) →
      ‖intervalMean 1 U (fun u => (mixedRowWeight cw N s order value Dst u : ℂ) *
          eR ((u : ℝ) * ((β : ℝ) + ∑ i, (a i : ℝ) * resv i))) -
        (if β.den = 1 ∧ a = 0 then 1 else 0)‖ ≤ N ^ (-(20 * (mixedK r s : ℝ)))

/-! ## 9. Box bounds (cases Z and Q) and the arithmetic transfer -/

/-- The dyadic Type I and Type II box bounds for the mixed phase at the scale `Z`, with the saving
`Z^{-κ D_*²}` for the defect `D_* = defect θ α` (cf. `PisotNumeration.CNegBoxBounds`): Type I,
`|∑_{y ∈ J} f(m y)| ≤ C_b (Z/m) Z^{-κ D_*²}` for `1 ≤ m ≤ Z^{2b}` and intervals
`J ⊂ [Z/m, 2Z/m)`; Type II, `∑_{M ≤ m₁, m₂ < 2M} |∑_{n ∈ J(m₁,m₂)} f(m₁ n) conj f(m₂ n)|
≤ C_b M² Y Z^{-κ D_*²}` for `M, Y > Z^b/2`, `Z/4 < M Y < 2Z`, with the product cutoffs of
`a:l2-bilinear`. -/
def MixedBoxBounds (P : Polynomial ℚ) {r : ℕ} (q : Fin r → ℕ) (Sz : Finset ℕ)
    (S : Fin r → Finset ℕ) (d₀ : ℕ) (defect : (ℕ → ℝ) → (Fin r → ℕ → ℝ) → ℝ)
    (bexp κ Cb Z₀ : ℝ) : Prop :=
  ∀ Z : ℝ, Z₀ ≤ Z → ∀ (θ : ℕ → ℝ) (α : Fin r → ℕ → ℝ) (D : Polynomial ℝ), D.natDegree ≤ d₀ →
    (∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Z ^ (2 * bexp) → ∀ J : SummationInterval (Z / m),
      ‖∑ y ∈ J.indices, mixedPhase P q Sz S θ α D (m * y)‖ ≤
        Cb * (Z / m) * Z ^ (-(κ * defect θ α ^ 2))) ∧
    (∀ (interval : SummationInterval Z) (M Y : ℕ), 1 ≤ M → 1 ≤ Y →
      Z ^ bexp / 2 < (M : ℝ) → Z ^ bexp / 2 < (Y : ℝ) → Z / 4 < (M : ℝ) * Y →
      (M : ℝ) * Y < 2 * Z →
      ∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M),
        ‖∑ n ∈ (pairCutoffInterval interval Y m₁ m₂).indices,
          mixedPhase P q Sz S θ α D (m₁ * n) * conj (mixedPhase P q Sz S θ α D (m₂ * n))‖ ≤
        Cb * (M : ℝ) ^ 2 * Y * Z ^ (-(κ * defect θ α ^ 2)))

/-- Paper: Sections `cllt:mixed-translation`, `cllt:mixed-tests`, `cllt:jointtree` up to
"Arithmetic transfer": "By (`cllt:jointtrans`) and the bounds above the interval Type I sum is
`O(Y N^{-ρ})` and the sum over Type II pairs of the maximum interval correlation modulus is
`O(M² Y N^{-ρ})`", `ρ = min(1, ε, 7υ, ε κ₀ D_*²)`, `N ≥ X^{b ζ₂/2}`. Case Z (all bases and
positions, `s ≥ 2` or `|S_z| = 1`) with `D_* = ‖θ_{j₀}‖` for every `j₀ ∈ S_z`; case Q
(`r = 1`, `S_z = S_1 = {0}`, every `s ≥ 1`) with `D_* = ‖(q − 1)α‖`. The bounds are stated for
every twist degree bound `d₀` (the transfer uses `d₀ + 1`). -/
def MixedBoxBoundsStatement : Prop :=
  (∀ P : Polynomial ℚ, IntValuedPos P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∀ (r : ℕ) (q : Fin r → ℕ), (∀ a, 2 ≤ q a) → Function.Injective q →
    ∀ (Sz : Finset ℕ) (S : Fin r → Finset ℕ), Sz.Nonempty → (∀ a, (S a).Nonempty) →
    (2 ≤ P.natDegree ∨ Sz.card = 1) → ∀ d₀ : ℕ,
      ∃ bexp κ Cb Z₀ : ℝ, 0 < bexp ∧ bexp ≤ 1 / 8 ∧ 0 < κ ∧
        ∀ j₀ ∈ Sz, MixedBoxBounds P q Sz S d₀ (fun θ _ => distZ (θ j₀)) bexp κ Cb Z₀) ∧
  (∀ P : Polynomial ℚ, IntValuedPos P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∀ q : ℕ, 2 ≤ q → ∀ d₀ : ℕ,
      ∃ bexp κ Cb Z₀ : ℝ, 0 < bexp ∧ bexp ≤ 1 / 8 ∧ 0 < κ ∧
        MixedBoxBounds P (fun _ : Fin 1 => q) {0} (fun _ => {0}) d₀
          (fun _ α => distZ (((q : ℝ) - 1) * α 0 0)) bexp κ Cb Z₀)

/-- Paper: `cllt:jointtree`, paragraph "Arithmetic transfer": `a:l2-bilinear` and
`a:weight-transfer` with `U_ar = X^b`, `E = X^{-b ζ₂ ρ/8}`, dyadic summation, and the finite
Fourier expansion of the progression "using the arbitrary twist with degree bound enlarged to
at least one", turn the box bounds into eq. `cllt:jointbound` for all five weights, intervals
and progressions. Stated for an arbitrary defect `0 ≤ D_* ≤ 1/2` that does not depend on the
twist. -/
def MixedTransferStatement : Prop :=
  ∀ P : Polynomial ℚ, IntValuedPos P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
  ∀ (r : ℕ) (q : Fin r → ℕ), (∀ a, 2 ≤ q a) →
  ∀ (Sz : Finset ℕ) (S : Fin r → Finset ℕ) (d₀ : ℕ)
    (defect : (ℕ → ℝ) → (Fin r → ℕ → ℝ) → ℝ), (∀ θ α, 0 ≤ defect θ α ∧ defect θ α ≤ 1 / 2) →
  ∀ (bexp κ Cb Z₀ : ℝ), 0 < bexp → bexp ≤ 1 / 8 → 0 < κ →
    MixedBoxBounds P q Sz S (d₀ + 1) defect bexp κ Cb Z₀ →
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ X : ℝ, 2 ≤ X → ∀ (w : ArithmeticWeight) (cut : ProgressionCut),
        1 ≤ cut.lower → cut.upper ≤ X →
      ∀ (θ : ℕ → ℝ) (α : Fin r → ℕ → ℝ) (D : Polynomial ℝ), D.natDegree ≤ d₀ →
        ‖mixedCharSum P q Sz S θ α D w cut X‖ ≤
          C * X * Real.log (2 * X) ^ 6 * Real.exp (-(c * defect θ α ^ 2 * Real.log X))

end GelfondSarnak.LocalLaws
