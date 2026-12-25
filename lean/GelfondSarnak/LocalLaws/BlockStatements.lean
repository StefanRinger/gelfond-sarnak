import GelfondSarnak.LocalLaws.FibStatements
import GelfondSarnak.LocalLaws.Statements
import GelfondSarnak.PisotNumeration.COstCStatement

/-!
# Zeckendorf block scores: statements

Paper, Appendix `pisot-laws.tex`, Sections `cllt:block-statement` to the completion of the
four assertions:
* definitions: the score `f` (cllt:blockdef) with the actual, unpadded end of the word, the
  isolated scores `S(w)`, the span condition (cllt:blockspan), the Markov model on legal
  `m`-words, `π`, `μ = πF`, the Poisson solution `h` and `v` (cllt:blockvariance);
* `BlockCycleTestStatement`: the effective test by simple directed cycles;
* `BlockSpanExamplesStatement`, `BlockOneDigitStatement`: the examples after (cllt:blockspan) and
  the one-digit constants (sanity checks of the definitions);
* `BlockMarkovStatement`: Section cllt:block-markov (primitivity, unique stationary `π > 0`,
  Poisson solution, identification with `a:markov-moments`, (cllt:blockmart), `v > 0` under
  the span condition, `μ > 0` for nonnegative scores);
* `BlockMomentsStatement`: (cllt:blockmom) and (cllt:blockcf), uniformly in the initial law;
* `BlockCubeStatement`: Lemma `cllt:blockcube`;
* `BlockModesStatement`: Lemma `cllt:blockmodeslemma` (= `cllt:quadratic-modes`);
* `BlockSelectedStatement`: Lemma `cllt:blockselected`;
* `BlockCentralStatement`: Lemma `cllt:blockcentral`;
* `BlockResultStatement`: Theorem `cllt:blockresult`, parts (i)–(iv), on both samples.

Counts, probabilities, `L = s log_φ X` and the Gaussian factor are those
(`plawProb`, `plawCount`, `plawL`, `plawGauss`, weights `mainSamplingWeight`, baseline
`mainBaseline`: `B(X) = ⌊X⌋` or `π(X)`). Means `𝔼_X` and exponential sums run over
`blockSample`, which is literally `bgSample`. The Markov graph is `MarkovGraph`.

This file contains only definitions and statements.

## Deviations from the paper
* `F` is a function on all of `Fin m → ℕ` (only its values on legal binary words matter).
* The span condition "gcd = 1" is stated as "every common divisor of all isolated scores is a
  unit".
* `π` is given by its explicit formula (law of `m` consecutive digits of the stationary digit
  chain); `BlockMarkovStatement` asserts that it is the unique stationary distribution. The
  Poisson solution `h` is chosen by `Classical.epsilon`; `BlockMarkovStatement` asserts its
  existence and uniqueness, so `blockVar` is the paper's `v`.
* (i), second estimate: stated literally with the factors `1 + O(θ² + L|θ|³)` and
  `O(|θ|L^ν)` (the proof gives it with the multiplicative error zero).
* `cllt:blockselected`: the prescribed words need not be legal (otherwise both probabilities
  vanish), and the digits at the finitely many negative inputs are arbitrary.
* `cllt:blockcentral` and `cllt:blockselected` do not assume the span condition (their proofs
  do not use it).
* `cllt:blockmodeslemma`: `w = w(X)` is an arbitrary real function with
  `log log X = o(w)`, `w = o(log X)`; the mean is over the plain polynomial values.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory Filter GelfondSarnak.PisotNumeration GelfondSarnak.Targets
open scoped goldenRatio

/-! ### The score and the span condition -/

/-- The window `(δ_i(y), …, δ_{i+m-1}(y))`. -/
def blockWin (m i y : ℕ) : Fin m → ℕ := fun t => fibDigit (i + t) y

/-- Paper: cllt:blockdef. `f(y) = ∑_{i=2}^{ℓ(y)-m+1} F(δ_i(y), …, δ_{i+m-1}(y))`, an empty
sum being zero (the actual, unpadded end of the word). -/
def blockF (m : ℕ) (F : (Fin m → ℕ) → ℤ) (y : ℕ) : ℤ :=
  ∑ i ∈ Icc 2 (fibTop y + 1 - m), F (blockWin m i y)

/-- The score of an integer input, `f(v)` for `v ≥ 0` and zero at negative inputs. -/
def blockScore (m : ℕ) (F : (Fin m → ℕ) → ℤ) (v : ℤ) : ℤ :=
  if 0 ≤ v then blockF m F v.toNat else 0

/-- `β = F(0^m)`. -/
def blockBeta (m : ℕ) (F : (Fin m → ℕ) → ℤ) : ℤ := F fun _ => 0

/-- The isolated score `S(w)`: the sum of `F - β` over all length-`m` subwords of the finite
legal word `w` put between infinite zero strings. -/
def blockIso (m : ℕ) (F : (Fin m → ℕ) → ℤ) (w : ℤ → ℕ) : ℤ :=
  ∑ᶠ i : ℤ, (F (fun t : Fin m => w (i + t)) - blockBeta m F)

/-- Paper: cllt:blockspan. `gcd{S(w) : w finite and legal} = 1`. -/
def BlockSpan (m : ℕ) (F : (Fin m → ℕ) → ℤ) : Prop :=
  ∀ D : ℤ, (∀ w, FibFinWord w → D ∣ blockIso m F w) → IsUnit D

/-! ### The graph and the Markov model on legal `m`-words -/

/-- A legal binary word of length `m`. -/
def BlockLegalWord {m : ℕ} (u : Fin m → ℕ) : Prop :=
  (∀ t, u t ≤ 1) ∧ ∀ t t' : Fin m, t'.val = t.val + 1 → ¬ (u t = 1 ∧ u t' = 1)

open Classical in
/-- The legal binary words of length `m`. -/
def blockStates (m : ℕ) : Finset (Fin m → ℕ) :=
  ((Finset.univ : Finset (Fin m → Fin 2)).image fun u t => (u t : ℕ)).filter BlockLegalWord

/-- The vertices: legal `m`-words. -/
abbrev BlockState (m : ℕ) := {u : Fin m → ℕ // u ∈ blockStates m}

/-- The first letter of a word (zero if `m = 0`). -/
def blockFirst {m : ℕ} (u : Fin m → ℕ) : ℕ := if h : 0 < m then u ⟨0, h⟩ else 0

/-- The last letter of a word (zero if `m = 0`). -/
def blockLast {m : ℕ} (u : Fin m → ℕ) : ℕ := if h : 0 < m then u ⟨m - 1, by omega⟩ else 0

/-- A legal one-place shift `u → u'`: `u'_t = u_{t+1}`, and the `(m+1)`-word `u u'_{m-1}` is
legal. -/
def BlockEdge {m : ℕ} (u u' : Fin m → ℕ) : Prop :=
  (∀ t t' : Fin m, t'.val = t.val + 1 → u' t = u t') ∧ ¬ (blockLast u = 1 ∧ blockLast u' = 1)

open Classical in
/-- The transition matrix `M` on legal `m`-words: the probability of appending the new digit
is determined by the last old digit (cllt:fibonacci-chain). -/
def blockM (m : ℕ) : Matrix (BlockState m) (BlockState m) ℝ := fun u u' =>
  if BlockEdge u.1 u'.1 then fibTrans (blockLast u.1) (blockLast u'.1) else 0

/-- The stationary law of one digit: `φ²/(φ²+1)` at zero, `1/(φ²+1)` at one. -/
def fibStat (a : ℕ) : ℝ := if a = 0 then φ ^ 2 / (φ ^ 2 + 1) else 1 / (φ ^ 2 + 1)

/-- `π`: the law of `m` consecutive digits of the stationary digit chain. -/
def blockPi (m : ℕ) (u : BlockState m) : ℝ :=
  fibStat (blockFirst u.1) *
    ∏ t : Fin m, (if h : t.val + 1 < m then fibTrans (u.1 t) (u.1 ⟨t.val + 1, h⟩) else 1)

/-- `μ = πF`. -/
def blockMu (m : ℕ) (F : (Fin m → ℕ) → ℤ) : ℝ := ∑ u, blockPi m u * (F u.1 : ℝ)

/-- The Poisson equation `h - Mh = F - μ`, `πh = 0`. -/
def BlockPoissonSol (m : ℕ) (F : (Fin m → ℕ) → ℤ) (h : BlockState m → ℝ) : Prop :=
  (∀ u, h u - (blockM m).mulVec h u = (F u.1 : ℝ) - blockMu m F) ∧ ∑ u, blockPi m u * h u = 0

/-- The solution `h` of the Poisson equation (unique by `BlockMarkovStatement`). -/
def blockPoisson (m : ℕ) (F : (Fin m → ℕ) → ℤ) : BlockState m → ℝ :=
  Classical.epsilon (BlockPoissonSol m F)

/-- Paper: cllt:blockvariance. `v = ∑_{i,j} π_i M_{ij} (h(j) - (Mh)(i))²`. -/
def blockVar (m : ℕ) (F : (Fin m → ℕ) → ℤ) : ℝ :=
  ∑ i, ∑ j, blockPi m i * blockM m i j *
    (blockPoisson m F j - (blockM m).mulVec (blockPoisson m F) i) ^ 2

/-- The edges of the graph of legal `m`-words. -/
abbrev BlockEdgeT (m : ℕ) := {p : BlockState m × BlockState m // BlockEdge p.1.1 p.2.1}

open Classical in
noncomputable instance (m : ℕ) : Fintype (BlockEdgeT m) := Subtype.fintype _

/-- A Markov graph (`MarkovGraph`) is the block graph: vertices legal `m`-words, one edge
per legal shift, edge probability `P(last u, last u')`. -/
def BlockGraphIs {m : ℕ} (G : MarkovGraph (BlockState m) (BlockEdgeT m)) : Prop :=
  ∀ e : BlockEdgeT m, G.src e = e.1.1 ∧ G.tgt e = e.1.2 ∧
    G.prob e = fibTrans (blockLast e.1.1.1) (blockLast e.1.2.1)

/-- The edge reward `F` on the initial vertex of an edge. -/
def blockReward {m : ℕ} (F : (Fin m → ℕ) → ℤ) (G : MarkovGraph (BlockState m) (BlockEdgeT m))
    (e : BlockEdgeT m) : ℝ := (F (G.src e).1 : ℝ)

/-! ### The effective test, examples and the one-digit case -/

/-- A simple directed cycle of the graph of legal `m`-words. -/
def BlockCycle (m : ℕ) (c : List (BlockState m)) : Prop :=
  c ≠ [] ∧ c.Nodup ∧ c.IsChain (fun u u' => BlockEdge u.1 u'.1) ∧
    ∀ u ∈ c.getLast?, ∀ u' ∈ c.head?, BlockEdge u.1 u'.1

/-- The weight of a cycle: the sum of `F - β` on the initial vertices of its edges. -/
def blockCycleWeight (m : ℕ) (F : (Fin m → ℕ) → ℤ) (c : List (BlockState m)) : ℤ :=
  (c.map fun u => F u.1 - blockBeta m F).sum

/-- Paper: cllt:block-statement, the effective test: the graph of legal `m`-words is
strongly connected, and the isolated scores and the weights of the simple directed cycles have
the same common divisors (so one may take the gcd of the simple-cycle weights). -/
def BlockCycleTestStatement : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ F : (Fin m → ℕ) → ℤ,
    (∀ u v : BlockState m, Relation.TransGen (fun a b : BlockState m => BlockEdge a.1 b.1) u v) ∧
    ∀ D : ℤ, (∀ w, FibFinWord w → D ∣ blockIso m F w) ↔
      ∀ c, BlockCycle m c → D ∣ blockCycleWeight m F c

/-- Paper: cllt:block-statement, the examples: the count of `101` satisfies the span
condition, so does the count of ones, and twice the number of ones does not. -/
def BlockSpanExamplesStatement : Prop :=
  BlockSpan 3 (fun u => if u = ![1, 0, 1] then 1 else 0) ∧
  BlockSpan 1 (fun u => (u 0 : ℤ)) ∧ ¬ BlockSpan 1 (fun u => 2 * (u 0 : ℤ))

/-- The one-digit case `F(0) = 0`, `F(1) = 1`: `μ = 1/(φ²+1)`, `v = φ³/(φ²+1)³`. -/
def BlockOneDigitStatement : Prop :=
  blockMu 1 (fun u => (u 0 : ℤ)) = 1 / (φ ^ 2 + 1) ∧
    blockVar 1 (fun u => (u 0 : ℤ)) = φ ^ 3 / (φ ^ 2 + 1) ^ 3

/-! ### Section cllt:block-markov -/

/-- Paper: cllt:block-markov and the definitions before cllt:blockresult. For `m ≥ 1`: `M` is
stochastic and `M^{2m}` is positive; `π` is a stationary probability vector with full support
and the only one; the Poisson equation has a unique solution; the block graph is a primitive
`MarkovGraph` whose `a:markov-moments` data are `π, h, μ, v` with edge reward `F` on the
initial vertex (so its edge increment is `h(j) - (Mh)(i)`); (cllt:blockmart) holds along every
path; `v = π(h² - (Mh)²)`; under the span condition `v > 0`, and `μ > 0` for nonnegative
scores. -/
def BlockMarkovStatement : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ F : (Fin m → ℕ) → ℤ,
    (∀ u, ∑ u', blockM m u u' = 1) ∧ (∀ u u', 0 < (blockM m ^ (2 * m)) u u') ∧
    (∀ u, 0 < blockPi m u) ∧ ∑ u, blockPi m u = 1 ∧
    (∀ u', ∑ u, blockPi m u * blockM m u u' = blockPi m u') ∧
    (∀ p : BlockState m → ℝ, (∀ u, 0 ≤ p u) → ∑ u, p u = 1 →
      (∀ u', ∑ u, p u * blockM m u u' = p u') → p = blockPi m) ∧
    (∃! h, BlockPoissonSol m F h) ∧
    (∃ G : MarkovGraph (BlockState m) (BlockEdgeT m), BlockGraphIs G ∧ G.mat = blockM m ∧
      G.Primitive ∧
      G.IsPoissonData (blockReward F G) (blockPi m) (blockPoisson m F) (blockMu m F)
        (blockVar m F)) ∧
    (∀ (y : ℕ → BlockState m) (t : ℕ),
      ∑ i ∈ range t, ((F (y i).1 : ℝ) - blockMu m F) =
        blockPoisson m F (y 0) - blockPoisson m F (y t) +
          ∑ i ∈ range t, (blockPoisson m F (y (i + 1)) -
            (blockM m).mulVec (blockPoisson m F) (y i))) ∧
    blockVar m F = ∑ u, blockPi m u *
      (blockPoisson m F u ^ 2 - (blockM m).mulVec (blockPoisson m F) u ^ 2) ∧
    (BlockSpan m F → 0 < blockVar m F) ∧
    (BlockSpan m F → (∀ u : BlockState m, 0 ≤ F u.1) → 0 < blockMu m F)

/-- Paper: (cllt:blockmom) and (cllt:blockcf). For the chain of successive `m`-words
(`Z_t^* = ∑_{i ≤ t} (F(Y_i) - μ)` along the first `t` edges), uniformly in the initial law:
`E|Z_t^*|^{2r} ≤ 4(C_h t)^r r!` (`t, r ≥ 1`, `C_h ≥ 1`), and for `|θ|` small
`E e(θ Z_t^*) = (1 + O(|θ|)) exp(-2π² v t θ² + O(t|θ|³)) + O(|θ| λ^t)` with `λ < 1`. -/
def BlockMomentsStatement : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ F : (Fin m → ℕ) → ℤ,
    ∃ G : MarkovGraph (BlockState m) (BlockEdgeT m), BlockGraphIs G ∧
    (∃ Ch : ℝ, 1 ≤ Ch ∧ ∀ ν : BlockState m → ℝ, (∀ i, 0 ≤ ν i) → ∑ i, ν i = 1 →
      ∀ t r : ℕ, 1 ≤ t → 1 ≤ r →
        G.pathExpect ν t (fun w => |markovCentredSum (blockReward F G) (blockMu m F) w| ^ (2 * r))
          ≤ 4 * (Ch * t) ^ r * (r.factorial : ℝ)) ∧
    ∃ θ₀ lam C : ℝ, 0 < θ₀ ∧ 0 ≤ lam ∧ lam < 1 ∧
      ∀ ν : BlockState m → ℝ, (∀ i, 0 ≤ ν i) → ∑ i, ν i = 1 → ∀ t : ℕ, 1 ≤ t →
        ∀ θ : ℝ, |θ| ≤ θ₀ → ∃ E₁ E₂ E₃ : ℂ, ‖E₁‖ ≤ C * |θ| ∧ ‖E₂‖ ≤ C * t * |θ| ^ 3 ∧
          ‖E₃‖ ≤ C * |θ| * lam ^ t ∧
          G.pathExpectC ν t (fun w => eR (θ * markovCentredSum (blockReward F G) (blockMu m F) w))
            = (1 + E₁) *
                Complex.exp (((-(2 * Real.pi ^ 2 * blockVar m F * t * θ ^ 2) : ℝ) : ℂ) + E₂) + E₃

/-! ### Samples -/

/-- The data of Theorem cllt:blockresult: `m ≥ 1`, `F`, and an integer-valued polynomial `P` of
degree `s ≥ 1` with positive leading coefficient. -/
structure BlockData where
  m : ℕ
  m_pos : 1 ≤ m
  F : (Fin m → ℕ) → ℤ
  P : Polynomial ℚ
  P_int : IntegerValued P
  P_deg : 1 ≤ P.natDegree
  P_lead : 0 < P.leadingCoeff

/-- The score `f(P(n))` (zero at the boundedly many negative inputs). -/
def BlockData.score (D : BlockData) (n : ℕ) : ℤ := blockScore D.m D.F (intEval D.P n)

/-- `μ` and `v` of the data. -/
def BlockData.mu (D : BlockData) : ℝ := blockMu D.m D.F

/-- `v` of the data. -/
def BlockData.var (D : BlockData) : ℝ := blockVar D.m D.F

/-- `L = s log_φ X`. -/
def BlockData.L (D : BlockData) (X : ℝ) : ℝ := plawL φ D.P.natDegree X

/-- The sample: the positive integers `n ≤ X` (`primeStarts = false`) or the primes `p ≤ X`
(`true`). This is literally `bgSample` (`BergmanDefs.lean`); its size is `⌊X⌋` or
`π(X)`, i.e. `mainBaseline ⌊X⌋₊ primeStarts`. -/
def blockSample (primeStarts : Bool) (X : ℝ) : Finset ℕ :=
  if primeStarts then (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime else Finset.Icc 1 ⌊X⌋₊

/-- The sample mean `𝔼_X g = B(X)^{-1} ∑_n g(n)` over `blockSample`. -/
def blockMean (primeStarts : Bool) (X : ℝ) (g : ℕ → ℂ) : ℂ :=
  ((blockSample primeStarts X).card : ℂ)⁻¹ * ∑ n ∈ blockSample primeStarts X, g n

/-- The exponential sum `∑_n e(θ f(P(n)))` over the sample. -/
def blockExpSum (D : BlockData) (primeStarts : Bool) (X θ : ℝ) : ℂ :=
  ∑ n ∈ blockSample primeStarts X, eR (θ * D.score n)

/-- `w = ⌈(log L)^5⌉`. -/
def blockW (L : ℝ) : ℕ := ⌈Real.log L ^ 5⌉₊

/-! ### Theorem cllt:blockresult -/

/-- cllt:blockresult (i), first estimate: for some `c > 0` and all real `θ`,
`|∑_n e(θ f(P(n)))| ≪ X log⁴(2X) exp(-c‖θ‖² log X)`, on both samples. -/
def BlockResultIa (D : BlockData) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ (primeStarts : Bool) (X : ℝ), 2 ≤ X → ∀ θ : ℝ,
    ‖blockExpSum D primeStarts X θ‖ ≤
      C * X * Real.log (2 * X) ^ 4 * Real.exp (-(c * distZ θ ^ 2 * Real.log X))

/-- cllt:blockresult (i), second estimate: for fixed `0 < ν < 1/6`, `0 < η < ν/2`, uniformly on
`|θ| ≤ L^{η-1/2}`, `B(X)^{-1} ∑_n e(θ f(P(n))) =
e(θμL)(exp(-2π²vθ²L)(1 + O(θ² + L|θ|³)) + O(|θ|L^ν))`. -/
def BlockResultIb (D : BlockData) : Prop :=
  ∀ ν η : ℝ, 0 < ν → ν < 1 / 6 → 0 < η → η < ν / 2 →
    ∃ C X₀ : ℝ, ∀ (primeStarts : Bool) (X : ℝ), X₀ ≤ X → ∀ θ : ℝ,
      |θ| ≤ D.L X ^ (η - 1 / 2) →
      ∃ E₁ E₂ : ℂ, ‖E₁‖ ≤ C * (θ ^ 2 + D.L X * |θ| ^ 3) ∧ ‖E₂‖ ≤ C * |θ| * D.L X ^ ν ∧
        blockMean primeStarts X (fun n => eR (θ * D.score n)) =
          eR (θ * D.mu * D.L X) *
            ((Real.exp (-(2 * Real.pi ^ 2 * D.var * θ ^ 2 * D.L X)) : ℂ) * (1 + E₁) + E₂)

/-- cllt:blockresult (ii): for each fixed `q ≥ 2` and every `a mod q` the count with
`f(P(n)) ≡ a mod q` is `B(X)/q + O_q(X^{1-c_q})`. -/
def BlockResultII (D : BlockData) : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∃ cq : ℝ, 0 < cq ∧ ∃ C : ℝ, ∀ (primeStarts : Bool) (X : ℝ), 2 ≤ X →
    ∀ a : ℤ,
      |plawCount primeStarts X (fun n => D.score n ≡ a [ZMOD (q : ℤ)]) -
          (mainBaseline ⌊X⌋₊ primeStarts : ℝ) / q| ≤ C * X ^ (1 - cq)

/-- cllt:blockresult (iii): uniformly for all integers `k`,
`#{n : f(P(n)) = k}/B(X) = exp(-(k-μL)²/(2vL))/√(2πvL) + O((log L)^6/L)`. -/
def BlockResultIII (D : BlockData) : Prop :=
  ∃ C X₀ : ℝ, ∀ (primeStarts : Bool) (X : ℝ), X₀ ≤ X → ∀ k : ℤ,
    |plawProb primeStarts X (fun n => D.score n = k) - plawGauss D.mu D.var (D.L X) k| ≤
      C * Real.log (D.L X) ^ 6 / D.L X

/-- cllt:blockresult (iv): if `μ > 0`, every sufficiently large integer is a value `f(P(p))` at
a prime `p`. -/
def BlockResultIV (D : BlockData) : Prop :=
  0 < D.mu → ∃ k₀ : ℤ, ∀ k : ℤ, k₀ ≤ k → ∃ p : ℕ, p.Prime ∧ D.score p = k

/-- Paper: cllt:blockresult (Theorem "Block scores"). Under (cllt:blockspan), for integer-
valued `P` of degree `s ≥ 1` with positive leading coefficient, on the integer and prime
samples, the assertions (i)–(iv) hold with `μ = πF` and `v` of (cllt:blockvariance) (`v > 0` is
part of `BlockMarkovStatement`; "in particular for nonnegative scores `μ > 0`" as well). -/
def BlockResultStatement : Prop :=
  ∀ D : BlockData, BlockSpan D.m D.F →
    BlockResultIa D ∧ BlockResultIb D ∧ BlockResultII D ∧ BlockResultIII D ∧ BlockResultIV D

/-! ### Lemma cllt:blockcube -/

/-- `F_∘(w)`: the sum of `F` on the complete length-`m` windows of the circle word on `[2, W)`. -/
def blockFcirc (m : ℕ) (F : (Fin m → ℕ) → ℤ) (W : ℕ) (x : ℝ) : ℤ :=
  ∑ i ∈ Icc 2 (W - m), F (fun t => fibCircDigit (i + t) x)

/-- `H_j(x) = e(θ_j F_∘(w(x))) b_j(w(x))`, `b_j` a function of the first and last `m` letters of
`w(x) = (δ_i(x))_{2 ≤ i < W}`. -/
def blockCubeH (m : ℕ) (F : (Fin m → ℕ) → ℤ) (W : ℕ) (θ : ℝ)
    (b : (Fin m → ℕ) → (Fin m → ℕ) → ℂ) (x : ℝ) : ℂ :=
  eR (θ * blockFcirc m F W x) *
    b (fun t => fibCircDigit (2 + t) x) (fun t => fibCircDigit (W - m + t) x)

/-- `B_c(x) = ∏_j H_j(x + c_j)`. -/
def blockCubeB (m : ℕ) (F : (Fin m → ℕ) → ℤ) (W : ℕ) {r : ℕ} (θ : Fin r → ℝ)
    (b : Fin r → (Fin m → ℕ) → (Fin m → ℕ) → ℂ) (c : Fin r → ℝ) (x : ℝ) : ℂ :=
  ∏ j, blockCubeH m F W (θ j) (b j) (x + c j)

/-- `𝒜(c) = ∫_{𝕋^{d-1}} |∫_𝕋 ∏_{ω ∈ {0,1}^{d-1}} 𝒞^{|ω|} B_c(x + ω·z) dx| dz`, `J = d - 1`. -/
def blockCubeA (m : ℕ) (F : (Fin m → ℕ) → ℤ) (W : ℕ) {r : ℕ} (θ : Fin r → ℝ)
    (b : Fin r → (Fin m → ℕ) → (Fin m → ℕ) → ℂ) (c : Fin r → ℝ) (J : ℕ) : ℝ :=
  ∫ z in fibCube J, ‖∫ x in Set.Ico (0 : ℝ) 1, ∏ ω : Fin J → Bool,
    ccubeConj (ccubeWeight ω) (blockCubeB m F W θ b c (x + ∑ l, if ω l then z l else 0))‖

/-- Paper: cllt:blockcube. Under (cllt:blockspan), for cube dimension `d = J + 1 ≥ 2` and
`r ≥ 1` streams there is `κ > 0`, independent of the frequencies, the end functions `b_j` and
the offset law, such that for every measure of bounded mass on offsets `c_0 = 0, c_1, …` with
individual arc bounds `O(|I| + Q^{-3})`, `Q = φ^W`: `𝔼 𝒜(c) ≪ Q^{-κ‖θ_0‖²}`. -/
def BlockCubeStatement : Prop :=
  ∀ (m : ℕ) (F : (Fin m → ℕ) → ℤ), 1 ≤ m → BlockSpan m F →
    ∀ (J r : ℕ) (hr : 1 ≤ r), 1 ≤ J → ∃ κ : ℝ, 0 < κ ∧ ∀ M C₁ : ℝ, ∃ C : ℝ,
      ∀ (W : ℕ) (θ : Fin r → ℝ) (b : Fin r → (Fin m → ℕ) → (Fin m → ℕ) → ℂ),
        (∀ j u u', ‖b j u u'‖ ≤ 1) →
        ∀ μ : Measure (Fin r → ℝ), COst.CubeOffsetLaw r (φ ^ W) M C₁ μ →
          ∫ c, blockCubeA m F W θ b c J ∂μ ≤
            C * (φ ^ W) ^ (-(κ * distZ (θ ⟨0, hr⟩) ^ 2))

/-! ### Lemmas cllt:blockmodeslemma, cllt:blockselected, cllt:blockcentral -/

/-- Paper: cllt:blockmodeslemma (= cllt:quadratic-modes). Fix `D_0 ≥ 1`; let
`log log X = o(w)`, `w = o(log X)`. For `ω = (a + bφ)/D_0`, uniformly in integers `a, b` with
`1 ≤ |b| ≤ X^s φ^{-w/2}`, both samples satisfy `|𝔼_X e(ωP(n))| ≪ exp(-cw)` for a fixed
`c = c(P, D_0) > 0`. -/
def BlockModesStatement : Prop :=
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∀ D₀ : ℕ, 1 ≤ D₀ → ∃ c : ℝ, 0 < c ∧ ∀ w : ℝ → ℝ,
      (fun X => Real.log (Real.log X)) =o[atTop] w → w =o[atTop] Real.log →
      ∃ C X₀ : ℝ, ∀ (primeStarts : Bool) (X : ℝ), X₀ ≤ X → ∀ a b : ℤ, 1 ≤ |b| →
        (|b| : ℝ) ≤ X ^ P.natDegree * φ ^ (-(w X / 2)) →
        ‖blockMean primeStarts X (fun n => eR ((a + b * φ) / D₀ * (intEval P n : ℝ)))‖ ≤
          C * Real.exp (-(c * w X))

/-- The digit `δ_i(P(n))` of the input, with an arbitrary assignment `neg` at negative inputs. -/
def blockInputDigit (P : Polynomial ℚ) (neg : ℕ → ℕ → ℕ) (n i : ℕ) : ℕ :=
  if 0 ≤ intEval P n then fibDigit i (intEval P n).toNat else neg n i

/-- Paper: cllt:blockselected. For `i_1, …, i_t ∈ J = [w, L - w]`, `1 ≤ t ≤ (log L)²`
(repetitions and overlaps allowed), `w = ⌈(log L)^5⌉`, the probability that the digits of `P(n)`
at each `[i_j, i_j + m)` equal prescribed words differs from the probability in the Haar circle
chain `𝔼_0` by `O(exp(-c(log L)³))`; any digits may be assigned at negative inputs. -/
def BlockSelectedStatement : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree →
    0 < P.leadingCoeff → ∃ c : ℝ, 0 < c ∧ ∃ C X₀ : ℝ,
      ∀ (primeStarts : Bool) (X : ℝ), X₀ ≤ X →
      ∀ t : ℕ, 1 ≤ t → (t : ℝ) ≤ Real.log (plawL φ P.natDegree X) ^ 2 →
      ∀ i : Fin t → ℕ, (∀ j, blockW (plawL φ P.natDegree X) ≤ i j ∧
          (i j : ℝ) ≤ plawL φ P.natDegree X - blockW (plawL φ P.natDegree X)) →
      ∀ (u : Fin t → Fin m → ℕ) (neg : ℕ → ℕ → ℕ),
        |plawProb primeStarts X
              (fun n => ∀ j (s : Fin m), blockInputDigit P neg n (i j + s) = u j s) -
            (volume {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧
              ∀ j (s : Fin m), fibCircDigit (i j + s) x = u j s}).toReal| ≤
          C * Real.exp (-(c * Real.log (plawL φ P.natDegree X) ^ 3))

/-- Paper: cllt:blockcentral. For any fixed `A_0 > 0`, uniformly for
`|θ| ≤ A_0 √(log L / L)`, `𝔼_X e(θ f(P(n))) = e(θμL) exp(-2π² v L θ²) + O_{A_0}(|θ| w)`,
`w = ⌈(log L)^5⌉`, on both samples. -/
def BlockCentralStatement : Prop :=
  ∀ D : BlockData, ∀ A₀ : ℝ, 0 < A₀ → ∃ C X₀ : ℝ, ∀ (primeStarts : Bool) (X : ℝ), X₀ ≤ X →
    ∀ θ : ℝ, |θ| ≤ A₀ * Real.sqrt (Real.log (D.L X) / D.L X) →
      ‖blockMean primeStarts X (fun n => eR (θ * D.score n)) -
          eR (θ * D.mu * D.L X) * (Real.exp (-(2 * Real.pi ^ 2 * D.var * D.L X * θ ^ 2)) : ℂ)‖
        ≤ C * |θ| * blockW (D.L X)

end GelfondSarnak.LocalLaws
