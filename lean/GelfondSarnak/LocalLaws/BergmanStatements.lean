import GelfondSarnak.LocalLaws.BergmanDefs

/-!
# Statements for the complete Bergman digit sum

Paper, Appendix `pisot-laws.tex`: Theorem `cllt:bg` ("the complete Bergman digit sum") with
all four parts and its last paragraph, Lemmas `cllt:bgsync` and
`cllt:bgcompare`, and the unnamed steps of the proof (Sections `cllt:bgtrans`, `cllt:bgmark`,
`cllt:bgtransfer`, `cllt:bgmodel`). The objects are defined in `BergmanDefs.lean`. This file contains
only statements.

## The theorem (`cllt:bg`)

* `BergmanLargeFreqStatement`: part (i), first display (large-frequency bound).
* `BergmanSmallFreqStatement`: part (i), second display, literally (with the multiplicative
  error `1 + O(θ² + L₀|θ|³)`); `BergmanSmallFreqSharpStatement`: the same with the
  multiplicative error zero ("the optional multiplicative error can be taken zero", completion
  of the proof); the sharp form implies the literal one.
* `BergmanResidueStatement`: part (ii); `BergmanLocalLawStatement`: part (iii);
  `BergmanPrimeValuesStatement`: part (iv).
* `BergmanOrbitStatement`: the last paragraph (Möbius/Liouville power bounds for fixed
  cylinders and qualitative orthogonality for aperiodic bounded multiplicative weights, on the
  one-sided orbit closure and the two-sided language system with its continuous factors, for
  `S_φ mod m` and for every finite-state reading of the complete expansion).
* `BergmanConstantsStatement`: `μ_* > 0`, `v_* > 0`.
* `BergmanTheoremStatement`: the conjunction.
* `BergmanExpansionStatement`: the definition of `S_φ` (first paragraph of
  `cllt:bergman-statement`): `bergmanSum n` is the number of ones of the unique finite legal
  golden expansion of `n`.

## Lemmas and unnamed steps

* Section `cllt:bgtrans` ("A finite calculation with two carries"): `BgTransAcceptStatement`,
  `BgTransTrimStatement`, `BgTransUniqueStatement`, `BgEntryBoundStatement`.
* Section `cllt:bgmark`: `BergmanSyncStatement` (Lemma `cllt:bgsync`), `BgShortWordStatement`
  (the table of the four short words).
* Section `cllt:bgtransfer`: `BergmanDyadicStatement` ((cllt:bgdyad)).
* Section `cllt:bgmodel`: `BgPairGraphStatement`, `BgCharPolyStatement`,
  `BgModelChainStatement`, `BgModelMeanVarStatement`, `BgModelRootStatement`,
  `BgModelMomentsStatement` ((cllt:bgmom), (cllt:bgcf)), `BgModelProjectionStatement`,
  `BgSheetRecStatement`, `BgSheetLiftStatement` ((cllt:bgsheet) and the lattice identity of
  "The lifted detection rule").
* Section `cllt:bgcentral`: `BergmanCompareStatement` (Lemma `cllt:bgcompare`).

## Conventions

* Samples: `bgSample false X = {1, …, ⌊X⌋}`, `bgSample true X = {p ≤ X prime}`, normalized by
  their cardinality `B_X = ⌊X⌋` or `π(X)`.
* `P ∈ ℚ[X]` integer valued, `intEval P n = ⌊P(n)⌋ = P(n)`; `S_φ` is zero at negative
  arguments ("At the finitely many negative arguments define the cost to be zero").
* `L₀ = s log_φ X` (`bgL`), `μ_* = 1 − √5/5`, `v_* = 1/2 − 7√5/50` (`bgMu`, `bgVar`): the
  closed forms displayed in Section `cllt:bgmodel`; their origin (the analytic Perron root and
  the Markov mean and variance of the pair chain) is `BgModelRootStatement` and
  `BgModelMeanVarStatement`.
* `≪`-bounds: constants chosen after the fixed data (`P`, `m`, `η`, `ν`, …) and before `X`,
  `θ`, `j`; "for large `X`" is a threshold `X₀` chosen at the same time.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration GelfondSarnak.Targets Real MeasureTheory

/-! ## The definition of `S_φ` -/

/-- A finitely supported legal golden digit function: digits `0, 1`, no two adjacent ones. -/
def BgLegalDigits (e : ℤ → ℕ) : Prop :=
  (∀ i, e i ≤ 1) ∧ (∀ i, e i = 1 → e (i + 1) = 0) ∧ (Function.support e).Finite

/-- Paper: `cllt:bergman-statement`. "For `n ∈ ℤ_{≥0}` denote by `S_φ(n)` the number of ones
in its finite greedy expansion `n = d₀ + ∑_{i≥1}(p_iφ^i + r_iφ^{−i})`. The digit string is
binary and has no adjacent ones. We put `S_φ(0) = 0`. Existence and uniqueness follow [...]":
the greedy digits `bgDigit n` form a finite legal expansion of `n`, `bergmanSum n` is its number
of ones, and every finite legal expansion of `n` is this one. -/
def BergmanExpansionStatement : Prop :=
  ∀ n : ℕ, BgLegalDigits (bgDigit n) ∧
    (∑ᶠ i : ℤ, (bgDigit n i : ℝ) * goldenRatio ^ i) = n ∧
    bergmanSum n = ∑ᶠ i : ℤ, (bgDigit n i : ℤ) ∧
    ∀ e : ℤ → ℕ, BgLegalDigits e → (∑ᶠ i : ℤ, (e i : ℝ) * goldenRatio ^ i) = n → e = bgDigit n

/-! ## Theorem `cllt:bg` -/

/-- Paper: `cllt:bg` (i), first display. For an integer-valued `P` of positive degree with
positive leading coefficient there is `c_P > 0` with, uniformly in `θ ∈ ℝ`,
`|∑_n e(θ S_φ(P(n)))| ≪_P X log⁶(2X) exp(−c_P ‖θ‖² log X)`, the sum over the positive
integers or the primes `n ≤ X`. -/
def BergmanLargeFreqStatement : Prop :=
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∃ c C : ℝ, 0 < c ∧ ∀ X : ℝ, 2 ≤ X → ∀ (primes : Bool) (θ : ℝ),
      ‖bgExpSum P primes X θ‖ ≤
        C * X * Real.log (2 * X) ^ 6 * Real.exp (-(c * distZ θ ^ 2 * Real.log X))

/-- Paper: `cllt:bg` (i), second display, literally: "Uniformly for `|θ| ≤ L₀^{−1/2+η}` with
`0 < 2η < ν < 1/6`, the normalized sum is
`e(θμ_*L₀)(exp(−2π²v_*L₀θ²)(1 + O(θ² + L₀|θ|³)) + O(|θ|L₀^ν))`." -/
def BergmanSmallFreqStatement : Prop :=
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∀ η ν : ℝ, 0 < η → 2 * η < ν → ν < 1 / 6 →
      ∃ C X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ (primes : Bool) (θ : ℝ),
        |θ| ≤ bgL P X ^ (-(1 / 2 : ℝ) + η) →
        ∃ E₁ E₂ : ℂ, ‖E₁‖ ≤ C * (θ ^ 2 + bgL P X * |θ| ^ 3) ∧
          ‖E₂‖ ≤ C * |θ| * bgL P X ^ ν ∧
          bgExpSum P primes X θ / (bgSampleSize primes X : ℂ) =
            eR (θ * bgMu * bgL P X) *
              ((Real.exp (-(2 * Real.pi ^ 2 * bgVar * bgL P X * θ ^ 2)) : ℂ) * (1 + E₁) + E₂)

/-- Paper: `cllt:bg` (i), second display, in the form proved in the completion ("the
optional multiplicative error can be taken zero"):
`|B_X⁻¹∑_n e(θS_φ(P(n))) − e(θμ_*L₀) exp(−2π²v_*L₀θ²)| ≪ |θ| L₀^ν` for
`|θ| ≤ L₀^{−1/2+η}`, `0 < 2η < ν < 1/6`. It implies `BergmanSmallFreqStatement`. -/
def BergmanSmallFreqSharpStatement : Prop :=
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∀ η ν : ℝ, 0 < η → 2 * η < ν → ν < 1 / 6 →
      ∃ C X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ (primes : Bool) (θ : ℝ),
        |θ| ≤ bgL P X ^ (-(1 / 2 : ℝ) + η) →
        ‖bgExpSum P primes X θ / (bgSampleSize primes X : ℂ) -
            eR (θ * bgMu * bgL P X) *
              (Real.exp (-(2 * Real.pi ^ 2 * bgVar * bgL P X * θ ^ 2)) : ℂ)‖ ≤
          C * |θ| * bgL P X ^ ν

/-- Paper: `cllt:bg` (ii). "For every fixed `m ≥ 2` the count in every residue class modulo
`m` is `B_X/m + O_{P,m}(X^{1−c_{P,m}})` with `c_{P,m} > 0`." -/
def BergmanResidueStatement : Prop :=
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∀ m : ℕ, 2 ≤ m → ∃ c C : ℝ, 0 < c ∧ ∀ X : ℝ, 2 ≤ X → ∀ (primes : Bool) (a : ℤ),
      |bgResidueCount P primes X m a - bgSampleSize primes X / m| ≤ C * X ^ (1 - c)

/-- Paper: `cllt:bg` (iii). "Uniformly in integer `j`, the proportion with `S_φ(P(n)) = j`
equals `exp(−(j − μ_*L₀)²/(2v_*L₀))/√(2πv_*L₀) + O_P((log L₀)⁸/L₀)`." -/
def BergmanLocalLawStatement : Prop :=
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∃ C X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ (primes : Bool) (j : ℤ),
      |bgValueCount P primes X j / bgSampleSize primes X - bgGauss (bgL P X) j| ≤
        C * Real.log (bgL P X) ^ 8 / bgL P X

/-- Paper: `cllt:bg` (iv). "Every sufficiently large integer occurs as `S_φ(P(p))` at a prime
`p`." -/
def BergmanPrimeValuesStatement : Prop :=
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∃ J₀ : ℤ, ∀ j : ℤ, J₀ ≤ j → ∃ p : ℕ, p.Prime ∧ bgScore P p = j

/-- Paper: `cllt:bg`, last paragraph. "For nonnegative integer-valued polynomial times, the
whole system of `S_φ mod m` has the fixed-cylinder Dirichlet-GRH power bounds for Möbius and
Liouville, and the qualitative orthogonality for every fixed ordinary aperiodic bounded
multiplicative weight, of Theorem `c:finite-state-orbit`. These conclusions are uniform over all
points of its one-sided and two-sided orbit systems. The same holds for any finite-state reading
of the two finite halves with high zero padding suppressed. The quantitative assertion includes
all intervals, arithmetic progressions and real polynomial twists of fixed maximum degree; the
qualitative assertion for continuous observables is untwisted."

`CXStmtPartTwoConcl a` is the power estimate `CXStmtOrbPower a` (fixed cylinders, `u ∈ {μ, λ}`,
all intervals and progressions, real twists of degree `≤ k`, uniform over the one-sided orbit
closure) and the qualitative clause `CXStmtOrbQual a` (untwisted); `CXStmtTwoSidedConcl a` is the
same on the two-sided language system (and its continuous factors). -/
def BergmanOrbitStatement : Prop :=
  (∀ m : ℕ, 1 ≤ m → CXStmtPartTwoConcl (bgModSeq m) ∧ CXStmtTwoSidedConcl (bgModSeq m)) ∧
    ∀ a : ℕ → ℂ, BgFullReading a → CXStmtPartTwoConcl a ∧ CXStmtTwoSidedConcl a

/-- Paper: `cllt:bg`, "There are constants `μ_* > 0`, `v_* > 0` independent of `P`, defined in
Section `cllt:bgmodel`". -/
def BergmanConstantsStatement : Prop := 0 < bgMu ∧ 0 < bgVar

/-- Paper: Theorem `cllt:bg`, all four parts and the last paragraph. -/
def BergmanTheoremStatement : Prop :=
  BergmanConstantsStatement ∧ BergmanLargeFreqStatement ∧ BergmanSmallFreqStatement ∧
    BergmanSmallFreqSharpStatement ∧ BergmanResidueStatement ∧ BergmanLocalLawStatement ∧
    BergmanPrimeValuesStatement ∧ BergmanOrbitStatement

/-! ## Section `cllt:bgtrans`: a finite calculation with two carries -/

/-- Paper: `cllt:bgtrans`. "Take the input `n = ∑_{i≥2} z_iF_i` with no adjacent ones. Set
`z₁ = 0`. Read triples `(z_i, p_i, r_i)` at indices `H, H−1, …, 1`, `H` even, and finish with
the central digit `d₀`. An extra bounded number of high zeros on the input suffices [`R ≤ j + 6`
for the highest input one `j`]. [...] A valid unpadded input then has exactly one output."

For every `n` and every even `H` with `z_i(n) = 0` for `i > H − 6`: the Bergman expansion of `n`
lives in `[−H, H]`; its digits give an accepting path of the (bounded) transducer on the padded
input `z_H ⋯ z_1`, of cost `S_φ(n)`; and it is the only accepting output. -/
def BgTransAcceptStatement : Prop :=
  ∀ n H : ℕ, Even H → (∀ i : ℕ, H < i + 6 → bgZeck n i = false) →
    (∀ i : ℤ, (H : ℤ) < |i| → bgDigit n i = 0) ∧
    BgAccepts (bgZeckWord n H) (bgPWord n H) (bgRWord n H) (decide (bgDigit n 0 = 1)) ∧
    (bgPathCost (bgPWord n H) (bgRWord n H) (decide (bgDigit n 0 = 1)) : ℤ) = bergmanSum n ∧
    ∀ ps rs d0, BgAccepts (bgZeckWord n H) ps rs d0 →
      ps = bgPWord n H ∧ rs = bgRWord n H ∧ d0 = decide (bgDigit n 0 = 1)

/-- Paper: `cllt:bgtrans`, `cllt:bgsync` (proof). "Trim to states reachable from zero and
admitting a path to a terminal state." "This gives `|R| = 4053`, `|D| = 46` with `69` edges
inside `D`. Number `D` lexicographically from zero." `bgDList` is exactly the trimmed state set
(in lexicographic order, without repetition), the reachable set has 4053 elements, there are 69
edges inside `D`, and every state of an accepting path lies in `D`. -/
def BgTransTrimStatement : Prop :=
  (∀ s : BgState, s ∈ bgDList ↔ BgReachable s ∧ BgCoReachable s) ∧
    bgDList.Nodup ∧ bgDList.length = 46 ∧ bgDEdges.length = 69 ∧
    {s : BgState | BgReachable s}.ncard = 4053 ∧
    ∀ zs ps rs d0, BgAccepts zs ps rs d0 → ∀ k ≤ zs.length,
      ∃ s ∈ bgDList, bgRun bgZero ((bgTriples zs ps rs).take k) = some s

/-- Paper: `cllt:bgtrans`. "Any two fixed states have at most one path with a given input
word." -/
def BgTransUniqueStatement : Prop :=
  ∀ s ∈ bgDList, ∀ s' ∈ bgDList, ∀ (zs : List Bool) (pr pr' : List (Bool × Bool)),
    pr.length = zs.length → pr'.length = zs.length →
    bgRun s (List.zip zs pr) = some s' → bgRun s (List.zip zs pr') = some s' → pr = pr'

/-- Paper: `cllt:bgtrans`. "In particular a fixed entry of a word matrix, weighted by `e(θ)`
to the path cost, has modulus at most one." -/
def BgEntryBoundStatement : Prop :=
  ∀ (θ : ℝ) (s s' : BgState) (zs : List Bool), s ∈ bgDList → ‖bgWordEntry θ s s' zs‖ ≤ 1

/-! ## Section `cllt:bgmark`: a synchronizing word modulo five -/

/-- Paper: Lemma `cllt:bgsync`. "The state at a marked cut on any path is uniquely determined
by its sheet. Between two such cuts every legal input segment compatible with the two marks has
a unique path between marked states, given the initial sheet. The final sheet is the result of
the above recurrence."

Formalized as: (1) the five marked states of the table lie in `D`, are even, have the
indicated sheets and allow a zero edge; (2) on every path in `D` from an even state reading
`0100` and allowing a zero edge next, the state is the marked state of its sheet; (3) in
particular this holds at every marked cut of every accepting path, with the sheet given by the
recurrence `s ↦ 3s − z` from the start; (4) for every initial sheet `σ` and every compatible
legal segment there is exactly one output word leading in `D` from the marked state of `σ` to a
marked state, and the final sheet of every such path is the recurrence value. -/
def BergmanSyncStatement : Prop :=
  (∀ σ : ZMod 5, bgMarked σ ∈ bgDList ∧ bgSheet (bgMarked σ) = σ ∧ (bgMarked σ).t = false ∧
      ∃ p r m, bgDStep (bgMarked σ) false p r = some m) ∧
    (∀ s ∈ bgDList, s.t = false → ∀ (pr : List (Bool × Bool)) (s' : BgState),
      pr.length = 4 → bgDRun s (List.zip [false, true, false, false] pr) = some s' →
      (∃ p r m, bgDStep s' false p r = some m) → s' = bgMarked (bgSheet s')) ∧
    (∀ zs ps rs d0, BgAccepts zs ps rs d0 → ∀ k, BgMarkedCut zs k →
      bgRun bgZero ((bgTriples zs ps rs).take (zs.length - k)) =
        some (bgMarked (bgSheetRec 0 (zs.take (zs.length - k))))) ∧
    ∀ (σ : ZMod 5) (w : List Bool), BgMarkSegment w →
      (∃! pr : List (Bool × Bool), pr.length = w.length ∧
          ∃ σ', bgDRun (bgMarked σ) (List.zip w pr) = some (bgMarked σ')) ∧
        ∀ (pr : List (Bool × Bool)) (σ' : ZMod 5), pr.length = w.length →
          bgDRun (bgMarked σ) (List.zip w pr) = some (bgMarked σ') → σ' = bgSheetRec σ w

/-- Paper: `cllt:bgmark`, the table after Lemma `cllt:bgsync`: for the segments `0w00100`
(`w = 0000, 0101, 0010, 1001`) and every initial sheet, the unique path between marked states
has the displayed final sheet and cost. -/
def BgShortWordStatement : Prop :=
  ∀ row ∈ bgShortTable, ∀ σ : ZMod 5,
    (∃ (pr : List (Bool × Bool)) (σ' : ZMod 5), pr.length = 10 ∧
      bgDRun (bgMarked σ) (List.zip (bgShortSegment row.1) pr) = some (bgMarked σ')) ∧
    ∀ (pr : List (Bool × Bool)) (σ' : ZMod 5), pr.length = 10 →
      bgDRun (bgMarked σ) (List.zip (bgShortSegment row.1) pr) = some (bgMarked σ') →
      σ' = row.2.1.getD σ.val 0 ∧ bgPairWordCost pr = row.2.2.getD σ.val 0

/-! ## Section `cllt:bgtransfer`: from the cube to polynomial samples -/

/-- Paper: `cllt:bgtransfer`, (cllt:bgdyad). A fixed nonempty set `S` of distinct starting
offsets (`S = {0}` when `s = 1`), phases `θ_j S_φ(P(n+j) + b')` with a common translation
`0 ≤ b' ≪ X^s` (the bound `b'/X^s ≤ K` entering the constant), on any interval inside
`[X, 2X)` and for `h ∈ {1, μ, λ, Λ, 1_prime}`:
`|∑_n h(n) e(∑_{j∈S} θ_jS_φ(P(n+j)+b'))| ≪ X log⁶(2X) exp(−c log X max_j ‖θ_j‖²)`. -/
def BergmanDyadicStatement : Prop :=
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∀ S : Finset ℕ, S.Nonempty → (P.natDegree = 1 → S = {0}) → ∀ K : ℝ,
      ∃ c C : ℝ, 0 < c ∧ ∀ X : ℝ, 2 ≤ X → ∀ (w : ArithmeticWeight) (m₁ m₂ : ℕ),
        X ≤ m₁ → (m₂ : ℝ) < 2 * X → ∀ b' : ℕ, (b' : ℝ) ≤ K * X ^ P.natDegree →
        ∀ (θ : ℕ → ℝ), ∀ j₀ ∈ S,
          ‖∑ n ∈ Finset.Icc m₁ m₂, (w.value n : ℂ) *
              eR (∑ j ∈ S, θ j * (bergmanSum (intEval P (n + j) + b') : ℝ))‖ ≤
            C * X * Real.log (2 * X) ^ 6 * Real.exp (-(c * Real.log X * distZ (θ j₀) ^ 2))

/-! ## Section `cllt:bgmodel`: a stationary model with a residue coordinate -/

/-- Paper: `cllt:bgmodel`, "A primitive finite graph" and "Exact finite certificate". The
pair graph on the even states `S = {0,…,19} ∖ {2}` of `D` with one term `t^{p+r+p̃+r̃}` for
each path of length two in `D` with the given endpoints: (1) the vertices are exactly these
states; (2) every listed pair edge is such a path; (3) every such path is listed, without
repetition (46 edges); (4) "The excluded even state 2 has pair transition only to itself, of
weight `t²`"; (5) "All entries of `T(1)^5` are positive and their minimum is one." -/
def BgPairGraphStatement : Prop :=
  (∀ k : Fin 19, bgPairState k ∈ bgDList ∧ (bgPairState k).t = false ∧
      bgPairState k ≠ bgDList.getD 2 bgZero) ∧
    (∀ s ∈ bgDList, s.t = false → s ≠ bgDList.getD 2 bgZero → ∃ k, bgPairState k = s) ∧
    Function.Injective bgPairState ∧
    (∀ e ∈ bgPairEdges, ∃ m ∈ bgDList, bgStep (bgPairState e.u) e.z₁ e.p₁ e.r₁ = some m ∧
      bgStep m e.z₂ e.p₂ e.r₂ = some (bgPairState e.v)) ∧
    (∀ (u v : Fin 19) (z₁ p₁ r₁ z₂ p₂ r₂ : Bool), ∀ m ∈ bgDList,
      bgStep (bgPairState u) z₁ p₁ r₁ = some m → bgStep m z₂ p₂ r₂ = some (bgPairState v) →
      (⟨u, v, z₁, p₁, r₁, z₂, p₂, r₂⟩ : BgPairEdge) ∈ bgPairEdges) ∧
    bgPairEdges.Nodup ∧ bgPairEdges.length = 46 ∧
    (∀ (z₁ p₁ r₁ z₂ p₂ r₂ : Bool) (m s' : BgState),
      bgDStep (bgDList.getD 2 bgZero) z₁ p₁ r₁ = some m → bgDStep m z₂ p₂ r₂ = some s' →
      s' = bgDList.getD 2 bgZero ∧ bgBit p₁ + bgBit r₁ + bgBit p₂ + bgBit r₂ = 2) ∧
    (∀ u v : Fin 19, 0 < (bgPairCount ^ 5) u v) ∧ (∃ u v : Fin 19, (bgPairCount ^ 5) u v = 1)

/-- Paper: `cllt:bgmodel`. "Direct integer polynomial calculation gives [...]
`det(xI − T(t)) = x⁸(x² − t²)⁴ f(x,t)`, `f(x,t) = x³ − (1+t)²x² + 2(t³+t)x − t⁴`." -/
def BgCharPolyStatement : Prop :=
  bgPairMatrix.charpoly =
    Polynomial.X ^ 8 * (Polynomial.X ^ 2 - Polynomial.C (Polynomial.X ^ 2)) ^ 4 * bgCubic

/-- Paper: `cllt:bgmodel`. "For a positive right Perron vector `b` of `T(1)` choose each edge
`u → v` of the pair graph with probability `b_v/(λb_u)` and take the stationary chain": `b` is a
positive right eigenvector of `T(1)` for `λ = φ²`, the edge probabilities have row sums one, and
`π` is a positive stationary probability row. -/
def BgModelChainStatement : Prop :=
  (∀ u, 0 < bgPerron u) ∧
    (∀ u, ((bgPairEdges.filter fun e => e.u = u).map fun e => bgPerron e.v).sum =
      goldenRatio ^ 2 * bgPerron u) ∧
    (∀ u, ((bgPairEdges.filter fun e => e.u = u).map bgEdgeProb).sum = 1) ∧
    (∀ u, 0 < bgStat u) ∧ ∑ u, bgStat u = 1 ∧
    ∀ v, ((bgPairEdges.filter fun e => e.v = v).map fun e => bgStat e.u * bgEdgeProb e).sum =
      bgStat v

/-- Paper: `cllt:bgmodel`. "Apply Lemma `a:markov-moments` directly to the vertex chain with
its pair-edge costs. [...] the mean and variance in that lemma are the computed derivatives
`2μ_*` and `2v_*` per pair": the Markov mean of the pair cost is `2μ_*`, and with a solution
`h` of the Poisson equation `(I − P)h = a − μ1`, `πh = 0`, the variance (a:markov-variance) is
`2v_*`. -/
def BgModelMeanVarStatement : Prop :=
  bgPairMean = 2 * bgMu ∧
    ∃ h : Fin 19 → ℝ, (∀ u, h u - bgPairRowAvg h u = bgPairRowMean u - bgPairMean) ∧
      ∑ u, bgStat u * h u = 0 ∧ bgPairVarWith h = 2 * bgVar

/-- Paper: `cllt:bgmodel`. "Let `λ = φ²` be the Perron eigenvalue. For the analytic root
`λ(z)` through `λ` of `f(x, exp z) = 0`, define `μ_* = ½(log λ)'(0) = 1 − √5/5`,
`v_* = ½(log λ)''(0) = 1/2 − 7√5/50`." A `C²` root branch through `φ²` exists, and every such
branch has these two derivatives. -/
def BgModelRootStatement : Prop :=
  (∃ ε : ℝ, 0 < ε ∧ ∃ Λ : ℝ → ℝ, Λ 0 = goldenRatio ^ 2 ∧
      ContDiffOn ℝ 2 Λ (Set.Ioo (-ε) ε) ∧
      ∀ z ∈ Set.Ioo (-ε) ε, bgCubicR (Λ z) (Real.exp z) = 0) ∧
    ∀ ε : ℝ, 0 < ε → ∀ Λ : ℝ → ℝ, Λ 0 = goldenRatio ^ 2 → ContDiffOn ℝ 2 Λ (Set.Ioo (-ε) ε) →
      (∀ z ∈ Set.Ioo (-ε) ε, bgCubicR (Λ z) (Real.exp z) = 0) →
      deriv (fun z => Real.log (Λ z)) 0 = 2 * bgMu ∧
        deriv (deriv fun z => Real.log (Λ z)) 0 = 2 * bgVar

/-- Paper: `cllt:bgmodel`, (cllt:bgmom) and (cllt:bgcf). For the centred sum `Z_m^*` over `m`
pairs of the stationary chain, `E|Z_m^*|^{2r} ≤ 4(Cm)^r r!` (`m, r ≥ 1`) and
`E e(θZ_m^*) = (1 + O(|θ|)) exp(−4π²v_*mθ² + O(m|θ|³)) + O(|θ|ξ^m)` for small `|θ|`, some
`ξ < 1`. (This is the instance of `markovMoments_of_nonempty` for the pair chain.) -/
def BgModelMomentsStatement : Prop :=
  ∃ C ξ δ K : ℝ, 1 ≤ C ∧ 0 < ξ ∧ ξ < 1 ∧ 0 < δ ∧ 0 ≤ K ∧
    (∀ m r : ℕ, 1 ≤ m → 1 ≤ r →
      bgModelExpect m (fun z => |z| ^ (2 * r)) ≤ 4 * (C * m) ^ r * (r.factorial : ℝ)) ∧
    ∀ (m : ℕ) (θ : ℝ), |θ| ≤ δ → ∃ E₁ E₂ E₃ : ℂ, ‖E₁‖ ≤ K * |θ| ∧ ‖E₂‖ ≤ K * m * |θ| ^ 3 ∧
      ‖E₃‖ ≤ K * |θ| * ξ ^ m ∧
      bgModelExpectC m (fun z => eR (θ * z)) =
        (1 + E₁) * Complex.exp ((-(4 * Real.pi ^ 2 * bgVar * m * θ ^ 2) : ℝ) + E₂) + E₃

/-- Paper: `cllt:bgmodel`, "Projection of the chain": "the digit and sheet process of this
stationary chain has the following law. Use the stationary binary chain in descending order
with `P₀₀ = 1/φ`, `P₀₁ = 1/φ²`, `P₁₀ = 1`, `P₁₁ = 0` and a uniform initial sheet independent of
all digits, updated by `s ↦ 3s − z`." For every preceding digit `x`, sheet `σ` at a pair
boundary and word of `2j` digits, the stationary pair chain gives the cylinder the probability
`Pr_bin(x, w)/5`. -/
def BgModelProjectionStatement : Prop :=
  ∀ (x : Bool) (σ : ZMod 5) (w : List (Bool × Bool)),
    (∑ u : Fin 19, if (bgPairState u).i0 = x ∧ bgSheet (bgPairState u) = σ then
        bgStat u * bgPairPathWeight u w else 0) =
      bgBinProb x (w.flatMap fun zz => [zz.1, zz.2]) / 5

/-- Paper: `cllt:bgmark`. "Reading `z` sends `s` to `3s − z` independently of the other
tracks." -/
def BgSheetRecStatement : Prop :=
  ∀ (s : BgState) (z p r : Bool) (s' : BgState), bgStep s z p r = some s' →
    bgSheet s' = 3 * bgSheet s - ((bgBit z : ℤ) : ZMod 5)

/-- The high lattice vector `∑_{i ≥ h} z_i (F_{i−h}, F_{i−h−1})` of `n` (`F_{−1} = 1`). -/
def bgHighLattice (n h : ℕ) : ℤ × ℤ :=
  ((((Nat.zeckendorf n).filter fun i => h ≤ i).map fun i => Int.fib ((i : ℤ) - h)).sum,
    (((Nat.zeckendorf n).filter fun i => h ≤ i).map fun i => Int.fib ((i : ℤ) - h - 1)).sum)

/-- Paper: `cllt:bgmodel`, "The lifted detection rule", the arithmetic part. "For integer
`n ≥ 0`, subtract from the unreduced `(nφ^{−h}, nφ^{−h−1})` the lattice vector
`∑_{i≥h} z_i(F_{i−h}, F_{i−h−1})`. The first form `F_{h+1}x + F_hy` becomes the lower prefix
`∑_{i<h} z_iF_i` by Fibonacci addition. The second form `y − x/φ` equals
`−∑_{i≥h} z_iψ^{i−h}`. Its value belongs to the required interval in (cllt:fibonacci-polygon)
[...] The two vertical extremes cannot be attained by a finite tail. [...] evaluating the high
word gives exactly (cllt:bgsheet)": the sheet before reading index `h − 1` is
`−(v + 3u) mod 5` for the integer pair `(u, v)`. -/
def BgSheetLiftStatement : Prop :=
  ∀ n h : ℕ, 2 ≤ h →
    let U := (bgHighLattice n h).1
    let V := (bgHighLattice n h).2
    let x : ℝ := n * goldenRatio ^ (-(h : ℤ)) - U
    let y : ℝ := n * goldenRatio ^ (-(h : ℤ) - 1) - V
    ((Nat.fib (h + 1) : ℝ) * x + (Nat.fib h : ℝ) * y =
        ((((Nat.zeckendorf n).filter fun i => i < h).map Nat.fib).sum : ℝ)) ∧
      y - x / goldenRatio =
        -((((Nat.zeckendorf n).filter fun i => h ≤ i).map fun i => goldenConj ^ (i - h)).sum) ∧
      (if bgZeck n (h - 1) then -(1 / goldenRatio) else -goldenRatio) < y - x / goldenRatio ∧
      y - x / goldenRatio < 1 ∧
      ∀ H : ℕ, h ≤ H → (∀ i : ℕ, H < i → bgZeck n i = false) →
        bgSheetRec 0 ((bgZeckWord n H).take (H + 1 - h)) = -(((V + 3 * U : ℤ)) : ZMod 5)

/-! ## Section `cllt:bgcentral`: comparison on the central arc -/

/-- Paper: Lemma `cllt:bgcompare`. With `w = ⌈(log L)^7⌉`, the `m` consecutive pairs
`(i, i−1)` with both indices between `w` and `L − w`, each actual cost read on the padded
accepting path (zero input for negative inputs), and `Z` the sum of these `m` pair costs centred
by `2μ_*m`: "For integers `1 ≤ j ≤ (log L)²`,
`|E_X Z^j − E(Z_m^*)^j| ≪ (CL)^j exp(−c(log L)³)` for constants `c, C > 0` independent of
`j, X`." (The implied constant is absorbed into `C`.) -/
def BergmanCompareStatement : Prop :=
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∃ c C X₀ : ℝ, 0 < c ∧ 0 < C ∧ ∀ X : ℝ, X₀ ≤ X → ∀ (primes : Bool) (j : ℕ), 1 ≤ j →
      (j : ℝ) ≤ Real.log (bgL P X) ^ 2 →
      |bgSampleMoment P primes X j - bgModelMoment (bgCentralPairs (bgL P X)).card j| ≤
        (C * bgL P X) ^ j * Real.exp (-(c * Real.log (bgL P X) ^ 3))

end GelfondSarnak.LocalLaws
