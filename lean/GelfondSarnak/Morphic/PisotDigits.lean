import GelfondSarnak.Morphic.PisotWordTable
import GelfondSarnak.Automata.Algebra

/-!
# Theorem `c:trace-address` in the Pisot case, separated from the machine part of `d:pisot-pair`

Paper, Appendix E, proof of Theorem `d:pisot-pair`: "Theorem c:trace-address gives one
padded high-first machine reading the nonnegative digits of `mv`, for a fixed integer
`m > 0`, whose output is `w(v)`. Its initial state ignores high zero padding."

The genuine greedy `β`-digits of `x ≥ 0` at the places `K, …, 0` (for `x < β^{K+1}`) are the
first `K + 1` digits `⌊β T^j(y)⌋` of `y = x / β^{K+1} ∈ [0, 1)` under the `β`-transformation
`T(t) = βt mod 1` (`greedyDigitsAt`); they lie in `{0, …, ⌊β⌋}`. Requiring the output for
every admissible `K` expresses that the machine ignores additional high zeros.

`TraceAddressPisot` is Theorem `c:trace-address` ("In particular" clause) for a nonintegral
Pisot base; `PisotDigitTable` is `PisotWordTable` for words given by such a machine (the
common-upper-word estimate, Proposition `d:pisot-integer-change` and the approximation `Z`).
`pisotWordTable_of` composes the two.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology ComplexConjugate

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.Automata

/-- The `β`-transformation `t ↦ βt − ⌊βt⌋`. -/
def betaMap (β t : ℝ) : ℝ := β * t - ⌊β * t⌋

/-- The greedy `β`-digits of `x` at the places `K, …, 0`, high first: the first `K + 1` digits
`⌊β T^j(x / β^{K+1})⌋` of `x / β^{K+1}` under the `β`-transformation. For `0 ≤ x < β^{K+1}`
these are the nonnegative digits of the greedy expansion of `x`, padded by high zeros. -/
def greedyDigitsAt (β x : ℝ) (K : ℕ) : List ℕ :=
  (List.range (K + 1)).map fun j => ⌊β * (betaMap β)^[j] (x / β ^ (K + 1))⌋₊

/-- A digit as a letter of the alphabet `{0, …, q}` (genuine greedy digits are `≤ ⌊β⌋`). -/
def digitLetter (q d : ℕ) : Fin (q + 1) := ⟨min d q, Nat.lt_succ_of_le (min_le_right d q)⟩

/-- Statement, proved as `traceAddressPisot_holds` in `Morphic/TraceAddressMorphic.lean`
(Appendix C, Theorem `c:trace-address`, nonintegral Pisot base, "In particular" clause with
the criterion (c:trace-criterion)). If the output-length column `u` of a presentation
satisfies `M^{i₀} f_β(M) u = 0` for a nonintegral Pisot number `β` with minimal polynomial
`f_β`, there are an integer `m ≥ 1` and a finite automaton reading the genuine nonnegative
greedy `β`-digits of `mv`, high first, which returns the `v`-th letter of the morphic word and
ignores additional high zeros. (The paper asks the length relation only on the reachable
letters; here it is asked on all letters, which only weakens the statement.) -/
def TraceAddressPisot : Prop :=
  ∀ (P : MorphicPresentation) (β : ℝ), IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
    ∀ i0 : ℕ, P.LengthRelation (minpoly ℤ β) i0 →
    ∃ m : ℕ, 1 ≤ m ∧ ∃ (S : Type) (_ : Fintype S) (M : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ),
      ∀ v K : ℕ, ((m * v : ℕ) : ℝ) < β ^ (K + 1) →
        P.word v = o (M.run ((greedyDigitsAt β (m * v : ℕ) K).map (digitLetter ⌊β⌋₊))
          M.initial)

/-- Statement, proved as `pisotDigitTable_of` in `Morphic/PisotDigitTableProof.lean`
(Appendix E, proof of Theorem `d:pisot-pair` after its first paragraph, with Appendix C).
`PisotWordTable` for a primitive nonerasing presentation with nonintegral Pisot Perron root
`β` whose word is read by a finite automaton from the greedy `β`-digits of `mv`, high first,
ignoring high zeros: the common-upper-word estimate, Proposition `d:pisot-integer-change`
((d:pisot-cross), (d:pisot-one)) and the piecewise trigonometric approximation `Z` of the
orbit table (Lemmas `c:frame-quotient`, `c:marker-failure`, `c:quotient-lift`,
`c:finite-tail`, `c:ray-tori`, `d:low-boundary`). -/
def PisotDigitTable : Prop :=
  ∀ (P : MorphicPresentation), P.Nonerasing → P.Primitive → ∀ β : ℝ, IsPisot β →
    (∀ n : ℤ, (n : ℝ) ≠ β) → P.PerronRoot β → ∀ i0 : ℕ, P.LengthRelation (minpoly ℤ β) i0 →
    ∀ m : ℕ, 1 ≤ m → ∀ (S : Type) [Fintype S] (M : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ),
    (∀ v K : ℕ, ((m * v : ℕ) : ℝ) < β ^ (K + 1) →
        P.word v = o (M.run ((greedyDigitsAt β (m * v : ℕ) K).map (digitLetter ⌊β⌋₊))
          M.initial)) →
    ∃ p₀ : ℕ, ∀ D : ℕ, 1 ≤ D → ∀ p q : ℕ, p.Prime → q.Prime → p₀ < q → q < p →
    ∀ (H₁ H₂ : ℕ) (Φ : (Fin H₁ → ℂ) → ℂ) (Ψ : (Fin H₂ → ℂ) → ℂ) (B : ℝ), (∀ u, ‖Φ u‖ ≤ B) →
    ∀ δ : ℝ, 0 < δ →
    ∃ (m' : ℕ) (θ : Fin m' → ℝ) (C : ℝ) (J : ℕ), ∀ᶠ N : ℕ in atTop, ∀ b₁ b₂ : ℕ,
      ∃ (V : ℕ → ℂ) (c : ℕ → ℕ) (A : ℕ → Fin m' → ℂ),
        Monotone c ∧ c 0 = 0 ∧ c J = N ∧ (∀ i k, ‖A i k‖ ≤ C) ∧
        (∀ n, ‖V n‖ ≤ B) ∧
        (∀ i < J, ∀ n ∈ Finset.Ico (c i) (c (i + 1)), ‖torusPoly (A i) (rotPt θ n)‖ ≤ B) ∧
        ∑ i ∈ Finset.range J, ∑ n ∈ Finset.Ico (c i) (c (i + 1)),
            ‖V n - torusPoly (A i) (rotPt θ n)‖ ≤ δ * N ∧
        ‖∑ n ∈ Finset.range N, (Φ (fun j => P.word (b₁ + D * p * n + j)) - V n) *
            conj (Ψ (fun j => P.word (b₂ + D * q * n + j)))‖ ≤ δ * N ∧
        ‖∑ i ∈ Finset.range J, ∑ n ∈ Finset.Ico (c i) (c (i + 1)),
            (Φ (fun j => P.word (b₁ + D * p * n + j)) - V n) *
              conj (torusPoly (A i) (rotPt θ n))‖ ≤ δ * N

/-- The machine part of `d:pisot-pair` on the word from Theorem `c:trace-address` (Pisot case)
and the table statement for digit-automatic words. -/
theorem pisotWordTable_of (hT : TraceAddressPisot) (hD : PisotDigitTable) : PisotWordTable := by
  intro P hne hprim β hβ hnint hPR i0 hrel
  obtain ⟨m, hm, S, hS, M, o, hword⟩ := hT P β hβ hnint i0 hrel
  exact hD P hne hprim β hβ hnint hPR i0 hrel m hm S M o hword

/-- Paper, Appendix E, Theorem `d:pisot-pair` from Theorem `c:trace-address` (Pisot case)
and the table statement for digit-automatic words. -/
theorem pisotPair_of_digits (hT : TraceAddressPisot) (hD : PisotDigitTable) : PisotPair :=
  pisotPair_of_wordTable (pisotWordTable_of hT hD)

end

end GelfondSarnak.Morphic
