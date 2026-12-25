import GelfondSarnak.Morphic.IntegralPairReduction
import GelfondSarnak.Automata.LSDOutput
import GelfondSarnak.Automata.IntegerConversion

/-!
# The address conversion in degree one, separated from the machine part of `d:integral-pair`

Paper, proof of Lemma d:integral-pair: "Its exact eventual length ratio gives, by the
address conversion of Theorem c:trace-address in degree one and Lemma b:integer-conversion,
a fixed padded high-first machine for its output word `w`, in a base `K = k^b`."

Theorem c:trace-address (Appendix C, Section `sec:pisot`) allows the integral base `β = k`,
with `m = 1`: if `M^{i₀}(M − k)u = 0` for the output-length column `u` of a prolongable
substitution with unbounded output prefixes, a finite automaton reading the base-`k` digits
of `n` (in either direction, ignoring additional high zeros) returns the `n`-th output
letter. Our presentations are prolongable by construction (`subst_start`), so no power is
needed and `K = k`. This is the Pisot statement `TraceAddressInteger`, stated with the
automata of `Automata/` (least significant digit first, padding invariance at the initial
state as in `output_zero_invariant_of_reachable`).

The remaining machine part, `AutomaticCenteredApproximation`, is the statement of
`IntegralCenteredApproximation` for presentations whose word is given by such an automaton
(proved: `automaticCenteredApproximation_of` from `IntegralCentering`, which follows from
`b:two-slopes` via `integralCentering_of twoSlopesGrid_holds`; it contains
`b:integer-conversion`, `b:two-ends`, `b:aut-progressions` and Appendix E's readout of
cylinders).
`integralCenteredApproximation_of` composes the two.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology ComplexConjugate

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.Automata

/-- Statement, proved (`traceAddressInteger_holds` in `TraceInteger.lean`) (Appendix C,
Theorem c:trace-address, integral case `β = k ≥ 2`, `m = 1`, "In particular" clause). If the
output-length column `u` of a presentation satisfies `M^{i₀}(M − k)u = 0`, then a finite
automaton reading the least significant base-`k` digits of `n` first and ignoring additional
high zeros returns the `n`-th letter of the morphic word. (The paper asks the length relation
only on the reachable letters; here it is asked on all letters, which only weakens the
statement.) -/
def TraceAddressInteger : Prop :=
  ∀ (P : MorphicPresentation) (k : ℕ) (hk : 2 ≤ k) (i0 : ℕ),
    P.LengthRelation (Polynomial.X - Polynomial.C (k : ℤ)) i0 →
    ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (M : Automaton k S) (o : S → ℂ),
      (∀ w : List (Fin k), o (M.run (w ++ [⟨0, by omega⟩]) M.initial) = o (M.run w M.initial)) ∧
      ∀ n : ℕ, P.word n = M.lsdOutput hk o n

/-- Statement, proved (`automaticCenteredApproximation_of` in `CenteredMain.lean`) from the
centred comparison d:integral-centering (`IntegralCentering`, proved as
`integralCentering_of twoSlopesGrid_holds`). The machine part of `d:integral-pair` for an
automatic word: `IntegralCenteredApproximation` for a primitive nonerasing presentation
whose word is the least-significant-digit-first output of a finite automaton in base
`k ≥ 2` with padding invariance. Contains `b:integer-conversion` (linear occurrence bound),
`d:integral-centering` (`b:two-slopes` in cube dimension two, the completion argument of
`b:aut-progressions`), the two-ends approximation (`b:two-ends`), `b:aut-progressions` and
the readout of forward cylinders as bounded rows with the discarded residue classes. -/
def AutomaticCenteredApproximation : Prop :=
  ∀ (P : MorphicPresentation), P.Nonerasing → P.Primitive → ∀ (k : ℕ) (hk : 2 ≤ k)
    (S : Type) [Fintype S] [DecidableEq S] (M : Automaton k S) (o : S → ℂ),
    (∀ w : List (Fin k), o (M.run (w ++ [⟨0, by omega⟩]) M.initial) = o (M.run w M.initial)) →
    (∀ n : ℕ, P.word n = M.lsdOutput hk o n) →
    ∃ p₀ : ℕ, ∀ D : ℕ, 1 ≤ D → ∀ p q : ℕ, p.Prime → q.Prime → p₀ < p → p < q →
    ∀ (F G : C(P.OrbitClosure, ℂ)) (δ : ℝ), 0 < δ →
    ∃ B₁ B₂ : ℕ, 1 ≤ B₂ ∧ ∀ᶠ N : ℕ in atTop, ∀ x y : P.OrbitClosure,
      ∃ (c : ℕ → ℕ) (V' : ℕ → ℂ) (V : ℕ → ℕ → ℂ), Monotone c ∧ c 0 = 0 ∧ c B₁ = N ∧
        (∀ i < B₁, ∀ t < B₂, ∀ m < cellLen (c (i + 1) - c i) B₂ t,
          V' (c i + t + B₂ * m) = V i t) ∧
        ‖∑ n ∈ Finset.range N, F (P.orbitShift^[D * p * n] x) *
            conj (G (P.orbitShift^[D * q * n] y) - V' n)‖ ≤ δ * N ∧
        ∑ i ∈ Finset.range B₁, ∑ t ∈ Finset.range B₂,
          (cellLen (c (i + 1) - c i) B₂ t : ℝ) *
            ‖V i t - cellSum (fun n => G (P.orbitShift^[D * q * n] y)) (c i)
                (c (i + 1) - c i) B₂ t / cellLen (c (i + 1) - c i) B₂ t‖ ^ 2 ≤ δ ^ 2 * N

/-- The machine part of `d:integral-pair` from the address conversion in degree one and the
centred approximation for automatic words. -/
theorem integralCenteredApproximation_of (hT : TraceAddressInteger)
    (hA : AutomaticCenteredApproximation) : IntegralCenteredApproximation := by
  intro P hne hprim k hk i0 hrel
  obtain ⟨S, hS, hdec, M, o, hpad, hword⟩ := hT P k hk i0 hrel
  exact hA P hne hprim k hk S M o hpad hword

/-- Paper, Lemma b:integer-conversion, linear occurrence bound on the orbit closure (as used
in d:integral-pair: "Their sampled segments occur in `w` with separate shifts
`r_x, r_y = O_w(a'N + H)`"): if the morphic word is automatic, every length-`H` factor of a
point of the orbit closure occurs in the word at a position `b ≤ C H`. -/
theorem linear_occurrence (P : MorphicPresentation) {k : ℕ} (hk : 2 ≤ k) {S : Type} [Finite S]
    (M : Automaton k S) (o : S → ℂ)
    (hpad : ∀ w : List (Fin k), o (M.run (w ++ [⟨0, by omega⟩]) M.initial) =
      o (M.run w M.initial))
    (hword : ∀ n : ℕ, P.word n = M.lsdOutput hk o n) :
    ∃ C : ℕ, ∀ (x : P.OrbitClosure) (H : ℕ), 1 ≤ H →
      ∃ b : ℕ, b ≤ C * H ∧ ∀ i < H, x.1 i = P.word (b + i) := by
  obtain ⟨C, hC⟩ := M.small_representatives hk o hpad
  refine ⟨C, fun x H hH => ?_⟩
  obtain ⟨N, -, n, hseg⟩ := P.exists_segment_infix x.1 x.2 H 0
  have hlen : n + H ≤ (P.outWord N).length := by
    have := congrArg List.length hseg
    simp only [seg_length, List.length_take, List.length_drop] at this
    omega
  have hx : ∀ i < H, x.1 i = P.word (n + i) := by
    intro i hi
    have h1 : (((P.outWord N).drop n).take H).getD i 0 = (seg x.1 H).getD i 0 := by
      rw [hseg]
    rw [seg_getD hi] at h1
    rw [← h1, P.word_eq_getD (k := N) (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_take, hi, List.getElem?_drop]
  obtain ⟨b, hb, hbi⟩ := hC H n hH
  refine ⟨b, hb, fun i hi => ?_⟩
  rw [hx i hi, hword, hword, hbi i hi]

end

end GelfondSarnak.Morphic
