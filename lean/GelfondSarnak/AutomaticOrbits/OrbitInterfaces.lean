import GelfondSarnak.AutomaticOrbits.Statements

/-!
# Intermediate statements for Theorem `thm:automatic-orbit` and Corollary `cor:automatic-rate`

Paper, proof of Theorem `thm:automatic-orbit` and Corollary `cor:automatic-rate`
(Appendix `integer-automata.tex`, §`b:orbit-points`).

* `OrbitClassDecompStatement`: "Group dependent bases by Lemma `b:integer-conversion`, leaving
  `t'` independent classes." Each class is one LSD automaton (product of base-changed normal
  forms) in a common base `Q_c`, with a vector output; the classes have pairwise independent bases.
* `OrbitCoreStatement`: the growing-cylinder power saving. For pairwise independent class bases,
  every bounded function `G` of the joint windows of length `H ≤ X^κ` of the class sequences at
  the points `P(n) + b_c` (shifts `0 ≤ b_c ≤ C_b X^s`, which need not agree) has
  `∑_{n ∈ I} u(n) G(…) ≪ X^{1−η}` for `u ∈ {μ, λ}` and intervals `I ⊂ [1, X]`. In the paper this
  is the body of the proof (Lemmas `b:z1-cylinder`, `b:z1-pull`, Proposition `b:z1-comparison`,
  the two-ends approximation and Lemma `a:grh-progression`).
-/

set_option autoImplicit false

namespace GelfondSarnak.AutomaticOrbits

open GelfondSarnak.Automata GelfondSarnak.PisotNumeration GelfondSarnak.Targets

/-- Paper: proof of `thm:automatic-orbit`, first step ("Group dependent bases by Lemma
`b:integer-conversion`, leaving `t'` independent classes"). Every tuple of presentations is
coordinatewise the LSD output of one automaton per class `cls i`, in a base `Q_c`, with pairwise
multiplicatively independent class bases and padding-invariant vector outputs. -/
def OrbitClassDecompStatement : Prop :=
  ∀ (t : ℕ) (pres : Fin t → AutPres),
    ∃ (t' : ℕ) (cls : Fin t → Fin t') (Q : Fin t' → ℕ) (hQ : ∀ c, 2 ≤ Q c),
      MulIndependentBases Q ∧
      ∃ (S : Fin t' → Type) (_ : ∀ c, Fintype (S c)) (_ : ∀ c, DecidableEq (S c))
        (M : ∀ c, Automaton (Q c) (S c)) (o : ∀ c, S c → (Fin t → ℂ)),
        (∀ c s, o c ((M c).step ⟨0, by have := hQ c; omega⟩ s) = o c s) ∧
        ∀ n i, tupleSeq pres n i = (M (cls i)).lsdOutput (hQ (cls i)) (o (cls i)) n i

/-- Paper: proof of `thm:automatic-orbit` / `cor:automatic-rate`, the growing-cylinder power
saving for the classes: uniformly in the shifts `0 ≤ b_c ≤ C_b X^s`, in the window length
`1 ≤ H ≤ X^κ`, in the function `G` of the joint windows with `|G| ≤ 1`, in `u ∈ {μ, λ}` and in
intervals `[m₁, m₂] ⊂ [1, X]`, the sum `∑ u(n) G((A_c(P(n) + b_c + j))_{c, j < H})` is
`O(X^{1−η})`. -/
def OrbitCoreStatement : Prop :=
  ∀ (t t' : ℕ) (Q : Fin t' → ℕ) (hQ : ∀ c, 2 ≤ Q c), MulIndependentBases Q →
    ∀ (S : Fin t' → Type) [∀ c, Fintype (S c)] [∀ c, DecidableEq (S c)]
      (M : ∀ c, Automaton (Q c) (S c)) (o : ∀ c, S c → (Fin t → ℂ)),
      (∀ c s, o c ((M c).step ⟨0, by have := hQ c; omega⟩ s) = o c s) →
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree →
      (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
    ∀ Cb : ℝ, 0 < Cb →
    ∃ κ η K : ℝ, 0 < κ ∧ 0 < η ∧ ∀ X : ℝ, 2 ≤ X → ∀ H : ℕ, 1 ≤ H → (H : ℝ) ≤ X ^ κ →
      ∀ b : Fin t' → ℕ, (∀ c, (b c : ℝ) ≤ Cb * X ^ P.natDegree) →
      ∀ G : (Fin t' → Fin H → Fin t → ℂ) → ℂ, (∀ w, ‖G w‖ ≤ 1) →
      ∀ u : ArithmeticWeight, (u = .moebius ∨ u = .liouville) →
      ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
        ‖∑ n ∈ Finset.Icc m₁ m₂, (u.value n : ℂ) *
            G (fun c j => (M c).lsdOutput (hQ c) (o c) ((intEval P n).toNat + b c + j))‖ ≤
          K * X ^ (1 - η)

end GelfondSarnak.AutomaticOrbits
