import GelfondSarnak.AutomaticOrbits.OrbitInterfaces

/-!
# Intermediate statements for Theorem `b:aperiodic-orbit` and `b:z1-one-a`

Paper: Theorem `b:aperiodic-orbit` and its proof ("Passing to the system",
`appendices/integer-fixed.tex`), Theorem `b:z1-one-a` (`appendices/integer-automata.tex`,
§`b:z1-scalar`).

Automatic tuples (`b:aperiodic-orbit` (a)):

* `AperCoreStatement`: the cylinder claim for the independent classes ("first consider one
  length-`H` cylinder on the automatic tuple"), at fixed `H`, uniformly in the class shifts
  `0 ≤ b_c ≤ C_b X^s` and in intervals, for a fixed aperiodic multiplicative `u`.
* `AperProductStatement`: the same for one product `∏_a A_a(P(n) + b_a)` of fixed automatic
  outputs in pairwise independent bases ("The cylinder is a finite linear combination of products
  of one fixed automatic output per class").
* `AperBalancedStatement`: the terms of the telescoping with one centred factor `C_{A_*}`
  (`fdProduct`), against any bounded multiplicative `u` ("This step works for every bounded
  multiplicative function"): Proposition `b:fixed-dilation-correlation` at `θ = 0` and Lemma
  `a:katai`.
* `AperStructuredStatement`: the product of orbit means `∏_a V_{A_a}(P(n) + b_a)` ("apply the
  two-ends approximation … Each contributes `o_l(X)` by aperiodicity").

Strongly `q`-multiplicative sequences (`b:aperiodic-orbit` (b), `b:z1-one-a`):

* `smObs obs y`: a polynomial `obs` in the coordinates `y_0, …, y_{h−1}` and their conjugates.
* `StrongMulMonomialRateStatement`: `b:z1-one-a`, one monomial, power saving for `μ, λ`.
* `StrongMulMonomialAperStatement`: proof of `b:aperiodic-orbit` (b), one monomial, `o(X)` for a
  fixed aperiodic multiplicative `u` ("repeat the monomial reduction of Theorem `b:z1-one-a`").
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open GelfondSarnak.Automata GelfondSarnak.PisotNumeration GelfondSarnak.Targets
open scoped ComplexConjugate

/-- Paper: proof of `b:aperiodic-orbit` ("first consider one length-`H` cylinder on the
automatic tuple. Group dependent bases and choose a realizing shift `b_a ≪_{P,H} X^s` per class"):
for pairwise independent class bases, a fixed window length `H` and a fixed function `G` of the
joint windows with `|G| ≤ 1`, a fixed aperiodic multiplicative `u` and a nonconstant `P`, the sums
`∑_{n ∈ [m₁, m₂]} u(n) G((A_c(P(n) + b_c + j))_{c, j < H})` are `o(X)`, uniformly in the shifts
`0 ≤ b_c ≤ C_b X^s` and in `1 ≤ m₁`, `m₂ ≤ X`. -/
def AperCoreStatement : Prop :=
  ∀ (t t' : ℕ) (Q : Fin t' → ℕ) (hQ : ∀ c, 2 ≤ Q c), MulIndependentBases Q →
    ∀ (S : Fin t' → Type) [∀ c, Fintype (S c)] [∀ c, DecidableEq (S c)]
      (M : ∀ c, Automaton (Q c) (S c)) (o : ∀ c, S c → (Fin t → ℂ)),
      (∀ c s, o c ((M c).step ⟨0, by have := hQ c; omega⟩ s) = o c s) →
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree →
      (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
    ∀ u : ℕ → ℂ, Morphic.CoprimeMultiplicative u → Morphic.ProgressionAperiodic u →
    ∀ (H : ℕ) (G : (Fin t' → Fin H → Fin t → ℂ) → ℂ), (∀ w, ‖G w‖ ≤ 1) →
    ∀ Cb : ℝ, 0 < Cb → ∀ ε : ℝ, 0 < ε →
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      ∀ b : Fin t' → ℕ, (∀ c, (b c : ℝ) ≤ Cb * X ^ P.natDegree) →
      ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
        ‖∑ n ∈ Finset.Icc m₁ m₂, u n *
            G (fun c j => (M c).lsdOutput (hQ c) (o c) ((intEval P n).toNat + b c + j))‖ ≤ ε * X

/-- Paper: proof of `b:aperiodic-orbit` ("The cylinder is a finite linear combination of
products of one fixed automatic output per class"): one product `∏_a A_a(P(n) + b_a)` of fixed
LSD automatic outputs (modulus `≤ 1`, invariant under high zero padding) in pairwise independent
bases, against a fixed aperiodic multiplicative `u`: `o(X)` uniformly in the shifts
`0 ≤ b_a ≤ C_b X^s` and in intervals. -/
def AperProductStatement : Prop :=
  ∀ (t : ℕ) (q : Fin t → ℕ) (hq : ∀ a, 2 ≤ q a), MulIndependentBases q →
    ∀ (S : Fin t → Type) [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)]
      (M : ∀ a, Automaton (q a) (S a)) (o : ∀ a, S a → ℂ), (∀ a s, ‖o a s‖ ≤ 1) →
      (∀ a s, o a ((M a).step ⟨0, by have := hq a; omega⟩ s) = o a s) →
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree →
      (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
    ∀ u : ℕ → ℂ, Morphic.CoprimeMultiplicative u → Morphic.ProgressionAperiodic u →
    ∀ Cb : ℝ, 0 < Cb → ∀ ε : ℝ, 0 < ε →
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      ∀ b : Fin t → ℕ, (∀ a, (b a : ℝ) ≤ Cb * X ^ P.natDegree) →
      ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
        ‖∑ n ∈ Finset.Icc m₁ m₂, u n *
            ∏ a, (M a).lsdOutput (hq a) (o a) ((intEval P n).toNat + b a)‖ ≤ ε * X

/-- Paper: proof of `b:aperiodic-orbit` ("Every term with one `C_{A_*}` and other ordinary
automatic outputs is of the form of Proposition `b:fixed-dilation-correlation`. Multiply this term
by `1_I` … Thus by Proposition `b:fixed-dilation-correlation` at `θ = 0`, the sum of this term
against `u` is `o(X)` uniformly in the shifts, interval and orbit point. This step works for every
bounded multiplicative function."). -/
def AperBalancedStatement : Prop :=
  ∀ (t : ℕ) (q : Fin t → ℕ) (hq : ∀ a, 2 ≤ q a), MulIndependentBases q →
    ∀ (S : Fin t → Type) [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)]
      (M : ∀ a, Automaton (q a) (S a)) (F : ∀ a, ResetFrame (M a)) (sel : Fin t)
      (structured : Fin t → Bool) (o : ∀ a, S a → ℂ), (∀ a s, ‖o a s‖ ≤ 1) →
      (∀ a s, o a ((M a).step ⟨0, by have := hq a; omega⟩ s) = o a s) →
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∀ u : ℕ → ℂ, Morphic.CoprimeMultiplicative u → Morphic.BoundedSeq u →
    ∀ B₀ : ℝ, 0 < B₀ → ∀ ε : ℝ, 0 < ε →
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      ∀ b : Fin t → ℤ, (∀ a, |((b a : ℤ) : ℝ)| ≤ X ^ B₀) →
      ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
        ‖∑ n ∈ Finset.Icc m₁ m₂, u n * fdProduct hq F sel structured o P b n‖ ≤ ε * X

/-- Paper: proof of `b:aperiodic-orbit` ("For the product of orbit means apply the two-ends
approximation from §`b:two-ends` with fixed `l` in all bases. … Each contributes `o_l(X)` by
aperiodicity … Taking `X` to infinity first, then `l` to infinity"): the product of the structured
outputs `∏_a V_{A_a}(P(n) + b_a)` against a fixed aperiodic multiplicative `u` is `o(X)`,
uniformly in the shifts `0 ≤ b_a ≤ C_b X^s` and in intervals. No independence of the bases is
needed. -/
def AperStructuredStatement : Prop :=
  ∀ (t : ℕ) (q : Fin t → ℕ) (hq : ∀ a, 2 ≤ q a)
    (S : Fin t → Type) [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)]
    (M : ∀ a, Automaton (q a) (S a)) (F : ∀ a, ResetFrame (M a)) (o : ∀ a, S a → ℂ),
    (∀ a s, ‖o a s‖ ≤ 1) → (∀ a s, o a ((M a).step ⟨0, by have := hq a; omega⟩ s) = o a s) →
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
      (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
    ∀ u : ℕ → ℂ, Morphic.CoprimeMultiplicative u → Morphic.ProgressionAperiodic u →
    ∀ Cb : ℝ, 0 < Cb → ∀ ε : ℝ, 0 < ε →
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      ∀ b : Fin t → ℕ, (∀ a, (b a : ℝ) ≤ Cb * X ^ P.natDegree) →
      ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
        ‖∑ n ∈ Finset.Icc m₁ m₂, u n *
            ∏ a, autStructuredMean (F a) (hq a) (o a) ((intEval P n).toNat + b a)‖ ≤ ε * X

/-! ## Strongly `q`-multiplicative sequences -/

/-- A polynomial `obs` in the coordinates `y_0, …, y_{h−1}` and their complex conjugates,
evaluated at `y` (the observables of `b:z1-one-a`). -/
def smObs {h : ℕ} (obs : MvPolynomial (Fin h ⊕ Fin h) ℂ) (y : ℕ → ℂ) : ℂ :=
  MvPolynomial.eval (Sum.elim (fun j : Fin h => y j) (fun j : Fin h => conj (y j))) obs

/-- Paper: proof of `b:z1-one-a` ("By linearity consider a nonconstant monomial on positions
`0 ≤ j < H`"), quantitative part (Dirichlet GRH, proved): for one monomial in the coordinates and
their conjugates the sums against `μ, λ` along `T^{P(n)}x` are `O(X^{1−η})`, uniformly in
`x ∈ X_g`, the weight and intervals. -/
def StrongMulMonomialRateStatement : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ g : ℕ → ℂ, Morphic.BoundedSeq g → StronglyQMultiplicative q g →
    ∀ P : Polynomial ℚ, IntegerValued P → (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
    ∀ (h : ℕ) (k : Fin h ⊕ Fin h →₀ ℕ),
    ∃ η C : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X → ∀ x ∈ cfOrbClosure g,
      ∀ u : ArithmeticWeight, (u = .moebius ∨ u = .liouville) →
      ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
        ‖∑ n ∈ Finset.Icc m₁ m₂, (u.value n : ℂ) *
            smObs (MvPolynomial.monomial k 1) (cfOrbShift (intEval P n).toNat x)‖ ≤
          C * X ^ (1 - η)

/-- Paper: proof of `b:aperiodic-orbit` (b) ("For a single strongly `q`-multiplicative function
repeat the monomial reduction of Theorem `b:z1-one-a`"): for one monomial the sums against a
fixed aperiodic multiplicative `u` along `T^{P(n)}x` are `o(X)`, uniformly in `x ∈ X_g` and
intervals. -/
def StrongMulMonomialAperStatement : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ g : ℕ → ℂ, Morphic.BoundedSeq g → StronglyQMultiplicative q g →
    ∀ P : Polynomial ℚ, IntegerValued P → (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
    ∀ u : ℕ → ℂ, Morphic.CoprimeMultiplicative u → Morphic.ProgressionAperiodic u →
    ∀ (h : ℕ) (k : Fin h ⊕ Fin h →₀ ℕ), ∀ ε : ℝ, 0 < ε →
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ x ∈ cfOrbClosure g,
      ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
        ‖∑ n ∈ Finset.Icc m₁ m₂, u n *
            smObs (MvPolynomial.monomial k 1) (cfOrbShift (intEval P n).toNat x)‖ ≤ ε * X

end GelfondSarnak.AutomaticOrbits
