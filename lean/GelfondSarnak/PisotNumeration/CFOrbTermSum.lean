import GelfondSarnak.PisotNumeration.CFCmpStatement
import GelfondSarnak.PisotNumeration.CTermStatement
import GelfondSarnak.Pisot.Represent

/-!
# The product-machine rule and the terminal orbit sums

Paper, proof of Theorem `c:finite-state-orbit`: "For true digits use the lower words of
`(v + j)/c` separately up to the cut `L = A₃w + ⌊w/3⌋`, followed by the common high word of
`v/c`. On the first marker of Section `c:terminal` … this is exactly the actual cylinder. …
This is an allowed central rule, so Proposition `c:finite-state-comparison` replaces its output by
the orbit expectation. On lower success, Lemma `c:finite-tail` makes this expectation the finite
table `𝒯_{U,t,w}(x_v)`. Lemma `c:marker-failure` makes `U` constant on `O(H)` high intervals …
It has at most `H^C` hyperplanes on each common-torus class by Lemma `c:ray-tori`. For `μ, λ`,
smooth the table at `H ≍ X^ε`. Each mode, including constants, is a real polynomial twist on an
interval and a progression, so Theorem `a:polynomial-twist` gives a power saving."

* `cfOrbRule M o Φ`: the product machine of a cylinder `Φ` of width `h₀` as a bounded lower rule
  of `c:finite-state-comparison` (starting state `id`, terminal table `cylTable M o Φ` selected
  by the lower words of `(v + j)/c`, `j < h₀`); it ignores the integer remainder.
* `cfOrb_cfcmpF_eq`, `cfOrb_cfcmpOrb_eq`: its output `F_L` and orbit expectation `F̄_L^{orb}`
  are the terminal objects `cTermFinal`, `cTermOrbitOut` at the terminal cut
  `cfcmpTop` of the comparison.
* `CFOrbOrbitSum`, `CFOrbOrbitSumQual`: the evaluation of the orbit-expectation sums
  `∑_{n ∈ I ∩ 𝒫} u(n) e(Q₀(n)) F̄_L^{orb}(P(n) + b)` at the cut `L = A₃w + ⌊w/3⌋`; these are
  the remaining steps of the proof of `c:finite-state-orbit` after the comparison (Lemmas
  `c:finite-tail`, `c:marker-failure` (the intervals of `U`), `c:ray-tori`, the smoothing of
  `c:table-modes`, Theorem `a:polynomial-twist` for every mode, resp. Lemma
  `ccost:aperiodic-phase` at fixed `w`). They are stated here as propositions; see
  `CFOrbMain.lean` for the assembly.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata GelfondSarnak.Targets

variable {β : ℝ} {S : Type} [Fintype S] [DecidableEq S]

/-- Paper, c:finite-state-orbit: the product machine of a cylinder `Φ` of width `h₀` as a lower
rule of `c:finite-state-comparison`: the machine `lowFirst M` starts at `id` and its terminal table
`cylTable M o Φ` is selected by the lower words of `(v + j)/c`, `j < h₀`. -/
def cfOrbRule (M : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ) {h₀ : ℕ} (Φ : (Fin h₀ → ℂ) → ℂ) :
    CFCmpRule h₀ (S → S) where
  start := fun _ _ => id
  tab := fun ws _ T => cylTable M o Φ (fun j => toLetters β (ws j)) T

/-- The translates `τ_j = j`, `j < h₀`, of the cylinder. -/
def cfOrbTau (h₀ : ℕ) : Fin h₀ → ℕ := fun j => (j : ℕ)

omit [Fintype S] [DecidableEq S] in
theorem cfOrbRule_bounded (M : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ) {h₀ : ℕ}
    {Φ : (Fin h₀ → ℂ) → ℂ} (hΦ : ∀ y, ‖Φ y‖ ≤ 1) : (cfOrbRule M o Φ).Bounded :=
  fun _ _ _ => hΦ _

theorem cfOrb_upper_reverse (x : ℝ) {L W₁ : ℕ} (hLW : L + 1 ≤ W₁) :
    (cTermUpperWord β x L W₁).reverse = toLetters β (digitsLF β x L (W₁ - L)) := by
  unfold cTermUpperWord toLetters
  rw [← List.map_reverse, reverse_digitsFromTo _ (by omega)]
  congr 2
  omega

theorem cfOrb_le_top (x : ℝ) (L : ℕ) :
    L + 1 ≤ cfcmpTop β (S → S) x L := by
  unfold cfcmpTop
  have : 0 < Fintype.card (S → S) := Fintype.card_pos_iff.mpr ⟨id⟩
  have := le_max_left L (topPlace β x)
  omega

theorem cfOrb_top_le (x : ℝ) (L : ℕ) : topPlace β x ≤ cfcmpTop β (S → S) x L := by
  unfold cfcmpTop
  have := le_max_right L (topPlace β x)
  omega

variable [Fact (IsIntegral ℤ β)]

omit [Fintype S] [DecidableEq S] [Fact (IsIntegral ℤ β)] in
theorem cfOrb_lowerWords_eq (c : Fld β) {h₀ : ℕ} (L v : ℕ) (j : Fin h₀) :
    toLetters β (cfcmpLowerWords c (cfOrbTau h₀) L (v : ℝ) j) =
      cTermLowerWord β (((v + (j : ℕ) : ℕ) : ℝ) / (c : ℝ)) L := by
  unfold cfcmpLowerWords cTermLowerWord cfOrbTau
  push_cast
  rfl

/-- Paper, c:finite-state-orbit: the output `F_L` of the product-machine rule is the
terminal output `cTermFinal` at the terminal cut `cfcmpTop` of the comparison. -/
theorem cfOrb_cfcmpF_eq (c : Fld β) (M : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ) {h₀ : ℕ}
    (Φ : (Fin h₀ → ℂ) → ℂ) (D₁ L v : ℕ) :
    cfcmpF c (lowFirst M) (cfOrbRule M o Φ) (cfOrbTau h₀) D₁ L (v : ℝ) =
      cTermFinal M (cylTable M o Φ) (c : ℝ) L (cfcmpTop β (S → S) ((v : ℝ) / (c : ℝ)) L) v := by
  unfold cfcmpF cTermFinal
  rw [cfOrb_upper_reverse _ (cfOrb_le_top _ _)]
  simp only [cfOrbRule]
  congr 1
  funext j
  exact cfOrb_lowerWords_eq c L v j

/-- Paper, c:finite-state-orbit: the orbit expectation `F̄_L^{orb}` of the product-machine rule
is the terminal orbit output `cTermOrbitOut` at the terminal cut `cfcmpTop`. -/
theorem cfOrb_cfcmpOrb_eq (c : Fld β) (M : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ)
    (Fr : PisotFrame (lowFirst M) β) {h₀ : ℕ} (Φ : (Fin h₀ → ℂ) → ℂ) (D₁ L v : ℕ) :
    cfcmpOrb c Fr (cfOrbRule M o Φ) (cfOrbTau h₀) D₁ L (v : ℝ) =
      cTermOrbitOut Fr (cylTable M o Φ) (c : ℝ) L
        (cfcmpTop β (S → S) ((v : ℝ) / (c : ℝ)) L) v := by
  unfold cfcmpOrb cTermOrbitOut
  rw [cfOrb_upper_reverse _ (cfOrb_le_top _ _)]
  simp only [cfOrbRule]
  rw [show (fun j : Fin h₀ => toLetters β (cfcmpLowerWords c (cfOrbTau h₀) L (v : ℝ) j)) =
    (fun j : Fin h₀ => cTermLowerWord β (((v + (j : ℕ) : ℕ) : ℝ) / (c : ℝ)) L) from
      funext (cfOrb_lowerWords_eq c L v)]
  rfl

/-- Paper, c:finite-state-orbit (proof, the steps after the comparison, power part):
the orbit-expectation sums of the product-machine rule at the cut `L = A₃w + ⌊w/3⌋` have a power
saving for `H = β^w ≍ X^ε`, uniformly in the shift `b`, `u ∈ {μ, λ}`, intervals and progressions
and twists of degree `≤ k`. In the paper this is: Lemma `c:finite-tail` (the expectation is the
table `𝒯_{U,t,w}(x_v)` on lower success), Lemma `c:marker-failure` (`U` constant on `O(H)`
intervals off `O(XH^{−c} + H)` inputs; failure count `O(XH^{−c₀})`), Lemma `c:ray-tori` (at most
`H^C` hyperplanes on each common-torus class), the smoothing of `c:table-modes` at `H ≍ X^ε`, and
Theorem `a:polynomial-twist` for every mode, including constants. (`M` ignores leading zeros:
`δ₀` fixes its initial state.) -/
def CFOrbOrbitSum : Prop :=
  ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
  ∀ c : Fld β, 0 < (c : ℝ) →
  ∀ (S : Type) [Fintype S] [DecidableEq S] (M : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ),
  M.step 0 M.initial = M.initial →
  ∀ (Fr : PisotFrame (lowFirst M) β) (h₀ : ℕ) (Φ : (Fin h₀ → ℂ) → ℂ), (∀ y, ‖Φ y‖ ≤ 1) →
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
  (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
  ∀ k D₁ : ℕ,
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ η C X₀ : ℝ, 0 < η ∧ ∀ X : ℝ, X₀ ≤ X → ∀ w : ℕ, X ^ (ε / 2) ≤ β ^ w → β ^ w ≤ X ^ ε →
        ∀ u : ArithmeticWeight, (u = .moebius ∨ u = .liouville) →
        ∀ (b : ℕ) (cut : ProgressionCut), cut.upper ≤ X →
        ∀ Q₀ : Polynomial ℝ, Q₀.natDegree ≤ k →
          ‖∑ n ∈ cut.indices ⌊X⌋₊, (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) *
            cfcmpOrb c Fr (cfOrbRule M o Φ) (cfOrbTau h₀) D₁ (cTermL β P.natDegree w)
              (((intEval P n + b : ℤ) : ℝ))‖ ≤ C * X ^ (1 - η)

/-- Paper, c:finite-state-orbit (proof, the steps after the comparison, qualitative part):
for a bounded progression-aperiodic multiplicative `u` and fixed `w`, the normalized upper limit
of the orbit-expectation sums at the cut `L = A₃w + ⌊w/3⌋` is `O(H^{−c})`, `H = β^w`, uniformly
in the shift and the interval. In the paper: Lemma `c:finite-tail`, Lemma `c:marker-failure`, the
mean approximation of the finite tables by fixed trigonometric polynomials (uniformly in the
shifts) and Lemma `ccost:aperiodic-phase` for every fixed mode on a fixed progression. -/
def CFOrbOrbitSumQual : Prop :=
  ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
  ∀ c : Fld β, 0 < (c : ℝ) →
  ∀ (S : Type) [Fintype S] [DecidableEq S] (M : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ),
  M.step 0 M.initial = M.initial →
  ∀ (Fr : PisotFrame (lowFirst M) β) (h₀ : ℕ) (Φ : (Fin h₀ → ℂ) → ℂ), (∀ y, ‖Φ y‖ ≤ 1) →
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
  (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
  ∀ D₁ : ℕ,
  ∀ u : ℕ → ℂ, Morphic.CoprimeMultiplicative u → Morphic.ProgressionAperiodic u →
    ∃ (c₁ C₁ : ℝ) (w₁ : ℕ), 0 < c₁ ∧ ∀ w : ℕ, w₁ ≤ w → ∀ ε' : ℝ, 0 < ε' →
      ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ b m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
        ‖∑ n ∈ Finset.Icc m₁ m₂, u n *
            cfcmpOrb c Fr (cfOrbRule M o Φ) (cfOrbTau h₀) D₁ (cTermL β P.natDegree w)
              (((intEval P n + b : ℤ) : ℝ))‖ ≤ (C₁ * (β ^ w) ^ (-c₁) + ε') * X

end GelfondSarnak.PisotNumeration
