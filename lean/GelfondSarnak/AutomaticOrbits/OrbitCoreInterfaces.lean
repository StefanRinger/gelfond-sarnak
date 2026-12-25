import GelfondSarnak.AutomaticOrbits.OrbitInterfaces

/-!
# The level form of the growing-cylinder estimate

Paper, proof of Theorem `thm:automatic-orbit` and Corollary `cor:automatic-rate`
(Appendix `integer-automata.tex`, §`b:orbit-points`), before the choice `V = X^θ`:

"Take `V ≥ 2` and put `l_a = ⌊log_{q_a} V⌋`; take `H ≤ min_a q_a^{l_a/4}`. … The exceptional
inputs from bad residues are `O(XV^{−δ} + V)` … The total cost is `O(V^{t'}X^{1−η₀})` … The error
is `O(XV^{−δ} + X(V/X)^{1/s} + V)` … at most `O(V^{2t'})` progression intervals of bounded
coefficients."

`OrbitCoreLevelStatement` records this bound for arbitrary levels `l_c` (one per class) with
`Q_c^{2l_c} ≤ X` and `H^4 ≤ Q_c^{l_c}`, with `Π = ∏_c Q_c^{l_c}` in place of `V^{t'}`:

`|∑_{n ∈ [m₁, m₂]} u(n) G(…)| ≤ A (Π³ X^{1−γ} + Π X^{1−η₀}
    + ∑_c (X (Q_c^{l_c})^{−β} + Q_c^{l_c} + X (Q_c^{l_c}/X)^{1/s}))`.

The power `Π³` (instead of the paper's `V^{2t'}`) comes from counting the residues modulo the
product of all moduli; it only changes the admissible `θ`.
-/

set_option autoImplicit false

namespace GelfondSarnak.AutomaticOrbits

open GelfondSarnak.Automata GelfondSarnak.PisotNumeration GelfondSarnak.Targets

/-- Paper: proof of `thm:automatic-orbit` / `cor:automatic-rate` at fixed levels `l_c`
(before `V = X^θ`). Uniformly in the shifts `0 ≤ b_c ≤ C_b X^s`, the window length `H` with
`H^4 ≤ Q_c^{l_c}`, the bounded window function `G`, `u ∈ {μ, λ}` and intervals in `[1, X]`, with
`Π = ∏_c Q_c^{l_c}`:
`|∑ u(n) G(…)| ≤ A(Π³X^{1−γ} + ΠX^{1−η₀} + ∑_c (X(Q_c^{l_c})^{−β} + Q_c^{l_c} +
X(Q_c^{l_c}/X)^{1/s}))`. -/
def OrbitCoreLevelStatement : Prop :=
  ∀ (t t' : ℕ) (Q : Fin t' → ℕ) (hQ : ∀ c, 2 ≤ Q c), MulIndependentBases Q →
    ∀ (S : Fin t' → Type) [∀ c, Fintype (S c)] [∀ c, DecidableEq (S c)]
      (M : ∀ c, Automaton (Q c) (S c)) (o : ∀ c, S c → (Fin t → ℂ)),
      (∀ c s, o c ((M c).step ⟨0, by have := hQ c; omega⟩ s) = o c s) →
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree →
      (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
    ∀ Cb : ℝ, 0 < Cb →
    ∃ A γ η₀ β : ℝ, 0 ≤ A ∧ 0 < γ ∧ 0 < η₀ ∧ 0 < β ∧
      ∀ X : ℝ, 2 ≤ X → ∀ l : Fin t' → ℕ, (∀ c, (Q c : ℝ) ^ (2 * l c) ≤ X) →
      ∀ H : ℕ, 1 ≤ H → (∀ c, H ^ 4 ≤ Q c ^ l c) →
      ∀ b : Fin t' → ℕ, (∀ c, (b c : ℝ) ≤ Cb * X ^ P.natDegree) →
      ∀ G : (Fin t' → Fin H → Fin t → ℂ) → ℂ, (∀ w, ‖G w‖ ≤ 1) →
      ∀ u : ArithmeticWeight, (u = .moebius ∨ u = .liouville) →
      ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
        ‖∑ n ∈ Finset.Icc m₁ m₂, (u.value n : ℂ) *
            G (fun c j => (M c).lsdOutput (hQ c) (o c) ((intEval P n).toNat + b c + j))‖ ≤
          A * ((∏ c, (Q c : ℝ) ^ l c) ^ 3 * X ^ (1 - γ) +
            (∏ c, (Q c : ℝ) ^ l c) * X ^ (1 - η₀) +
            ∑ c, (X * ((Q c : ℝ) ^ l c) ^ (-β) + (Q c : ℝ) ^ l c +
              X * ((Q c : ℝ) ^ l c / X) ^ ((P.natDegree : ℝ)⁻¹)))

end GelfondSarnak.AutomaticOrbits
