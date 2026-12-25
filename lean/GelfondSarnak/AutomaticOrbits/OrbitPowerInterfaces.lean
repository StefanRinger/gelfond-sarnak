import GelfondSarnak.AutomaticOrbits.OrbitInterfaces

/-!
# Interfaces for the power saving with progressions and twists

Intermediate statements for `AutomaticOrbitPowerStatement` (form `CXStmtOrbPower` of Master
Theorem C (ii)): the twisted versions of `OrbitCoreLevelStatement` and `OrbitCoreStatement`,
summed over a progression cut `𝒫 ∩ [lower, upper]` against `u(n) e(Q₀(n))` with
`deg Q₀ ≤ k`.

* `OrbitPowerLevelStatement`: the bound at fixed levels `l_c`; the cut modulus `m` enters as a
  factor of the comparison and main terms:
  `A (m (Π³ X^{1−γ} + Π X^{1−η₀}) + ∑_c (X (Q_c^{l_c})^{−β} + Q_c^{l_c} +
    X (Q_c^{l_c}/X)^{1/s}))`.
* `OrbitPowerCoreStatement`: the growing-cylinder power saving `K X^{1−η}` with progressions
  and twists (`1 ≤ H ≤ X^κ`).
-/

set_option autoImplicit false

namespace GelfondSarnak.AutomaticOrbits

open GelfondSarnak.Automata GelfondSarnak.PisotNumeration GelfondSarnak.Targets

/-- The twisted growing-cylinder bound at fixed levels `l_c` (proof of `thm:automatic-orbit`
with progressions and twists; intermediate statement). -/
def OrbitPowerLevelStatement : Prop :=
  ∀ (t t' : ℕ) (Q : Fin t' → ℕ) (hQ : ∀ c, 2 ≤ Q c), MulIndependentBases Q →
    ∀ (S : Fin t' → Type) [∀ c, Fintype (S c)] [∀ c, DecidableEq (S c)]
      (M : ∀ c, Automaton (Q c) (S c)) (o : ∀ c, S c → (Fin t → ℂ)),
      (∀ c s, o c ((M c).step ⟨0, by have := hQ c; omega⟩ s) = o c s) →
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree →
      (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
    ∀ Cb : ℝ, 0 < Cb → ∀ k : ℕ,
    ∃ A γ η₀ β : ℝ, 0 ≤ A ∧ 0 < γ ∧ 0 < η₀ ∧ 0 < β ∧
      ∀ X : ℝ, 2 ≤ X → ∀ l : Fin t' → ℕ, (∀ c, (Q c : ℝ) ^ (2 * l c) ≤ X) →
      ∀ H : ℕ, 1 ≤ H → (∀ c, H ^ 4 ≤ Q c ^ l c) →
      ∀ b : Fin t' → ℕ, (∀ c, (b c : ℝ) ≤ Cb * X ^ P.natDegree) →
      ∀ G : (Fin t' → Fin H → Fin t → ℂ) → ℂ, (∀ w, ‖G w‖ ≤ 1) →
      ∀ u : ArithmeticWeight, (u = .moebius ∨ u = .liouville) →
      ∀ cut : ProgressionCut, cut.upper ≤ X → ∀ Q₀ : Polynomial ℝ, Q₀.natDegree ≤ k →
        ‖∑ n ∈ cut.indices ⌊X⌋₊, (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) *
            G (fun c j => (M c).lsdOutput (hQ c) (o c) ((intEval P n).toNat + b c + j))‖ ≤
          A * ((cut.modulus : ℝ) * ((∏ c, (Q c : ℝ) ^ l c) ^ 3 * X ^ (1 - γ) +
              (∏ c, (Q c : ℝ) ^ l c) * X ^ (1 - η₀)) +
            ∑ c, (X * ((Q c : ℝ) ^ l c) ^ (-β) + (Q c : ℝ) ^ l c +
              X * ((Q c : ℝ) ^ l c / X) ^ ((P.natDegree : ℝ)⁻¹)))

/-- The growing-cylinder power saving with progressions and twists (intermediate statement):
uniformly in the shifts `0 ≤ b_c ≤ C_b X^s`, `1 ≤ H ≤ X^κ`, `|G| ≤ 1`, `u ∈ {μ, λ}`, progression
cuts in `[1, X]` and real `Q₀` of degree `≤ k`. -/
def OrbitPowerCoreStatement : Prop :=
  ∀ (t t' : ℕ) (Q : Fin t' → ℕ) (hQ : ∀ c, 2 ≤ Q c), MulIndependentBases Q →
    ∀ (S : Fin t' → Type) [∀ c, Fintype (S c)] [∀ c, DecidableEq (S c)]
      (M : ∀ c, Automaton (Q c) (S c)) (o : ∀ c, S c → (Fin t → ℂ)),
      (∀ c s, o c ((M c).step ⟨0, by have := hQ c; omega⟩ s) = o c s) →
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree →
      (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
    ∀ Cb : ℝ, 0 < Cb → ∀ k : ℕ,
    ∃ κ η K : ℝ, 0 < κ ∧ 0 < η ∧ ∀ X : ℝ, 2 ≤ X → ∀ H : ℕ, 1 ≤ H → (H : ℝ) ≤ X ^ κ →
      ∀ b : Fin t' → ℕ, (∀ c, (b c : ℝ) ≤ Cb * X ^ P.natDegree) →
      ∀ G : (Fin t' → Fin H → Fin t → ℂ) → ℂ, (∀ w, ‖G w‖ ≤ 1) →
      ∀ u : ArithmeticWeight, (u = .moebius ∨ u = .liouville) →
      ∀ cut : ProgressionCut, cut.upper ≤ X → ∀ Q₀ : Polynomial ℝ, Q₀.natDegree ≤ k →
        ‖∑ n ∈ cut.indices ⌊X⌋₊, (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) *
            G (fun c j => (M c).lsdOutput (hQ c) (o c) ((intEval P n).toNat + b c + j))‖ ≤
          K * X ^ (1 - η)

end GelfondSarnak.AutomaticOrbits
