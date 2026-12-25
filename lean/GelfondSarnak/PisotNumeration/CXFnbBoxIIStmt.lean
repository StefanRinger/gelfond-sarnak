import GelfondSarnak.PisotNumeration.CXFsmPos

/-!
# Statement of the Type II box tests with the negative target (restricted `υ`)

Paper, proof of Lemma `c:negative-window`, "Arithmetic root and slope tests", Type II boxes
of Proposition `c:arithmetic-sampling` (case (B)), one copy.

The root test with the negative target `α_{*,-} = β^{-R_{*,-}} ω` needs
`|φ_{R_{*,-}}(ℓ)| ≫ N^{-1/2}` for all `0 < |ℓ| ≤ N^υ`, which c:negative-frequency gives only
for `υ ≤ υ₀(β)` (Paper: "Decrease the arithmetic `υ` until `υ < η_f/(100 ν log β)`"). Hence
the statement carries an existential `υ₀ > 0` and the box tests are claimed for `υ ≤ υ₀` only.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Arithmetic

variable (β : ℝ) [Fact (IsIntegral ℤ β)]

/-- Paper: c:negative-window, the Type II box tests of `CXFnwLocalHyp` with one copy, for
the arithmetic parameters `υ ≤ υ₀` (slope bound `1`, `C_dom = 2`, `C₁ = CF = 1`). -/
def CXFnbBoxIIStatement : Prop :=
  ∃ υ₀ : ℝ, 0 < υ₀ ∧
  ∀ (P : Polynomial ℚ) (hP1 : 1 ≤ P.natDegree) (jstar : Fin ({0} : Finset ℕ).card)
    {υ Lstar : ℝ} (hυ : 0 < υ ∧ υ ≤ 1 / 10) (hL : 2 + 1 / csampNu β < Lstar),
    IntegerValued P → 0 < P.leadingCoeff →
    (dimP β : ℝ) * υ ≤ csmp3Kappa P.natDegree / 100 → υ ≤ υ₀ →
    ∀ ζ : ℝ, 0 < ζ → ζ ≤ csmp3Zeta1 β P.natDegree →
      CXFsmBoxTestsII P hP1 {0} jstar hυ hL (fun ε N => CXFnwLocalHyp
        (ccharShape β P.natDegree hP1 2 (Or.inr rfl) ({0} : Finset ℕ).card jstar υ Lstar 1 2 1 1
          hυ hL) ε N) ζ

end GelfondSarnak.PisotNumeration
