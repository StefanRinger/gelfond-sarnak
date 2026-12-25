import GelfondSarnak.LocalLaws.MixedStatements

/-!
# Baker-type lower bound for the paper, Lemma `cllt:sparse`: statement

Paper, Appendix `pisot-laws.tex`, proof of Lemma `cllt:sparse`, eq. `cllt:jointbaker`.
The paper cites Matveev (Izv. Math. 64 (2000), Corollary 2.3) for the linear form
`Λ = h log φ + j log q + log γ`, `φ = (1 + √5)/2`, `q ≥ 2` fixed, `γ = (x + yφ)/z > 0` with
`|x|, |y|, |z| ≤ M`. The cluster argument only needs a bound that is polylogarithmic in
`B = |h| + |j| + 2` and linear in `log M` up to a polylogarithmic factor; this file states that
weaker bound. It contains only the definition and proves nothing.
-/

set_option autoImplicit false

namespace GelfondSarnak.Baker

/-- Weakest Baker-type lower bound sufficient for the paper, Lemma `cllt:sparse`
(eq. `cllt:jointbaker`): polylogarithmic in the exponent size, linear in `log M` up to a
polylogarithmic factor. It is weaker than the bound of Matveev (2000), Corollary 2.3. -/
def BakerGoldenWeakStatement : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∃ (C : ℝ) (a b : ℕ), 0 < C ∧
    ∀ (h j x y z : ℤ) (M : ℝ), z ≠ 0 →
      0 < ((x : ℝ) + (y : ℝ) * LocalLaws.mixedPhi) / (z : ℝ) →
      |(x : ℝ)| ≤ M → |(y : ℝ)| ≤ M → |(z : ℝ)| ≤ M →
      (h : ℝ) * Real.log LocalLaws.mixedPhi + (j : ℝ) * Real.log (q : ℝ) +
          Real.log (((x : ℝ) + (y : ℝ) * LocalLaws.mixedPhi) / (z : ℝ)) ≠ 0 →
      Real.exp (-(C * Real.log (M + 2) * Real.log (Real.log (M + 2) + 2) ^ a *
          Real.log (|(h : ℝ)| + |(j : ℝ)| + 2) ^ b)) ≤
        |(h : ℝ) * Real.log LocalLaws.mixedPhi + (j : ℝ) * Real.log (q : ℝ) +
          Real.log (((x : ℝ) + (y : ℝ) * LocalLaws.mixedPhi) / (z : ℝ))|

end GelfondSarnak.Baker
