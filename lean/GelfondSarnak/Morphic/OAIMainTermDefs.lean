import GelfondSarnak.Morphic.OAIPrimewise

/-!
# The weight of a line after primewise integration (OAI Lemmas 16.4–16.6)

OAI, proof of Lemma 16.4: after the primewise integration a line with return count `r`, charged
good origins `U` and tree occurrence sets `o_p` contributes at most
`e^{−κ(v_C−T√v_C)(r+|U|)} · exp(−∑_p (S_a − 1_C β_C(e^κ−1)|U|)/p) · ∏_p ω_p(o_p)`
(the list primes are kept separately).

## Lean form

`lineWeight n h B D ε e lam ch` is this quantity for the line `(ε, e)` of length `n`, with
`U = chargedSet` (the good origins that are not pivots), the background exponent `sBg` and the
primewise weights `optW` of the tree occurrence sets `treeOcc`. Here `ch` stands for the charge
`oaiCharge B T` and `lam` for the Rankin parameter.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs Classical
open scoped BigOperators

/-- The weight of the line `(ε, e)` after primewise integration (lists excluded):
`e^{−ch (r + |U|)} · exp(−∑_{p∈S} sBg_p / p) · ∏_{p∈S} optW_p(o_p)`. -/
def lineWeight (n h : ℕ) (B : ℝ) (D : Finset ℕ) (ε : Fin n → Bool) (e : Fin n → D)
    (lam ch : ℝ) : ℝ :=
  Real.exp (-ch) ^ ((returnSteps n (pathOff h (extSgn ε) (extLab e))).card +
      (chargedSet B n (extLab e) (pathOff h (extSgn ε) (extLab e))).card) *
    Real.exp (-∑ p ∈ bandSet B,
      sBg (lineTree n (pathOff h (extSgn ε) (extLab e))) B
        (chargedSet B n (extLab e) (pathOff h (extSgn ε) (extLab e))) p / p) *
    ∏ p ∈ bandSet B, optW n (pathOff h (extSgn ε) (extLab e)) B
      (chargedSet B n (extLab e) (pathOff h (extSgn ε) (extLab e))) lam p
      (treeOcc (lineTree n (pathOff h (extSgn ε) (extLab e))) (extLab e) p)

end

end GelfondSarnak.Morphic
