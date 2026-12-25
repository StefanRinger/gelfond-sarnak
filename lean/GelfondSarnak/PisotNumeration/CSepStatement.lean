import GelfondSarnak.PisotNumeration.CSampLocalHyp

/-!
# Statement of Lemma `c:pisot-separation`, case (P) (Paper, Section `c:pisot-lower`)

"For sufficiently small fixed `ε` and large `N`:
1. `k w_b ≠ 0` for `b = R, R_*, h + u_0` and `0 < |k| ≤ Q^{200d}`.
2. If `h ≠ K + W`, then `k w_{h+u_0} + ℓ w_{R_*} ≠ 0` whenever `0 < |ℓ| ≤ Q^{η_*}` and `k ≠ 0`
   is integral with `|ξ(k)| ≤ Q^{7/5}` and `|ξ(k)^σ| ≤ Q^{2η_*}` at the other embeddings.
3. `k w_c + ℓ w_{R_*} ≠ 0` for `|k| ≤ Q^{F_1}`, `0 < |ℓ| ≤ Q^{η_*}`.
All rows tested below have size at most `N^{10A_1}`."  (pisot.tex, `c:pisot-separation`.)

Conventions are those of `CSampLocalHyp.lean`: `w_b = calgW c M₀ b` (`= N_β^{M₀} A^{−b} B`),
the row `k w_c` is `N_β^{M₀ − b₀} k` for `k ∈ ℤ^{d−1}`, the parameters
`W, Q, H, M₀, u₀, K, R, R_*, b₀, η_*, A_1, F_1` are `csampW`, …, `csampF1`, and the anisotropic
range of part 2 is `CSampSepRange`. Sizes of integral rows are sup norms. In case (P) only the
heights `b ≥ 0` occur (the windows `h = rW`, `A_1 < r ≤ H`), so the Subspace-theorem input
`c:small-coefficients` of case (B) is not used.

The row-size clause is stated for every row `N_β^{M₀−b₀} k' + k w_b + ℓ w_{b'}` with
`b, b' ≤ M₀` and all three coefficient rows of size at most `Q^{F_1}`; together with the size
bound `|k| ≤ Q^2` on the anisotropic range (`CSampSepRange`) this covers every row of the slope
tests (`CSampSlopeTests`).

The lemma needs `d ≥ 2` (for `d = 1` the rows of length `d − 1 = 0` all vanish); this holds for
every non-integral Pisot number (`Pisot.two_le_dimP`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Matrix

variable (β : ℝ) [Fact (IsIntegral ℤ β)]

/-- The heights `b = R`, `b = R_*` and `b = h + u_0` (`h = rW`, `A_1 < r ≤ H`) of
`c:pisot-separation` (1). -/
def CSepPartOneHeight (ε N : ℝ) (b : ℕ) : Prop :=
  b = csampR β ε N ∨ b = csampRstar β ε N ∨
    ∃ r : ℕ, csampA1 β < r ∧ r ≤ csampH β ε N ∧ b = r * csampW β ε N + csampU0 β ε N

/-- Paper: c:pisot-separation, case (P), at one scale `(ε, N)`: parts 1, 2, 3, the size of
the anisotropic range, and the bound `N^{10A_1}` for all tested rows. -/
def CSepAtScale (c : Fld β) (ε N : ℝ) : Prop :=
  let W := csampW β ε N
  let Q := csampQ β ε N
  let M₀ := csampM0 β ε N
  let Rs := csampRstar β ε N
  let nc : ℤ := (calgNβ β : ℤ) ^ (M₀ - csampB0 β ε N)
  -- part 1
  (∀ b : ℕ, CSepPartOneHeight β ε N b → ∀ k : Fin (dimP β) → ℤ, k ≠ 0 →
      (‖k‖ : ℝ) ≤ Q ^ (200 * dimP β) → k ᵥ* calgW c M₀ b ≠ 0) ∧
  -- part 2 (positive heights `b = h + u_0`, `h = rW ≠ K + W`)
  (∀ r : ℕ, csampA1 β < r → r ≤ csampH β ε N → r * W ≠ csampK β ε N + W →
      ∀ k : Fin (dimP β) → ℤ, CSampSepRange ε N k →
      ∀ ℓ : Fin (dimP β) → ℤ, ℓ ≠ 0 → (‖ℓ‖ : ℝ) ≤ Q ^ csampEtaStar β →
        k ᵥ* calgW c M₀ (r * W + csampU0 β ε N) + ℓ ᵥ* calgW c M₀ Rs ≠ 0) ∧
  -- part 3
  (∀ k : Fin (dimP β - 1) → ℤ, (‖k‖ : ℝ) ≤ Q ^ csampF1 β →
      ∀ ℓ : Fin (dimP β) → ℤ, ℓ ≠ 0 → (‖ℓ‖ : ℝ) ≤ Q ^ csampEtaStar β →
        nc • k + ℓ ᵥ* calgW c M₀ Rs ≠ 0) ∧
  -- the anisotropic range has size at most `Q^2`
  (∀ k : Fin (dimP β) → ℤ, CSampSepRange ε N k → (‖k‖ : ℝ) ≤ Q ^ 2) ∧
  -- all tested rows have size at most `N^{10A_1}`
  (∀ b b' : ℕ, b ≤ M₀ → b' ≤ M₀ → ∀ (k' : Fin (dimP β - 1) → ℤ) (k ℓ : Fin (dimP β) → ℤ),
      (‖k'‖ : ℝ) ≤ Q ^ csampF1 β → (‖k‖ : ℝ) ≤ Q ^ csampF1 β → (‖ℓ‖ : ℝ) ≤ Q ^ csampF1 β →
        (‖nc • k' + k ᵥ* calgW c M₀ b + ℓ ᵥ* calgW c M₀ b'‖ : ℝ) ≤ N ^ (10 * csampA1 β))

/-- Paper: c:pisot-separation, case (P): for sufficiently small fixed `ε` and large `N`. -/
def CSepStatement (c : Fld β) : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → CSepAtScale β c ε N

end GelfondSarnak.PisotNumeration
