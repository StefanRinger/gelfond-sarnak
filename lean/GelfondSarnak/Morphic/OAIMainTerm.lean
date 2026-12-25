import GelfondSarnak.Morphic.OAISieveLists
import GelfondSarnak.Morphic.OAIRetained
import GelfondSarnak.Morphic.OAIExceptionalClass

/-!
# The retained conditional main term (interface between OAI Sections 15 and 16)

OAI, Proposition 15.3: "the conditional expression is bounded by
`exp(O(M₀ log B)) ∑_{L} |E_{S∖F} K_d(n) I_L(n)|`, the sum over lists `L` of fewer than `t₀`
primitive specifications attached at vertices, up to discarded contributions
`O(exp(−B^{1+ε/2}))`." OAI, Lemma 16.6: "For sufficiently large `B`, the total conditional main
term supplied by Proposition 15.3, including its `exp(O(M₀ log B))` prefactor, is at most
`B^{−(1+2c_*)ℓ}`."

Lean form. For a line `(ε, e)` of length `n`, cutoffs `w` and a list `L` of attached
specifications, `mainLL` is the retained conditional main term
`E_x [R_d(x) |E_y K_d(x ⊕_F y) I_L(x ⊕_F y)|]`, where `x ⊕_F y` takes the coordinates of the
fixed primes `F` from `x` and the others from `y` (`mergeΩ`). `OAIMainTermBound` is Lemma 16.6:
the sum of `mainLL` over closed lines of length `ℓ` and lists of fewer than `t₀` entries, times
the sieve constant `oaiSieveCoef(t₀(LJ + 1))` of `sieve_lists_pointwise`, is at most
`B^{−(1+2c_*)ℓ}`. It is used only as a hypothesis of statements concluding `OAIHighTrace`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs Classical Filter
open scoped BigOperators

/-- The retained conditional main term of a line and an attached list:
`E_x [R_d(x) |E_y K_d(x ⊕_F y) I_L(x ⊕_F y)|]` (OAI, proof of Proposition 15.3). -/
def mainLL (h : ℕ) (B : ℝ) (D : Finset ℕ) {n : ℕ} (ε : Fin n → Bool) (e : Fin n → D)
    (w : ℕ → ℤ → ℝ) (L : Finset (ℕ × PathSpec)) : ℝ :=
  avgΩ B (fun x => tInd (Retained h B D ε e (liftΩ B x)) *
    |avgΩ B (fun y => lineKernel B h w ε e (liftΩ B (mergeΩ (fixedSet B n (extLab e)) x y)) *
      listInd h (pathOff h (extSgn ε) (extLab e)) L
        (liftΩ B (mergeΩ (fixedSet B n (extLab e)) x y)))|)

theorem mainLL_nonneg (h : ℕ) (B : ℝ) (D : Finset ℕ) {n : ℕ} (ε : Fin n → Bool)
    (e : Fin n → D) (w : ℕ → ℤ → ℝ) (L : Finset (ℕ × PathSpec)) :
    0 ≤ mainLL h B D ε e w L := by
  unfold mainLL
  refine avgΩ_nonneg B fun x => mul_nonneg ?_ (abs_nonneg _)
  unfold tInd; split_ifs <;> norm_num

/-- Statement, proved as `oaiMainTermBound_holds` in `Morphic/OAIMainTermProof.lean` (OAI, Lemma
16.6, "the total conditional main term supplied by Proposition 15.3, including its
`exp(O(M₀ log B))` prefactor, is at most `B^{−(1+2c_*)ℓ}`"). Fix `h ≥ 1, 1 < τ < 2, C₀ ≥ 1, T > 0`.
For every sufficiently large `B`, every admissible family `D` and all permitted cutoffs, the sieve
constant `oaiSieveCoef(t₀(LJ + 1))` times the sum of the retained conditional main terms over closed
lines of length `ℓ` and lists of fewer than `t₀` attached primitive specifications is at most
`B^{−(1+2c_*)ℓ}`. -/
def OAIMainTermBound : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∀ τ : ℝ, 1 < τ → τ < 2 → ∀ C₀ : ℝ, 1 ≤ C₀ → ∀ T : ℝ, 0 < T →
    ∀ᶠ B : ℝ in atTop, ∀ (H : ℝ) (D : Finset ℕ), IsAdmissibleFamily B τ C₀ H D →
      ∀ w : ℕ → ℤ → ℝ, (∀ d ∈ D, IsPermittedCutoff B T d (w d)) →
        oaiSieveCoef (oaiT0 B * (oaiSpecLen B * oaiJ C₀ B + 1)) *
          ∑ ε : Fin (oaiEll B) → Bool, ∑ e : Fin (oaiEll B) → D,
            (if lineOffset h ε e (oaiEll B) = 0 then
              ∑ L ∈ lowLists h B (oaiEll B) (oaiSpecLen B) D (oaiT0 B), mainLL h B D ε e w L
            else 0) ≤ B ^ (-(1 + 2 * oaiCstar) * (oaiEll B : ℝ))

end

end GelfondSarnak.Morphic
