import GelfondSarnak.Subspace.Statement
import GelfondSarnak.PisotNumeration.CAlgMatrix

/-!
# Statement of `c:negative-frequency`

Paper, Lemma `c:small-coefficients`, consequence: "for each `δ > 0` there is `η > 0` such that
`|∑_{σ≠1} ξ(k)^σ β_σ^j| ≥ ρ^j e^{−δj}` for `j ≥ j₀`, `0 < |k| ≤ e^{ηj}`." Here
`ρ = max_{γ≠β} |γ|` over the other conjugates (Section `c:geometry`), `ξ(k)` is the trace-dual
element of `c:trace-dual` (`calgXi`), the sum runs over the embeddings of `ℚ(β)` other than the
real one and `|k|` is the maximum norm of the integer row `k`. The paper assumes `β` nonintegral;
the statement below does not need this (for `β ∈ ℤ` the sum is empty and `ρ = 0`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Subspace

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration Real

/-- `ρ = max_{γ ≠ β} |γ|`: the largest modulus of the other conjugates (`0` if there are none). -/
def pisotRho (β : ℝ) : ℝ := ⨆ σ : {σ : Emb β // σ ≠ realEmb β}, ‖σ.1 (gen β)‖

open Classical in
/-- Paper, Lemma `c:small-coefficients`, consequence `c:negative-frequency`. -/
def NegativeFrequencyStatement : Prop :=
  ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β →
    ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j →
      ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → ‖k‖ ≤ rexp (η * j) →
        pisotRho β ^ j * rexp (-(δ * j)) ≤
          ‖∑ σ ∈ Finset.univ.filter (fun σ : Emb β => σ ≠ realEmb β),
              σ (calgXi β k) * σ (gen β) ^ j‖

end GelfondSarnak.Subspace
