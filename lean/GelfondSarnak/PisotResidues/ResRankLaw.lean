import GelfondSarnak.PisotResidues.ResRank
import GelfondSarnak.PisotResidues.ResGenLimits

/-!
# The common-torus resonance law of the rank reading

Paper, Proposition `c:rank-resonance`, item 1 without the last sentence: for every rank system
of Section `c:ranks` under (c:rank-trace) there is a marker such that the extended rank-residue
reading `Z^G_w` (`rankReading`, `M₁ = D`) satisfies the common-torus resonance law
`ResonanceLaw`: parts (1)–(5) from `rres_formula`, part (6) from `res_limits_gen`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotResidues

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: c:rank-resonance, the common-torus resonance law of the rank reading. -/
theorem rres_law (hP : IsPisot β) (hβZ : ∀ n : ℤ, (n : ℝ) ≠ β) (mu : ℝ → ℕ)
    (hmu : ∀ y ∈ caps β, 0 < mu y) (bstar : ℝ → ℕ → ℤ) (c : Fld β) (hc : 0 < (c : ℝ))
    (htr : CRankTrace β mu c) :
    ∃ (B : CTermBox β) (t₀ : ℝ), 0 < B.ε ∧ t₀ ∈ ZInv β ∧
      ResonanceLaw (rankReading β mu bstar (c : ℝ) B t₀) (crankScore β mu bstar) := by
  have hβZ' : ∀ m : ℤ, β ≠ m := fun m h => hβZ m h.symm
  have hD := calg_resonanceD_pos hP
  obtain ⟨B, t₀, hε, ht₀, Cβc, hC, hrep, hpt, htor, hag, hpw, hfail, hform⟩ :=
    rres_formula hP hβZ mu hmu bstar c hc htr
  exact ⟨B, t₀, hε, ht₀, Cβc, hC, hrep, htor, hag, hpw, hfail, hform,
    res_limits_gen _ _ Cβc hP hβZ' hD hD hC hrep hpt htor hag hpw hfail hform⟩

end GelfondSarnak.PisotResidues
