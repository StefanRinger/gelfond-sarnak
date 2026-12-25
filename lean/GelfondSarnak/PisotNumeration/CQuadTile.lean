import GelfondSarnak.PisotNumeration.CQuadTileRefine
import GelfondSarnak.PisotNumeration.CQuadTileProject

/-!
# Lemma `c:quadratic-finiteness`: legality and the rectangle models, both norms

Paper, Appendix `pisot.tex`, Lemma `c:quadratic-finiteness`, second paragraph to the end. The
objects and the statements are in `CQuadTileDefs.lean`; this file collects the proofs. (The first
paragraph, finiteness of the greedy expansions, is `CQuadFinitenessNegStatement` and
`CQuadFinitenessPosStatement` in `PisotOrbits/QuadFold.lean`.)
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open Polynomial

/-- Paper: c:quadratic-units. The vectors `(M + Kβ, M + Kγ)` are exactly the elements of
`Γ = {(x, x') : x ∈ ℤ[β]}`, `x = p(β)`, `x' = p(γ)`. -/
theorem CQuadData.lat_range (q : CQuadData) :
    {g : ℝ × ℝ | ∃ M K : ℤ, g = q.lat M K} =
      {g | ∃ p : ℤ[X], g = (aeval q.β p, aeval q.γ p)} := by
  ext g
  constructor
  · rintro ⟨M, K, rfl⟩
    exact ⟨C M + C K * X, by simp [CQuadData.lat]⟩
  · rintro ⟨p, rfl⟩
    obtain ⟨M, K, h1, h2⟩ := q.pair p
    exact ⟨M, K, by rw [h1, h2]; rfl⟩

/-- Paper: c:quadratic-finiteness (Lemma "Quadratic finiteness and rectangle models", from the
legality rule on), for both norms: the legality rule, the tiling by the coding rectangles, the coding
and its uniqueness off the exceptional set, the fixed finite digit refinements, and the stable
projections. -/
theorem cQuadRectangleModels_holds :
    CQuadTileLegalityStatement ∧ CQuadTileTilingStatement ∧ CQuadTileCodingStatement ∧
      CQuadTileRefinementStatement ∧ CQuadTileProjectionStatement :=
  ⟨cQuadTileLegality_holds, cQuadTileTiling_holds, cQuadTileCoding_holds,
    cQuadTileRefinement_holds, cQuadTileProjection_holds⟩

end GelfondSarnak.PisotNumeration
