import GelfondSarnak.PisotNumeration.COstLElim
import GelfondSarnak.PisotNumeration.CUpStatement
import GelfondSarnak.PisotNumeration.CCubeKPhase
import GelfondSarnak.PisotNumeration.CCharBox

/-!
# Ostrowski local estimate: conjugated lower factors (for the assembly)

The lower values at the cube vertices of c:upper-tree are conjugated by the vertex parity
(`cupConj`). Conjugating a lower value is the lower value of the conjugated factors
`⟨conj ∘ disc, −θ⟩`; the retained frequency changes sign, so `‖d_α θ‖` is unchanged.
The vertex products of `cupLowerMean` are the copy products of `costlLowerMean` with the copies
`κ = (σ, i, j)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset GelfondSarnak ComplexConjugate

/-- The conjugated factors `⟨conj ∘ disc, −θ⟩`. -/
def costlConjF (F : COstLFactors) : COstLFactors where
  disc := fun r w => conj (F.disc r w)
  θ := -F.θ

/-- The factors of the copy `(σ, i, j)`: conjugated by the parity of `σ`. -/
def costlVertexF {A ng nS : ℕ} (F : Fin ng → Fin nS → COstLFactors)
    (κ : (Fin A → Bool) × Fin ng × Fin nS) : COstLFactors :=
  if Odd (univ.filter fun k => κ.1 k = true).card then costlConjF (F κ.2.1 κ.2.2)
  else F κ.2.1 κ.2.2

lemma costl_conjF_bounded {F : COstLFactors} (hF : F.Bounded) : (costlConjF F).Bounded :=
  fun r w => by simp only [costlConjF, Complex.norm_conj]; exact hF r w

lemma costl_vertexF_bounded {A ng nS : ℕ} {F : Fin ng → Fin nS → COstLFactors}
    (hF : ∀ i j, (F i j).Bounded) (κ : (Fin A → Bool) × Fin ng × Fin nS) :
    (costlVertexF F κ).Bounded := by
  unfold costlVertexF
  split_ifs
  · exact costl_conjF_bounded (hF _ _)
  · exact hF _ _

lemma costl_conj_lowerValue (a : ℕ → ℕ) {ng : ℕ} (g₀ : Fin ng) (ε N : ℝ) (i : Fin ng)
    (F : COstLFactors) (v : ℝ) :
    conj (costlLowerValue a g₀ ε N i F v) = costlLowerValue a g₀ ε N i (costlConjF F) v := by
  unfold costlLowerValue costlConjF
  rw [map_mul, map_prod]
  congr 1
  split_ifs
  · rw [ccubeK_conj_eR, neg_mul]
  · simp

lemma costl_distZ_conj (a : ℕ → ℕ) (A : ℕ) (F : COstLFactors) :
    distZ ((dAlpha a A : ℝ) * (costlConjF F).θ) = distZ ((dAlpha a A : ℝ) * F.θ) := by
  unfold costlConjF
  rw [mul_neg, cchar_distZ_neg]

/-- The vertex products of `cupLowerMean` as copy products. -/
lemma costl_vertex_prod (a : ℕ → ℕ) {ng nS A : ℕ} (g₀ : Fin ng) (ε N : ℝ)
    (F : Fin ng → Fin nS → COstLFactors) (Varg : (Fin A → Bool) → Fin ng → Fin nS → ℝ) :
    ∏ σ : Fin A → Bool, cupConj σ (∏ i, ∏ j, costlLowerValue a g₀ ε N i (F i j) (Varg σ i j)) =
      ∏ κ : (Fin A → Bool) × Fin ng × Fin nS,
        costlLowerValue a g₀ ε N κ.2.1 (costlVertexF F κ) (Varg κ.1 κ.2.1 κ.2.2) := by
  rw [Fintype.prod_prod_type]
  refine prod_congr rfl fun σ _ => ?_
  rw [Fintype.prod_prod_type]
  unfold cupConj
  split_ifs with h
  · rw [map_prod]
    refine prod_congr rfl fun i _ => ?_
    rw [map_prod]
    refine prod_congr rfl fun j _ => ?_
    simp only [costlVertexF, if_pos h]
    exact costl_conj_lowerValue a g₀ ε N i _ _
  · refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
    simp only [costlVertexF, if_neg h]

end GelfondSarnak.PisotNumeration.COst
