import GelfondSarnak.LocalLaws.BlockRetLElim
import GelfondSarnak.PisotNumeration.COstMScale

/-!
# Retained first-window functions: conjugated factors and the copies of the upper tree

Paper, c:ostrowski-local (proof), assembly with retained first-window functions: the lower
values at the cube vertices of c:upper-tree are conjugated by the vertex parity (`cupConj`).
Conjugating a lower value is the lower value of the conjugated factors
`⟨conj ∘ disc, conj ∘ ret⟩` (`brlConjF`); the copy `(σ, i, j)` carries the factors of `(i, j)`
conjugated by the parity of `σ` (`brlVertexF`), so the retained stream of a vertex copy is
`𝒞^{|σ|} ret` (`brl_vertexF_ret`). The vertex products of `cupLowerMean` are the copy products of
`brlLowerMean` (`brl_lowerMean_eq`).

Adapted from `PisotNumeration/COstLConj.lean`, `PisotNumeration/COstMData.lean` (`costm_lowerMean_eq`) and
`PisotNumeration/COstMScale.lean` (`costm_lowerValue_norm_le`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset GelfondSarnak GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst ComplexConjugate

/-- The conjugated factors `⟨conj ∘ disc, conj ∘ ret⟩`. -/
def brlConjF (F : COstRFactors) : COstRFactors where
  disc := fun r w => conj (F.disc r w)
  ret := fun w => conj (F.ret w)

/-- The factors of the copy `(σ, i, j)`: conjugated by the parity of `σ`. -/
def brlVertexF {A ng nS : ℕ} (F : Fin ng → Fin nS → COstRFactors)
    (κ : (Fin A → Bool) × Fin ng × Fin nS) : COstRFactors :=
  if Odd (univ.filter fun k => κ.1 k = true).card then brlConjF (F κ.2.1 κ.2.2)
  else F κ.2.1 κ.2.2

lemma brl_conjF_bounded {F : COstRFactors} (hF : F.Bounded) : (brlConjF F).Bounded :=
  ⟨fun r w => by simp only [brlConjF, Complex.norm_conj]; exact hF.1 r w,
    fun w => by simp only [brlConjF, Complex.norm_conj]; exact hF.2 w⟩

lemma brl_vertexF_bounded {A ng nS : ℕ} {F : Fin ng → Fin nS → COstRFactors}
    (hF : ∀ i j, (F i j).Bounded) (κ : (Fin A → Bool) × Fin ng × Fin nS) :
    (brlVertexF F κ).Bounded := by
  unfold brlVertexF
  split_ifs
  · exact brl_conjF_bounded (hF _ _)
  · exact hF _ _

/-- The retained stream of the copy `(σ, i, j)` is `𝒞^{|σ| mod 2} ret_{ij}`. -/
lemma brl_vertexF_ret {A ng nS : ℕ} (F : Fin ng → Fin nS → COstRFactors)
    (κ : (Fin A → Bool) × Fin ng × Fin nS) (w : List ℕ) :
    (brlVertexF F κ).ret w = ccubeConj
      (if decide (Odd (univ.filter fun k => κ.1 k = true).card) then 1 else 0)
      ((F κ.2.1 κ.2.2).ret w) := by
  unfold brlVertexF ccubeConj
  by_cases h : Odd (univ.filter fun k => κ.1 k = true).card
  · simp [h, brlConjF]
  · simp [h]

lemma brl_vertexF_zero {A ng nS : ℕ} (F : Fin ng → Fin nS → COstRFactors) (i : Fin ng)
    (j : Fin nS) : brlVertexF (A := A) F ((fun _ => false), i, j) = F i j := by
  unfold brlVertexF
  simp

lemma brl_conj_lowerValue (a : ℕ → ℕ) {ng : ℕ} (g₀ : Fin ng) (ε N : ℝ) (i : Fin ng)
    (F : COstRFactors) (v : ℝ) :
    conj (costrLowerValue a g₀ ε N i F v) = costrLowerValue a g₀ ε N i (brlConjF F) v := by
  unfold costrLowerValue brlConjF
  rw [map_mul, map_prod]
  congr 1
  split_ifs
  · rfl
  · simp

/-- The vertex products of `cupLowerMean` as copy products. -/
lemma brl_vertex_prod (a : ℕ → ℕ) {ng nS A : ℕ} (g₀ : Fin ng) (ε N : ℝ)
    (F : Fin ng → Fin nS → COstRFactors) (Varg : (Fin A → Bool) → Fin ng → Fin nS → ℝ) :
    ∏ σ : Fin A → Bool, cupConj σ (∏ i, ∏ j, costrLowerValue a g₀ ε N i (F i j) (Varg σ i j)) =
      ∏ κ : (Fin A → Bool) × Fin ng × Fin nS,
        costrLowerValue a g₀ ε N κ.2.1 (brlVertexF F κ) (Varg κ.1 κ.2.1 κ.2.2) := by
  rw [Fintype.prod_prod_type]
  refine prod_congr rfl fun σ _ => ?_
  rw [Fintype.prod_prod_type]
  unfold cupConj
  split_ifs with h
  · rw [map_prod]
    refine prod_congr rfl fun i _ => ?_
    rw [map_prod]
    refine prod_congr rfl fun j _ => ?_
    simp only [brlVertexF, if_pos h]
    exact brl_conj_lowerValue a g₀ ε N i _ _
  · refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
    simp only [brlVertexF, if_neg h]

/-- The lower values of bounded factors have modulus at most one. -/
lemma brl_lowerValue_norm_le (a : ℕ → ℕ) {ng : ℕ} (g₀ : Fin ng) (ε N : ℝ) (i : Fin ng)
    {F : COstRFactors} (hF : F.Bounded) (v : ℝ) : ‖costrLowerValue a g₀ ε N i F v‖ ≤ 1 := by
  unfold costrLowerValue
  rw [norm_mul]
  have h1 : ‖∏ r ∈ costlDisc g₀ ε i, F.disc r (costlWin a ε N r (alpha a * v))‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun r _ => hF.1 _ _)
  have h2 : ‖(if i = g₀ then F.ret (costlWin a ε N 1 (alpha a * v)) else 1)‖ ≤ 1 := by
    split_ifs
    · exact hF.2 _
    · simp
  exact mul_le_one₀ h1 (norm_nonneg _) h2

section Omega

variable {sh : COstLShape} (data : COstLData sh) {A : ℕ}
  (B : Fin data.count → ℕ) (hist : ∀ ι, CUpHistory A (B ι))
  (p : Fin data.count → Prop) [DecidablePred p]

/-- The integrated lower mean of the copies is the integrated lower mean of the histories. -/
theorem brl_lowerMean_eq (a : ℕ → ℕ) (ε N : ℝ) (F : Fin sh.ng → Fin sh.nS → COstRFactors) :
    brlLowerMean a sh.g₀ ε N (fun κ : costmCp A sh => κ.2.1) (brlVertexF F)
        (costmMass data B hist p) (costmArg data B hist) =
      ∑ ι, (if p ι then data.mass ι else 0) * (hist ι).mean (fun b pairs =>
        cupLowerMean (costlT ε N) (data.datum ι).step (data.datum ι).P
          (fun i j => costrLowerValue a sh.g₀ ε N i (F i j)) ((hist ι).point b pairs)) := by
  unfold brlLowerMean
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [← costm_mass_sum_inner]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  unfold cupLowerMean
  congr 2
  funext t
  rw [brl_vertex_prod]
  rfl

end Omega

end GelfondSarnak.LocalLaws
