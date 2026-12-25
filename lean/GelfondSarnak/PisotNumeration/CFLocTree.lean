import GelfondSarnak.PisotNumeration.CFLocUnit
import GelfondSarnak.PisotNumeration.CLocTreeHyp

/-!
# The centred lower factors at the cube vertices of the upper tree

Paper, c:pisot-local (proof): after Lemma c:upper-tree the remaining arguments are
`P_ij(z_σ + d_st t)` at the cube vertices `z_σ`; for the lower elimination these are copies
`κ = (σ, i, j)` of group `i` (`clocCp`), with the data measure `clocΩmass` The
conjugation of the vertex `σ` is absorbed into the factors of the copy: the discarded and
central functions are conjugated, the transition entry is real and unchanged (`cflocVertexF`).

* `cfloc_lowerValue_vertex`: `cupConj σ` of a centred lower value is the lower value of the
  vertex factors;
* `cfloc_lowerValue_norm_le`: centred lower values are bounded by one;
* `cfloc_lowerMean_eq`: the integrated lower mean of the vertex copies is the integrated lower
  mean of the histories.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak GelfondSarnak.Pisot GelfondSarnak.Automata
open scoped ComplexConjugate

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {Q : Type} [Fintype Q] [DecidableEq Q]
  {Nm : Automaton (⌊β⌋₊ + 1) Q}

/-- The factors of a copy at a vertex of odd parity: conjugated discarded and central functions,
the same entry. -/
def cflocConjF {nτ : ℕ} (F : CFLocFactors nτ Q) : CFLocFactors nτ Q where
  disc := fun r w => conj (F.disc r w)
  cent := fun ws z => conj (F.cent ws z)
  ent := F.ent

open Classical in
/-- The factors of the copy `(σ, i, j)`. -/
def cflocVertexF {nτ A : ℕ} (σ : Fin A → Bool) (F : CFLocFactors nτ Q) : CFLocFactors nτ Q :=
  if Odd (Finset.univ.filter fun k => σ k = true).card then cflocConjF F else F

theorem cflocVertexF_ent {nτ A : ℕ} (σ : Fin A → Bool) (F : CFLocFactors nτ Q) :
    (cflocVertexF σ F).ent = F.ent := by
  unfold cflocVertexF; split_ifs <;> rfl

theorem cflocVertexF_zero {nτ A : ℕ} (F : CFLocFactors nτ Q) :
    cflocVertexF (A := A) (fun _ => false) F = F := by
  unfold cflocVertexF
  simp

theorem cflocVertexF_bounded {nτ A : ℕ} (σ : Fin A → Bool) {F : CFLocFactors nτ Q}
    (hF : F.Bounded) : (cflocVertexF σ F).Bounded := by
  unfold cflocVertexF; split_ifs
  · exact ⟨fun r w => by simpa [cflocConjF] using hF.1 r w,
      fun ws z => by simpa [cflocConjF] using hF.2 ws z⟩
  · exact hF

theorem cfloc_lowerValue_conj (c : Fld β) (Fr : PisotFrame Nm β) {ng nτ : ℕ} (g₀ : Fin ng)
    (ε N : ℝ) (τ : Fin nτ → ℕ) (D₁ L : ℕ) (i : Fin ng) (F : CFLocFactors nτ Q) (v : ℝ) :
    conj (cflocLowerValue c Fr g₀ ε N τ D₁ L i F v) =
      cflocLowerValue c Fr g₀ ε N τ D₁ L i (cflocConjF F) v := by
  unfold cflocLowerValue cflocConjF
  simp only [map_mul, map_prod]
  congr 1
  split_ifs
  · unfold cflocEntry
    rw [Complex.conj_ofReal]
  · simp

theorem cfloc_lowerValue_vertex (c : Fld β) (Fr : PisotFrame Nm β) {ng nτ A : ℕ} (g₀ : Fin ng)
    (ε N : ℝ) (τ : Fin nτ → ℕ) (D₁ L : ℕ) (i : Fin ng) (σ : Fin A → Bool)
    (F : CFLocFactors nτ Q) (v : ℝ) :
    cupConj σ (cflocLowerValue c Fr g₀ ε N τ D₁ L i F v) =
      cflocLowerValue c Fr g₀ ε N τ D₁ L i (cflocVertexF σ F) v := by
  unfold cupConj cflocVertexF
  split_ifs
  · exact cfloc_lowerValue_conj c Fr g₀ ε N τ D₁ L i F v
  · rfl

theorem cfloc_lowerValue_norm_le (c : Fld β) (Fr : PisotFrame Nm β) {ng nτ : ℕ} (g₀ : Fin ng)
    (ε N : ℝ) (τ : Fin nτ → ℕ) (D₁ L : ℕ) (i : Fin ng) {F : CFLocFactors nτ Q}
    (hF : F.Bounded) (v : ℝ) : ‖cflocLowerValue c Fr g₀ ε N τ D₁ L i F v‖ ≤ 1 := by
  rw [cfloc_lowerValue_eq, norm_mul]
  have h1 := cloc_lowerValue_norm_le c g₀ ε N τ D₁ L i (F := F.sc) hF v
  have h2 : ‖(if i = g₀ then cflocEntry c Fr ε N F.ent v else 1)‖ ≤ 1 := by
    split_ifs
    · exact cfloc_entry_norm_le c Fr ε N F.ent v
    · simp
  calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

section Omega

variable {sh : CSampLocalShape β} (data : CSampLocalData sh) {A : ℕ}
  (B : Fin data.count → ℕ) (hist : ∀ ι, CUpHistory A (B ι))
  (p : Fin data.count → Prop) [DecidablePred p]

/-- The integrated centred lower mean of the vertex copies is the integrated lower mean of the
histories. -/
theorem cfloc_lowerMean_eq (c : Fld β) (Fr : PisotFrame Nm β) (ε N : ℝ) {nτ : ℕ}
    (τ : Fin nτ → ℕ) (D₁ L : ℕ) (F : Fin sh.ng → Fin sh.nS → CFLocFactors nτ Q) :
    cflocLowerMean c Fr sh.g₀ ε N τ D₁ L (fun κ : clocCp A sh => κ.2.1)
        (fun κ => cflocVertexF κ.1 (F κ.2.1 κ.2.2)) (clocΩmass data B hist p)
        (clocΩarg data B hist) =
      ∑ ι, (if p ι then data.mass ι else 0) * (hist ι).mean (fun b pairs =>
        cupLowerMean (csampT β ε N) (data.datum ι).step (data.datum ι).P
          (fun i j => cflocLowerValue c Fr sh.g₀ ε N τ D₁ L i (F i j))
          ((hist ι).point b pairs)) := by
  unfold cflocLowerMean
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [← clocΩmass_sum_inner]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  unfold cupLowerMean
  congr 2
  funext t
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun σ _ => ?_
  rw [cloc_cupConj_prod, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [cloc_cupConj_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [cfloc_lowerValue_vertex]
  rfl

end Omega

end GelfondSarnak.PisotNumeration
