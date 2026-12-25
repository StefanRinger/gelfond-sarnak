import GelfondSarnak.SpectralGap.Interface
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.Separable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Eigenvector coordinates of an irreducible incidence matrix

Paper: e:analytic. An irreducible incidence polynomial has `d` distinct complex roots. The
right eigenvectors form a basis; its coordinates `ξ_α` diagonalize the incidence matrix. The
root set is closed under conjugation, and the spectral projection onto the unstable roots maps
real vectors to real vectors, so it is a real matrix.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open Polynomial Matrix
open scoped BigOperators ComplexConjugate

variable {d : ℕ} (σ : Substitution (Fin d))

/-- The roots of the incidence polynomial as an index type. -/
abbrev GapRoot := {α : ℂ // α ∈ incidenceRoots σ}

theorem gap_complexIncidence_eq :
    complexIncidence σ = (rationalIncidence σ).map (algebraMap ℚ ℂ) := by
  ext i j; simp [complexIncidence, rationalIncidence]

theorem gap_charpoly_map :
    (complexIncidence σ).charpoly = (rationalIncidence σ).charpoly.map (algebraMap ℚ ℂ) := by
  rw [gap_complexIncidence_eq, Matrix.charpoly_map]

theorem gap_mem_roots {α : ℂ} :
    α ∈ incidenceRoots σ ↔ (Matrix.scalar (Fin d) α - complexIncidence σ).det = 0 := by
  rw [incidenceRoots, Multiset.mem_toFinset, Polynomial.mem_roots
    (Matrix.charpoly_monic _).ne_zero, Polynomial.IsRoot, Matrix.eval_charpoly]

theorem gap_card_roots (hirr : IrreducibleIncidence σ) : (incidenceRoots σ).card = d := by
  have hsep : (complexIncidence σ).charpoly.Separable := by
    rw [gap_charpoly_map]; exact (Irreducible.separable hirr).map
  rw [incidenceRoots, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
    IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem gap_card_root (hirr : IrreducibleIncidence σ) : Fintype.card (GapRoot σ) = d := by
  rw [Fintype.card_coe, gap_card_roots σ hirr]

theorem gap_conj_mem {α : ℂ} (hα : α ∈ incidenceRoots σ) : conj α ∈ incidenceRoots σ := by
  rw [gap_mem_roots] at hα ⊢
  have h := congrArg (starRingEnd ℂ) hα
  rw [map_zero, RingHom.map_det] at h
  convert h using 2
  ext i j
  simp [complexIncidence, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.sub_apply]
  split_ifs <;> simp

theorem gap_zero_not_mem (hd : 2 ≤ d) (hirr : IrreducibleIncidence σ) :
    (0 : ℂ) ∉ incidenceRoots σ := by
  intro h0
  rw [incidenceRoots, Multiset.mem_toFinset, Polynomial.mem_roots
    (Matrix.charpoly_monic _).ne_zero, gap_charpoly_map, Polynomial.IsRoot,
    Polynomial.eval_map, Polynomial.eval₂_at_zero] at h0
  have h1 : ((rationalIncidence σ).charpoly).coeff 0 = 0 :=
    (map_eq_zero_iff _ (algebraMap ℚ ℂ).injective).1 h0
  have hdvd : X ∣ (rationalIncidence σ).charpoly := Polynomial.X_dvd_iff.2 h1
  obtain ⟨q, hq⟩ := hdvd
  have hirr' := hirr
  rw [IrreducibleIncidence, hq] at hirr'
  rcases hirr'.isUnit_or_isUnit rfl with hX | hu
  · exact Polynomial.not_isUnit_X hX
  · have hdeg := congrArg Polynomial.natDegree hq
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (hu.ne_zero), Polynomial.natDegree_X,
      Polynomial.natDegree_eq_zero_of_isUnit hu, Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin] at hdeg
    omega

theorem gap_exists_eigvec (α : GapRoot σ) :
    ∃ v : Fin d → ℂ, v ≠ 0 ∧ complexIncidence σ *ᵥ v = (α : ℂ) • v := by
  have h := (gap_mem_roots σ).1 α.2
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  refine ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero] at hMv
  rw [← hMv]
  simp [Matrix.scalar_apply, Matrix.mulVec_smul]

/-- A right eigenvector for each root. -/
def gapEigvec (α : GapRoot σ) : Fin d → ℂ := Classical.choose (gap_exists_eigvec σ α)

theorem gapEigvec_ne (α : GapRoot σ) : gapEigvec σ α ≠ 0 :=
  (Classical.choose_spec (gap_exists_eigvec σ α)).1

theorem gapEigvec_spec (α : GapRoot σ) :
    complexIncidence σ *ᵥ gapEigvec σ α = (α : ℂ) • gapEigvec σ α :=
  (Classical.choose_spec (gap_exists_eigvec σ α)).2

/-- The eigenvector basis of `ℂ^d`. -/
def gapEigBasis (hirr : IrreducibleIncidence σ) : Module.Basis (GapRoot σ) ℂ (Fin d → ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank' (gapEigvec σ)
    (Module.End.eigenvectors_linearIndependent' (Matrix.toLin' (complexIncidence σ))
      (fun α : GapRoot σ => (α : ℂ)) Subtype.coe_injective (gapEigvec σ) fun α =>
        ⟨Module.End.mem_eigenspace_iff.2 (by simpa using gapEigvec_spec σ α), gapEigvec_ne σ α⟩)
    (by rw [gap_card_root σ hirr, Module.finrank_fin_fun])

variable {σ}

theorem gapEigBasis_apply (hirr : IrreducibleIncidence σ) (α : GapRoot σ) :
    gapEigBasis σ hirr α = gapEigvec σ α := by
  simp [gapEigBasis, coe_basisOfLinearIndependentOfCardEqFinrank']

/-- The eigenvector coordinates `ξ_α`. -/
def gapXi (hirr : IrreducibleIncidence σ) (α : GapRoot σ) (x : Fin d → ℂ) : ℂ :=
  (gapEigBasis σ hirr).repr x α

theorem gapXi_add (hirr : IrreducibleIncidence σ) (α : GapRoot σ) (x y : Fin d → ℂ) :
    gapXi hirr α (x + y) = gapXi hirr α x + gapXi hirr α y := by simp [gapXi]

theorem gapXi_smul (hirr : IrreducibleIncidence σ) (α : GapRoot σ) (c : ℂ) (x : Fin d → ℂ) :
    gapXi hirr α (c • x) = c * gapXi hirr α x := by simp [gapXi]

theorem gapXi_sum (hirr : IrreducibleIncidence σ) (x : Fin d → ℂ) :
    x = ∑ α, gapXi hirr α x • gapEigvec σ α := by
  conv_lhs => rw [← (gapEigBasis σ hirr).sum_repr x]
  simp [gapXi, gapEigBasis_apply]

theorem gapXi_eigvec (hirr : IrreducibleIncidence σ) (α β : GapRoot σ) :
    gapXi hirr β (gapEigvec σ α) = if β = α then 1 else 0 := by
  rw [gapXi, ← gapEigBasis_apply hirr, Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs with h1 h2 h2 <;> simp_all

theorem gapXi_mul (hirr : IrreducibleIncidence σ) (α : GapRoot σ) (x : Fin d → ℂ) :
    gapXi hirr α (complexIncidence σ *ᵥ x) = (α : ℂ) * gapXi hirr α x := by
  conv_lhs => rw [gapXi_sum hirr x]
  rw [Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul, gapEigvec_spec, smul_smul]
  have : ∀ β : GapRoot σ, gapXi hirr α ((gapXi hirr β x * (β : ℂ)) • gapEigvec σ β) =
      if α = β then (gapXi hirr β x * (β : ℂ)) else 0 := by
    intro β; rw [gapXi_smul, gapXi_eigvec]; split_ifs <;> simp
  rw [show gapXi hirr α (∑ β, (gapXi hirr β x * (β : ℂ)) • gapEigvec σ β) =
      ∑ β, gapXi hirr α ((gapXi hirr β x * (β : ℂ)) • gapEigvec σ β) by
    simp [gapXi, map_sum]]
  simp only [this, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

theorem gapXi_pow (hirr : IrreducibleIncidence σ) (α : GapRoot σ) (n : ℕ) (x : Fin d → ℂ) :
    gapXi hirr α ((complexIncidence σ ^ n) *ᵥ x) = (α : ℂ) ^ n * gapXi hirr α x := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, gapXi_mul, ih]; ring

theorem gapXi_of_eig (hirr : IrreducibleIncidence σ) {w : Fin d → ℂ} {l : ℂ}
    (hw : complexIncidence σ *ᵥ w = l • w) (β : GapRoot σ) (hβ : (β : ℂ) ≠ l) :
    gapXi hirr β w = 0 := by
  have h := gapXi_mul hirr β w
  rw [hw, gapXi_smul] at h
  have : ((β : ℂ) - l) * gapXi hirr β w = 0 := by linear_combination -h
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hβ)

/-- Pairing with a row in eigenvector coordinates. -/
theorem gap_dot_eq (hirr : IrreducibleIncidence σ) (k x : Fin d → ℂ) :
    k ⬝ᵥ x = ∑ α, gapXi hirr α x * (k ⬝ᵥ gapEigvec σ α) := by
  conv_lhs => rw [gapXi_sum hirr x]
  rw [dotProduct_sum]
  simp [dotProduct_smul, smul_eq_mul]

end GelfondSarnak.Spectral
