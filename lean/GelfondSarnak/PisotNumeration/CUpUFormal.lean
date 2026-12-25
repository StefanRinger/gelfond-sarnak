import GelfondSarnak.PisotNumeration.CUpUSubtree
import GelfondSarnak.PisotNumeration.CUpTaylor
import GelfondSarnak.Local.FormalEvaluation

/-!
# The formal input at a processed node of c:upper-tree

Paper: c:upper-tree, c:adaptive-return. At a processed node `u` of order `k` the polynomial
`A_u^k Φ_{ι,k}(z_p + d_st t' + ∑_{w ∈ W_u} D_w X_w)` evaluated at `t' = t`, `X_w = T_w` is
`D_u^k Φ_{ι,k}(z(u) + d_st t)`; its padded coefficients are returned by `l_v`, which gives
the new term of the Taylor propagation at the representative coordinate of the child.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Parameters GelfondSarnak.Targets Filter Polynomial
open scoped BigOperators
open Classical

theorem cupU_dividedDerivative_eq (P : ℝ[X]) (k : ℕ) : dividedDerivative P k = hasseDeriv k P := by
  have h := congrArg (fun F => F P) (factorial_smul_hasseDeriv (R := ℝ) (k := k))
  simp only [LinearMap.smul_apply] at h
  unfold dividedDerivative
  rw [← h, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

theorem cupU_hasse_top {s : ℕ} (P : ℝ[X]) (hP : P.natDegree ≤ s) (x : ℝ) :
    (hasseDeriv s P).eval x = P.coeff s := by
  have hdeg : (hasseDeriv s P).natDegree ≤ 0 := (natDegree_hasseDeriv_le P s).trans (by omega)
  rw [eq_C_of_natDegree_le_zero hdeg, eval_C, hasseDeriv_coeff]
  simp

theorem cupU_one_mulVec {d : ℕ} (w : Fin d → ℝ) :
    ((1 : Matrix (Fin d) (Fin d) ℤ).map (fun z : ℤ => (z : ℝ))).mulVec w = w := by
  rw [Matrix.map_one (fun z : ℤ => (z : ℝ)) Int.cast_zero Int.cast_one, Matrix.one_mulVec]

theorem cupU_one_entry {d : ℕ} (a b : Fin d) : |(((1 : Matrix (Fin d) (Fin d) ℤ) a b : ℤ) : ℝ)| ≤ 1 := by
  by_cases h : a = b
  · subst h; simp
  · simp [Matrix.one_apply_ne h]

namespace CUpUDat

variable {p : CUpUPar} {dstar : ℕ} (D : CUpUDat p dstar) (τL : Fin p.K → ℝ)

/-- The variables `(t', X_w)` of the formal input at a processed node, at actual values. -/
def varsAt (ι0 : D.IntV) (y : Fin p.K → ℤ) (u : Fin p.P) (t : ℤ) : Fin (1 + p.pend u) → ℤ :=
  fun q => if hq : q.val = 0 then t else
    D.Tv τL ι0 y ⟨u.val + q.val, by have := (p.frontier u).2.2.1; have := q.isLt; omega⟩

/-- Paper: c:upper-tree. The formal input evaluates to `z(u) + d_st t`. -/
theorem formal_point (ι0 : D.IntV) (y : Fin p.K → ℤ) (u : Fin p.P) (t : ℤ) :
    D.zpt (D.stepN τL ι0) ι0 u + ∑ q, D.stepsAt (D.stepN τL ι0) u q * (D.varsAt τL ι0 y u t q : ℝ) =
      (D.zO τL ι0 y (p.recNode u) : ℝ) + D.dst * t := by
  rw [D.zO_record τL ι0 y u, Fin.sum_univ_add, Fin.sum_univ_one]
  have h0 : D.stepsAt (D.stepN τL ι0) u (Fin.castAdd (p.pend u) 0) *
      (D.varsAt τL ι0 y u t (Fin.castAdd (p.pend u) 0) : ℝ) = D.dst * t := by
    simp [stepsAt, varsAt]
  rw [h0]
  have h1 : ∀ q : Fin (p.pend u), D.stepsAt (D.stepN τL ι0) u (Fin.natAdd 1 q) *
      (D.varsAt τL ι0 y u t (Fin.natAdd 1 q) : ℝ) =
      (D.Dn τL ι0 ⟨u.val + 1 + q.val, by
        have := (p.frontier u).2.2.1; have := q.isLt; omega⟩ : ℝ) *
        (D.Tv τL ι0 y ⟨u.val + 1 + q.val, by
          have := (p.frontier u).2.2.1; have := q.isLt; omega⟩ : ℝ) := by
    intro q
    have hlt : u.val + (1 + q.val) < p.n := by
      have := (p.frontier u).2.2.1; have := q.isLt; omega
    have hq : (1 + q.val = 0) ↔ False := ⟨fun h => by omega, False.elim⟩
    simp only [stepsAt, varsAt, Fin.val_natAdd, hq, if_false, dite_false]
    rw [stepN_eq_Dn _ _ _ _ hlt]
    have e1 : (⟨u.val + (1 + q.val), hlt⟩ : Fin p.n) = ⟨u.val + 1 + q.val, by omega⟩ :=
      Fin.ext (by simp only; omega)
    rw [e1]
  rw [Finset.sum_congr rfl (fun q _ => h1 q)]
  ring

end CUpUDat

end GelfondSarnak.PisotNumeration
