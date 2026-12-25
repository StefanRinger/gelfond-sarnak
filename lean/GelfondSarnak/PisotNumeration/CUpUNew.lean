import GelfondSarnak.PisotNumeration.CUpUFormal

/-!
# The new term on an edge of c:upper-tree

Paper: c:upper-tree, "Induction down a path": the new `j = k` term
`l_v^k D_u^k Φ_{ι,k}(z(u))` at a coordinate `q_b` of the child's band costs
`d ‖A_{b,b(v)}‖ b_u U^{s-k} N^{-γ_u}`, from the return c:adaptive-return at `b(v)`; at a root
child the only term is `D_v^s C_i`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Parameters GelfondSarnak.Targets Filter Polynomial
open scoped BigOperators
open Classical

namespace CUpUDat

variable {p : CUpUPar} {dstar : ℕ} (D : CUpUDat p dstar) (τL : Fin p.K → ℝ)

theorem posPoly_degree {m : ℕ} (g : Fin p.ng) (k : ℕ) (A zp : ℝ) (steps : Fin (1 + m) → ℝ)
    (w : Fin p.d → ℝ) (hP : ∀ g j, (D.P g j).natDegree ≤ p.s) (q : Fin (p.d * p.nS + 1)) :
    (D.posPoly g k A zp steps w q).totalDegree ≤ p.s - k := by
  unfold posPoly
  split_ifs
  · apply (MvPolynomial.totalDegree_mul _ _).trans
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact formalDerivativePolynomial_degree _ (hP _ _) _ _ _ _
  · simp

/-- The position of coordinate `m` and copy `j`. -/
def posOf (m : Fin p.d) (j : Fin p.nS) : Fin (p.d * p.nS + 1) :=
  Fin.castSucc (finProdFinEquiv (m, j))

theorem posPoly_posOf {k' : ℕ} (g : Fin p.ng) (k : ℕ) (A zp : ℝ) (steps : Fin (1 + k') → ℝ)
    (w : Fin p.d → ℝ) (m : Fin p.d) (j : Fin p.nS) :
    D.posPoly g k A zp steps w (posOf m j) =
      MvPolynomial.C (w m) * formalDerivativePolynomial (D.P g j) k A zp steps := by
  unfold posPoly posOf
  rw [dif_pos (show (Fin.castSucc (finProdFinEquiv (m, j))).val < p.d * p.nS from
    (finProdFinEquiv (m, j)).isLt)]
  have : (⟨(Fin.castSucc (finProdFinEquiv (m, j))).val, (finProdFinEquiv (m, j)).isLt⟩ :
      Fin (p.d * p.nS)) = finProdFinEquiv (m, j) := Fin.ext rfl
  rw [this, Equiv.symm_apply_apply]

/-- Paper: c:upper-tree, the new term at a child of a processed node. -/
theorem new_term (hN : 0 < D.N) (hR : p.ReturnsAt dstar τL D.N) (hroot : D.RootTests)
    (hrep : ∀ i, D.RepOK i (D.rep i)) (hP : ∀ g j, (D.P g j).natDegree ≤ p.s)
    (ι0 : D.IntV) (y : Fin p.K → ℤ) (t : ℤ) (u : Fin p.P) (v : Fin p.n)
    (hv : p.par v = u.val + 1) (b : D.ι) (hb : D.hypBand v b) (j : Fin p.nS) {U : ℝ}
    (hU : 1 ≤ U) (hz : ∀ q, |(D.varsAt τL ι0 y u t q : ℝ)| ≤ U) (m : Fin p.d) :
    circleNorm (((D.lnonAt τL ι0 v u : ℕ) : ℝ) ^ ordR u *
        ((D.Dn τL ι0 (p.recNode u) : ℝ) ^ ordR u *
          (hasseDeriv (ordR u) (D.P (D.grp b) j)).eval
            ((D.zO τL ι0 y (p.recNode u) : ℝ) + D.dst * t)) * D.v b m) ≤
      p.d * (D.CA * D.Q ^ D.C₀ * D.N ^ ((p.nd v).parentGamma / 20)) *
        (((1 + p.pend u + (p.s - ordR u)).choose (p.s - ordR u) : ℝ) * U ^ (p.s - ordR u) *
          D.N ^ (-nodeGamma (p.lam / 2 ^ p.s) (p.nuI (u.val + 1)) (cnt u) (ordR u))) := by
  set A := D.Dn τL ι0 (p.recNode u)
  set zp := D.zpt (D.stepN τL ι0) ι0 u
  set st := D.stepsAt (D.stepN τL ι0) u
  set l := D.lnonAt τL ι0 v u
  set γ' := nodeGamma (p.lam / 2 ^ p.s) (p.nuI (u.val + 1)) (cnt u) (ordR u)
  have hinh := D.Dn_inherited τL hR hroot ι0 (p.recNode u)
  rw [tau_recNode τL u] at hinh
  have hspec := D.lnon_spec τL hR v u hv A zp st hinh
  obtain ⟨hg, M, hM, hvb⟩ := hrep v b hb
  set w := D.v (D.rep v)
  set g := D.grp (D.rep v)
  have hgap : (0 : ℝ) ≤ D.N ^ (-γ') := Real.rpow_nonneg hN.le _
  have hall := formalCoefficientList_controls_all (p.recd_order u).2.le
    (fun q => D.posPoly g (ordR u) A zp st w q)
    (fun q => D.posPoly_degree g (ordR u) A zp st w hP q) hgap hspec.2.2.1
  set Xv : ℝ := (l : ℝ) ^ ordR u * ((A : ℝ) ^ ordR u * (hasseDeriv (ordR u) (D.P g j)).eval
    ((D.zO τL ι0 y (p.recNode u) : ℝ) + D.dst * t))
  have hX : ∀ m', circleNorm (Xv * w m') ≤
      ((1 + p.pend u + (p.s - ordR u)).choose (p.s - ordR u) : ℝ) * U ^ (p.s - ordR u) *
        D.N ^ (-γ') := by
    intro m'
    have heval := Local.formal_return_eval_le (D.posPoly g (ordR u) A zp st w (posOf m' j))
      (D.posPoly_degree g (ordR u) A zp st w hP _) (D.varsAt τL ι0 y u t) hU hgap hz
      (hall (posOf m' j))
    rw [posPoly_posOf, MvPolynomial.eval_mul, MvPolynomial.eval_C,
      formalDerivativePolynomial_eval, cupU_dividedDerivative_eq, D.formal_point] at heval
    calc circleNorm (Xv * w m') = circleNorm (w m' * ((A : ℝ) ^ ordR u *
          (hasseDeriv (ordR u) (D.P g j)).eval ((D.zO τL ι0 y (p.recNode u) : ℝ) + D.dst * t)) *
          (l : ℝ) ^ ordR u) := by simp only [Xv]; ring_nf
      _ ≤ _ := heval
  have hmat := cup_circleNorm_matrix_le M hM Xv w hX m
  rw [hvb, hg]
  calc circleNorm ((l : ℝ) ^ ordR u * ((A : ℝ) ^ ordR u * (hasseDeriv (ordR u) (D.P g j)).eval
        ((D.zO τL ι0 y (p.recNode u) : ℝ) + D.dst * t)) * (M.map (fun z : ℤ => (z : ℝ))).mulVec w m)
      = circleNorm (Xv * (M.map (fun z : ℤ => (z : ℝ))).mulVec w m) := rfl
    _ ≤ _ := hmat
    _ = _ := by ring

/-- Paper: c:upper-tree, the only term at a root child: `D_v^s C_i` at `q_b`. -/
theorem root_term (hR : p.ReturnsAt dstar τL D.N) (hroot : D.RootTests)
    (hrep : ∀ i, D.RepOK i (D.rep i))
    (hP : ∀ g j, (D.P g j).natDegree ≤ p.s ∧ (D.P g j).coeff p.s = D.Cl g)
    (ι0 : D.IntV) (v : Fin p.n) (hv : p.par v = 0) (b : D.ι) (hb : D.hypBand v b)
    (j : Fin p.nS) (z : ℝ) (m : Fin p.d) :
    circleNorm ((D.Dn τL ι0 v : ℝ) ^ p.s * (hasseDeriv p.s (D.P (D.grp b) j)).eval z * D.v b m) ≤
      p.d * (D.CA * D.Q ^ D.C₀ * D.N ^ ((p.nd v).parentGamma / 20)) *
        D.N ^ (-nodeGamma (p.lam / 2 ^ p.s) 1 p.d p.s) := by
  have hspec := D.lroot_spec τL hR hroot v hv
  obtain ⟨hg, M, hM, hvb⟩ := hrep v b hb
  set w := D.v (D.rep v)
  set Xv : ℝ := (D.Dn τL ι0 v : ℝ) ^ p.s * D.Cl (D.grp (D.rep v))
  have hX : ∀ m', circleNorm (Xv * w m') ≤ D.N ^ (-nodeGamma (p.lam / 2 ^ p.s) 1 p.d p.s) := by
    intro m'
    have h := hspec.2.2.1 0 m'
    calc circleNorm (Xv * w m') = circleNorm ((D.R₀ : ℝ) ^ p.s * D.Cl (D.grp (D.rep v)) *
          (D.lroot τL v : ℝ) ^ p.s * w m') := by
          simp only [Xv]; rw [D.Dn_root τL ι0 v hv]; push_cast; ring_nf
      _ ≤ _ := h
  have hmat := cup_circleNorm_matrix_le M hM Xv w hX m
  rw [hvb, cupU_hasse_top _ (hP _ _).1, (hP _ _).2, hg]
  calc circleNorm ((D.Dn τL ι0 v : ℝ) ^ p.s * D.Cl (D.grp (D.rep v)) *
        (M.map (fun z : ℤ => (z : ℝ))).mulVec w m)
      = circleNorm (Xv * (M.map (fun z : ℤ => (z : ℝ))).mulVec w m) := rfl
    _ ≤ _ := hmat
    _ = _ := by ring

end CUpUDat

end GelfondSarnak.PisotNumeration
