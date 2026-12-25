import GelfondSarnak.PisotNumeration.CUpUSteps

/-!
# The causal choice of the steps of c:upper-tree

Paper: c:upper-tree, "The tree": `D_o = 1`, `A_o = R₀`, `A_u = D_u`, `D_v = A_u l_v`,
the multiplier `l_v` chosen from the data and the internal variables `x_z`, `z ∈ B_u`, only.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Parameters GelfondSarnak.Targets
open scoped BigOperators
open Classical

/-- The scale required of the step of a node: its own `ν` if it is internal, the leaf scale
otherwise. -/
def CUpUPar.tau (p : CUpUPar) (τL : Fin p.K → ℝ) (i : Fin p.n) : ℝ :=
  if h : i.val < p.P then p.nuI (i.val + 1)
  else τL ⟨i.val - p.P, by have := i.isLt; have := p.n_eq; omega⟩

namespace CUpUDat

variable {p : CUpUPar} {dstar : ℕ} (D : CUpUDat p dstar) (τL : Fin p.K → ℝ)

/-- The ranges of the internal variables, by creation number. -/
def Xr (c : Fin (p.P + 1)) : ℕ :=
  max 1 (if c.val = 0 then ⌊D.N ^ 2⌋₊ else ⌊D.N ^ (2 * p.nuI c.val)⌋₊)

theorem Xr_pos (c : Fin (p.P + 1)) : 0 < D.Xr c := by unfold Xr; omega

instance (c : Fin (p.P + 1)) : Nonempty (Fin (D.Xr c)) := ⟨⟨0, D.Xr_pos c⟩⟩

/-- The internal variables. -/
abbrev IntV := (c : Fin (p.P + 1)) → Fin (D.Xr c)

/-- The value `x_c ∈ [1, X_c]` of an internal variable (zero beyond the tree). -/
def xv (ι0 : D.IntV) (c : ℕ) : ℤ :=
  if h : c < p.P + 1 then ((ι0 ⟨c, h⟩).val : ℤ) + 1 else 0

/-- The order of a processed node. -/
abbrev ordR (u : Fin p.P) : ℕ := (p.recd u).node.order

/-- The padded coefficient count of a processed node. -/
abbrev cnt (u : Fin p.P) : ℕ := coefficientCount (p.d * p.nS + 1) (p.pend u) p.s (ordR u)

/-- The padded position polynomials `w_m A^k Φ_{g j, k}(z_p + ∑ steps · X)`. -/
def posPoly {m : ℕ} (g : Fin p.ng) (k : ℕ) (A zp : ℝ) (steps : Fin (1 + m) → ℝ)
    (w : Fin p.d → ℝ) (q : Fin (p.d * p.nS + 1)) : MvPolynomial (Fin (1 + m)) ℝ :=
  if h : q.val < p.d * p.nS then
    MvPolynomial.C (w (finProdFinEquiv.symm ⟨q.val, h⟩).1) *
      formalDerivativePolynomial (D.P g (finProdFinEquiv.symm ⟨q.val, h⟩).2) k A zp steps
  else 0

/-- The listed coefficients at a processed node for the child `i`. -/
def coefs (i : Fin p.n) (u : Fin p.P) (A zp : ℝ) (steps : Fin (1 + p.pend u) → ℝ) :
    Fin (cnt u) → ℝ :=
  formalCoefficientList (p.recd_order u).2.le
    (fun q => D.posPoly (D.grp (D.rep i)) (ordR u) A zp steps (D.v (D.rep i)) q)

/-- Paper: c:adaptive-return and c:inherited-leading at a root child. -/
def SpecRoot (i : Fin p.n) (l : ℕ) : Prop :=
  1 ≤ l ∧ (l : ℝ) ≤ D.N ∧
    CUpAdaptiveReturn p.s (D.v (D.rep i))
      (fun _ : Fin 1 => (D.R₀ : ℝ) ^ p.s * D.Cl (D.grp (D.rep i))) D.N
      (nodeGamma (p.lam / 2 ^ p.s) 1 p.d p.s) l ∧
    CUpInheritedLeading p.d p.s D.N (p.tau τL i) D.αC ((D.R₀ : ℤ) * l)

/-- Paper: c:adaptive-return and c:inherited-leading at a child of a processed node. -/
def SpecNon (i : Fin p.n) (u : Fin p.P) (A : ℤ) (zp : ℝ) (steps : Fin (1 + p.pend u) → ℝ)
    (l : ℕ) : Prop :=
  1 ≤ l ∧ (l : ℝ) ≤ D.N ^ p.nuI (u.val + 1) ∧
    (∀ j, circleNorm (D.coefs i u A zp steps j * (l : ℝ) ^ ordR u) ≤
      D.N ^ (-nodeGamma (p.lam / 2 ^ p.s) (p.nuI (u.val + 1)) (cnt u) (ordR u))) ∧
    CUpInheritedLeading p.d p.s D.N (p.tau τL i) D.αC (A * l)

/-- The multiplier of a root child. -/
def lroot (i : Fin p.n) : ℕ :=
  if h : ∃ l, D.SpecRoot τL i l then Classical.choose h else 1

/-- The multiplier of a child of a processed node, from its inputs. -/
def lnon (i : Fin p.n) (u : Fin p.P) (A : ℤ) (zp : ℝ) (steps : Fin (1 + p.pend u) → ℝ) : ℕ :=
  if h : ∃ l, D.SpecNon τL i u A zp steps l then Classical.choose h else 1

/-- The fixed part `z_p = x_o + ∑_{m < u} D_m x_m` before a processed node. -/
def zpt (prev : ℕ → ℤ) (ι0 : D.IntV) (u : Fin p.P) : ℝ :=
  (D.xv ι0 0 : ℝ) + ∑ m : Fin u.val, (prev m.val : ℝ) * (D.xv ι0 (m.val + 1) : ℝ)

/-- The steps of the formal input `(t', X_w)`: `d_st` and the pending steps. -/
def stepsAt (prev : ℕ → ℤ) (u : Fin p.P) : Fin (1 + p.pend u) → ℝ :=
  fun q => if q.val = 0 then (D.dst : ℝ) else (prev (u.val + q.val) : ℝ)

theorem parU_lt (i : Fin p.n) (hp : p.par i ≠ 0) : p.par i - 1 < p.P := by
  have := p.par_le_P i; omega

/-- The step of a child of the processed node `u`. -/
def nonStep (i : Fin p.n) (u : Fin p.P) (prev : ℕ → ℤ) (ι0 : D.IntV) : ℤ :=
  prev u.val * D.lnon τL i u (prev u.val) (D.zpt prev ι0 u) (D.stepsAt prev u)

/-- One step of the causal recursion. -/
def newStep (i : Fin p.n) (prev : ℕ → ℤ) (ι0 : D.IntV) : ℤ :=
  if hp : p.par i = 0 then (D.R₀ : ℤ) * D.lroot τL i
  else D.nonStep τL i ⟨p.par i - 1, parU_lt i hp⟩ prev ι0

theorem newStep_child (i : Fin p.n) (u : Fin p.P) (hp : p.par i = u.val + 1) (prev : ℕ → ℤ)
    (ι0 : D.IntV) : D.newStep τL i prev ι0 = D.nonStep τL i u prev ι0 := by
  unfold newStep
  rw [dif_neg (by omega)]
  congr 1
  exact Fin.ext (by simp only; omega)

/-- The steps, by node index (creation number minus one). -/
def stepN (ι0 : D.IntV) : ℕ → ℤ
  | i => if h : i < p.n then
      D.newStep τL ⟨i, h⟩ (fun j => if _hj : j < i then stepN ι0 j else 0) ι0
    else 0
termination_by i => i
decreasing_by exact _hj

theorem stepN_eq (ι0 : D.IntV) (i : Fin p.n) :
    D.stepN τL ι0 i.val =
      D.newStep τL i (fun j => if j < i.val then D.stepN τL ι0 j else 0) ι0 := by
  rw [stepN, dif_pos i.isLt]
  congr 1

/-- The actual step `D_i` of a nonroot node. -/
def Dn (ι0 : D.IntV) (i : Fin p.n) : ℤ := D.stepN τL ι0 i.val

theorem zpt_congr {prev prev' : ℕ → ℤ} (ι0 : D.IntV) (u : Fin p.P)
    (h : ∀ j, j < u.val → prev j = prev' j) : D.zpt prev ι0 u = D.zpt prev' ι0 u := by
  unfold zpt
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  rw [h m.val m.isLt]

theorem stepsAt_congr {prev prev' : ℕ → ℤ} (u : Fin p.P)
    (h : ∀ j, u.val < j → j ≤ u.val + p.pend u → prev j = prev' j) :
    D.stepsAt prev u = D.stepsAt prev' u := by
  funext q
  unfold stepsAt
  by_cases hq : q.val = 0
  · simp [hq]
  · simp only [hq, if_false]
    rw [h _ (by omega) (by have := q.isLt; omega)]

/-- Paper: c:upper-tree. A root child has `D_v = R₀ l_v`. -/
theorem Dn_root (ι0 : D.IntV) (i : Fin p.n) (hp : p.par i = 0) :
    D.Dn τL ι0 i = (D.R₀ : ℤ) * D.lroot τL i := by
  unfold Dn
  rw [stepN_eq, newStep, dif_pos hp]

/-- Paper: c:upper-tree. A child of a processed node `u` has `D_v = D_u l_v`, with `l_v`
read from `D_u`, the fixed part and the pending steps. -/
theorem Dn_child (ι0 : D.IntV) (i : Fin p.n) (u : Fin p.P) (hp : p.par i = u.val + 1) :
    D.Dn τL ι0 i = D.Dn τL ι0 (p.recNode u) *
      D.lnon τL i u (D.Dn τL ι0 (p.recNode u)) (D.zpt (D.stepN τL ι0) ι0 u)
        (D.stepsAt (D.stepN τL ι0) u) := by
  have hafter := p.child_after u i hp
  unfold Dn
  rw [stepN_eq, D.newStep_child τL i u hp, nonStep]
  have hlt : u.val < i.val := by omega
  have hA : (if u.val < i.val then D.stepN τL ι0 u.val else 0) = D.stepN τL ι0 u.val := by
    simp [hlt]
  rw [hA, D.zpt_congr ι0 u (prev' := D.stepN τL ι0) (fun j hj => by simp [show j < i.val by omega]),
    D.stepsAt_congr u (prev' := D.stepN τL ι0) (fun j _ hj => by simp [show j < i.val by omega])]
  rfl

end CUpUDat

end GelfondSarnak.PisotNumeration
