import GelfondSarnak.PisotNumeration.CUpUSpec
import GelfondSarnak.Local.SubtreeFrontier
import GelfondSarnak.Local.SubtreeBounds
import GelfondSarnak.Local.FiniteListSums

/-!
# Subtree values and origins of c:upper-tree

Paper: c:upper-tree, "Insertion and linearization". With inputs `x_u` (internal) and leaf
values `y_e` (here arbitrary integers, for the robust ranges) the inserted point is
`X' = x_o + ∑_u D_u x_u + ∑_e D_e y_e`; `T_v = x_v + ∑_w l_w T_w` is the subtree value and
`z(v) = X' - D_v T_v` the point with subtree `v` omitted. On an edge
`z(v) = z(u) + D_u (x_u + ∑_{w ≠ v} l_w T_w)`, and at a processed node `u`
`z(u) = ∑_{z ∈ B_u} D_z x_z + ∑_{w ∈ W_u} D_w T_w`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Parameters GelfondSarnak.Targets Filter
open scoped BigOperators
open Classical

theorem cupU_sum_range' (f : ℕ → ℤ) (k m : ℕ) :
    ((List.range' k m).map f).sum = ∑ q : Fin m, f (k + q.val) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [List.range'_succ, List.map_cons, List.sum_cons, ih, Fin.sum_univ_succ]
    simp only [Fin.val_zero, add_zero, Fin.val_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro q _
    congr 1
    omega

theorem cupU_sum_fin_lt {n : ℕ} (k : ℕ) (hk : k ≤ n) (f : ℕ → ℤ) :
    (∑ i : Fin n, if i.val < k then f i.val else 0) = ∑ m : Fin k, f m.val := by
  have h := Local.sum_fin_interval (n := n) (k := 0) (m := k) (by omega) f
  rw [cupU_sum_range'] at h
  simpa using h

namespace CUpUDat

variable {p : CUpUPar} {dstar : ℕ} (D : CUpUDat p dstar) (τL : Fin p.K → ℝ)

theorem lroot_pos (i : Fin p.n) : 1 ≤ D.lroot τL i := by
  unfold lroot; split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact le_rfl

theorem lnon_pos (i : Fin p.n) (u : Fin p.P) (A : ℤ) (zp : ℝ) (st : Fin (1 + p.pend u) → ℝ) :
    1 ≤ D.lnon τL i u A zp st := by
  unfold lnon; split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact le_rfl

/-- The multiplier of a child of a processed node, at the actual inputs. -/
def lnonAt (ι0 : D.IntV) (i : Fin p.n) (u : Fin p.P) : ℕ :=
  D.lnon τL i u (D.Dn τL ι0 (p.recNode u)) (D.zpt (D.stepN τL ι0) ι0 u)
    (D.stepsAt (D.stepN τL ι0) u)

/-- The multiplier `D_v / A_u` of a node (`A_o = 1` here: the root factor `R₀` is kept). -/
def mult (ι0 : D.IntV) (i : Fin p.n) : ℤ :=
  if hp : p.par i = 0 then D.Dn τL ι0 i
  else (D.lnonAt τL ι0 i ⟨p.par i - 1, parU_lt i hp⟩ : ℤ)

theorem mult_child (ι0 : D.IntV) (i : Fin p.n) (u : Fin p.P) (hp : p.par i = u.val + 1) :
    D.mult τL ι0 i = (D.lnonAt τL ι0 i u : ℤ) := by
  unfold mult
  rw [dif_neg (by omega)]
  congr 2
  exact Fin.ext (by simp only; omega)

theorem Dn_mult (ι0 : D.IntV) (a j : Fin p.n) (hj : p.par j = a.val + 1) :
    D.Dn τL ι0 j = D.Dn τL ι0 a * D.mult τL ι0 j := by
  have hp : p.par j ≠ 0 := by omega
  obtain ⟨u, hu, -⟩ := p.parent_record j hp
  have hua : p.recNode u = a := Fin.ext (by simp only [CUpUPar.recNode]; omega)
  rw [D.mult_child τL ι0 j u hu.symm, D.Dn_child τL ι0 j u hu.symm]
  simp only [lnonAt, hua]

/-- The inputs: internal variables and arbitrary leaf values. -/
def inp (ι0 : D.IntV) (y : Fin p.K → ℤ) (i : Fin p.n) : ℤ :=
  if h : i.val < p.P then D.xv ι0 (i.val + 1)
  else y ⟨i.val - p.P, by have := i.isLt; have := p.n_eq; omega⟩

theorem inp_leaf (ι0 : D.IntV) (y : Fin p.K → ℤ) (e : Fin p.K) :
    D.inp ι0 y (p.leafNode e) = y e := by
  unfold inp
  rw [dif_neg (by simp [CUpUPar.leafNode])]
  congr 1; apply Fin.ext; simp [CUpUPar.leafNode]

/-- The inserted point `X'`. -/
def Xp (ι0 : D.IntV) (y : Fin p.K → ℤ) : ℤ :=
  D.xv ι0 0 + ∑ i : Fin p.n, D.Dn τL ι0 i * D.inp ι0 y i

/-- The subtree value `T_v`. -/
def Tv (ι0 : D.IntV) (y : Fin p.K → ℤ) (i : Fin p.n) : ℤ :=
  Local.subtreeValue (fun j => p.par j) (D.mult τL ι0) (D.inp ι0 y) i

/-- The point `z(v)` with the subtree of `v` omitted. -/
def zO (ι0 : D.IntV) (y : Fin p.K → ℤ) (i : Fin p.n) : ℤ :=
  Local.subtreeOrigin (D.Xp τL ι0 y) (D.Dn τL ι0) (fun j => p.par j) (D.mult τL ι0)
    (D.inp ι0 y) i

theorem zO_eq (ι0 : D.IntV) (y : Fin p.K → ℤ) (i : Fin p.n) :
    D.zO τL ι0 y i = D.Xp τL ι0 y - D.Dn τL ι0 i * D.Tv τL ι0 y i := rfl

theorem Tv_leaf (ι0 : D.IntV) (y : Fin p.K → ℤ) (e : Fin p.K) :
    D.Tv τL ι0 y (p.leafNode e) = y e := by
  unfold Tv
  rw [Local.subtreeValue_leaf _ p.par_le _ _ _ (fun j => by
    have := p.par_le_P j; simp only [CUpUPar.leafNode]; omega), inp_leaf]

/-- Paper: c:upper-tree. The edge identity of the origins. -/
theorem zO_child (ι0 : D.IntV) (y : Fin p.K → ℤ) (a v : Fin p.n) (hv : p.par v = a.val + 1) :
    D.zO τL ι0 y v = D.zO τL ι0 y a + D.Dn τL ι0 a * (D.inp ι0 y a +
      ∑ j ∈ Finset.univ.erase v, if p.par j = a.val + 1 then
        D.mult τL ι0 j * D.Tv τL ι0 y j else 0) :=
  Local.subtreeOrigin_child _ _ _ p.par_le _ _ a v hv (D.Dn_mult τL ι0 a v hv)

/-- Paper: c:upper-tree. At a processed node `u`, the point with subtree `u` omitted is the
fixed part plus the pending subtrees. -/
theorem zO_record (ι0 : D.IntV) (y : Fin p.K → ℤ) (u : Fin p.P) :
    (D.zO τL ι0 y (p.recNode u) : ℝ) = D.zpt (D.stepN τL ι0) ι0 u +
      ∑ q : Fin (p.pend u), (D.Dn τL ι0 ⟨u.val + 1 + q.val, by
        have := (p.frontier u).2.2.1; have := q.isLt; omega⟩ : ℝ) *
        (D.Tv τL ι0 y ⟨u.val + 1 + q.val, by
          have := (p.frontier u).2.2.1; have := q.isLt; omega⟩ : ℝ) := by
  have hfr := p.frontier u
  have htr : D.Xp τL ι0 y =
      (D.xv ι0 0 + ∑ i : Fin p.n, if i.val < u.val then D.Dn τL ι0 i * D.inp ι0 y i else 0) +
        ∑ i : Fin p.n, if u.val ≤ i.val ∧ p.par i ≤ u.val then
          D.Dn τL ι0 i * D.Tv τL ι0 y i else 0 :=
    Local.subtree_frontier_translation (D.xv ι0 0) (fun j => p.par j) p.par_le
      (D.Dn τL ι0) (D.mult τL ι0) (D.inp ι0 y) (fun a j hj => D.Dn_mult τL ι0 a j hj) u.val
  -- the prefix
  have hun : u.val ≤ p.n := by have := u.isLt; have := p.P_le_n; omega
  have hpre : (∑ i : Fin p.n, if i.val < u.val then D.Dn τL ι0 i * D.inp ι0 y i else 0) =
      ∑ m : Fin u.val, D.stepN τL ι0 m.val * D.xv ι0 (m.val + 1) := by
    have h := cupU_sum_fin_lt (n := p.n) u.val hun
      (fun j => if hj : j < p.n then D.Dn τL ι0 ⟨j, hj⟩ * D.inp ι0 y ⟨j, hj⟩ else 0)
    simp only [Fin.is_lt, dif_pos] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro m _
    have hmn : m.val < p.n := by omega
    rw [dif_pos hmn]
    congr 1
    unfold inp
    rw [dif_pos (show m.val < p.P by have := u.isLt; omega)]
  -- the frontier
  have hfront : (∑ i : Fin p.n, if u.val ≤ i.val ∧ p.par i ≤ u.val then
      D.Dn τL ι0 i * D.Tv τL ι0 y i else 0) =
      D.Dn τL ι0 (p.recNode u) * D.Tv τL ι0 y (p.recNode u) +
      ∑ q : Fin (p.pend u), D.Dn τL ι0 ⟨u.val + 1 + q.val, by
        have := (p.frontier u).2.2.1; have := q.isLt; omega⟩ *
        D.Tv τL ι0 y ⟨u.val + 1 + q.val, by
          have := (p.frontier u).2.2.1; have := q.isLt; omega⟩ := by
    have h := Local.sum_fin_interval (n := p.n) (k := u.val) (m := p.pend u + 1) (by omega)
      (fun j => if hj : j < p.n then D.Dn τL ι0 ⟨j, hj⟩ * D.Tv τL ι0 y ⟨j, hj⟩ else 0)
    rw [cupU_sum_range', Fin.sum_univ_succ] at h
    have hcond : ∀ i : Fin p.n, (u.val ≤ i.val ∧ p.par i ≤ u.val) ↔
        (u.val ≤ i.val ∧ i.val < u.val + (p.pend u + 1)) := by
      intro i
      have := hfr.2.2.2 i
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by have := this.1 (by omega); omega⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by have := this.2 (by omega); omega⟩
    rw [Finset.sum_congr rfl (fun i _ => by rw [if_congr (hcond i) rfl rfl])]
    simp only [Fin.is_lt, dif_pos] at h
    rw [h]
    simp only [Fin.val_zero, add_zero, Fin.val_succ]
    congr 1
    · rw [dif_pos (by omega)]; rfl
    · apply Finset.sum_congr rfl
      intro q _
      rw [dif_pos (by have := hfr.2.2.1; have := q.isLt; omega)]
      congr 2 <;> apply Fin.ext <;> simp only <;> omega
  have hX : D.Xp τL ι0 y = D.xv ι0 0 + ∑ i : Fin p.n, D.Dn τL ι0 i * D.inp ι0 y i := rfl
  have hz : D.zO τL ι0 y (p.recNode u) =
      (D.xv ι0 0 + ∑ m : Fin u.val, D.stepN τL ι0 m.val * D.xv ι0 (m.val + 1)) +
      ∑ q : Fin (p.pend u), D.Dn τL ι0 ⟨u.val + 1 + q.val, by
        have := (p.frontier u).2.2.1; have := q.isLt; omega⟩ *
        D.Tv τL ι0 y ⟨u.val + 1 + q.val, by
          have := (p.frontier u).2.2.1; have := q.isLt; omega⟩ := by
    rw [zO_eq, htr, hpre, hfront]
    ring
  rw [hz]
  push_cast
  unfold zpt
  ring

end CUpUDat

end GelfondSarnak.PisotNumeration
