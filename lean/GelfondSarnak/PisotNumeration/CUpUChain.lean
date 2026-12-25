import GelfondSarnak.PisotNumeration.CUpUClaimB

/-!
# The insertion chain of c:upper-tree

Paper: c:upper-tree, "Insertion". The partial points `G_c = x_o + ∑_{par i < c} D_i x_i`
interpolate between `G_0 = x_o` and `G_{P+1} = X`. Passing from `G_c` to `G_{c+1}` shifts the
variable `x_c` of node `c - 1` (resp. `x_o`) by `h'_c = ∑_{par i = c} (D_i/D_{c-1}) x_i`, and
neither `D_{c-1}` nor `h'_c` reads `x_c` (c:upper-tree, causality of the steps).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Parameters GelfondSarnak.Targets GelfondSarnak.Drawing Filter Polynomial
open scoped BigOperators
open Classical

namespace CUpUDat

variable {p : CUpUPar} {dstar : ℕ} (D : CUpUDat p dstar) (τL : Fin p.K → ℝ)

/-- The partial point `G_c`. -/
def Gc (y : Fin p.K → ℤ) (ι0 : D.IntV) (c : ℕ) : ℤ :=
  D.xv ι0 0 + ∑ i : Fin p.n, if p.par i < c then D.Dn τL ι0 i * D.inp ι0 y i else 0

/-- The shift `h_c = ∑_{par i = c} D_i x_i`. -/
def hc (y : Fin p.K → ℤ) (ι0 : D.IntV) (c : ℕ) : ℤ :=
  ∑ i : Fin p.n, if p.par i = c then D.Dn τL ι0 i * D.inp ι0 y i else 0

/-- The reduced shift `h'_c = ∑_{par i = c} m_i x_i`. -/
def hr (y : Fin p.K → ℤ) (ι0 : D.IntV) (c : ℕ) : ℤ :=
  ∑ i : Fin p.n, if p.par i = c then D.mult τL ι0 i * D.inp ι0 y i else 0

theorem Gc_zero (y : Fin p.K → ℤ) (ι0 : D.IntV) : D.Gc τL y ι0 0 = D.xv ι0 0 := by
  unfold Gc; simp

theorem Gc_top (y : Fin p.K → ℤ) (ι0 : D.IntV) : D.Gc τL y ι0 (p.P + 1) = D.Xp τL ι0 y := by
  unfold Gc Xp
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [if_pos (by have := p.par_le_P i; omega)]

theorem Gc_succ (y : Fin p.K → ℤ) (ι0 : D.IntV) (c : ℕ) :
    D.Gc τL y ι0 (c + 1) = D.Gc τL y ι0 c + D.hc τL y ι0 c := by
  unfold Gc hc
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases h1 : p.par i < c
  · rw [if_pos (by omega), if_pos h1, if_neg (by omega), add_zero]
  · by_cases h2 : p.par i = c
    · rw [if_pos (by omega), if_neg h1, if_pos h2, zero_add]
    · rw [if_neg (by omega), if_neg h1, if_neg h2, add_zero]

/-- The reduced shift: `h_{u+1} = D_u h'_{u+1}`. -/
theorem hc_eq (y : Fin p.K → ℤ) (ι0 : D.IntV) (u : Fin p.P) :
    D.hc τL y ι0 (u.val + 1) = D.Dn τL ι0 (p.recNode u) * D.hr τL y ι0 (u.val + 1) := by
  unfold hc hr
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with h
  · rw [D.Dn_mult τL ι0 (p.recNode u) i (by simp [CUpUPar.recNode]; omega)]; ring
  · ring

theorem xv_update (ι0 : D.IntV) (c : Fin (p.P + 1)) (x : Fin (D.Xr c)) (k : ℕ) (hk : k ≠ c.val) :
    D.xv (Function.update ι0 c x) k = D.xv ι0 k := by
  unfold xv
  split_ifs with h
  · rw [Function.update_of_ne (fun h' => hk (by rw [← h']))]
  · rfl

theorem xv_update_self (ι0 : D.IntV) (c : Fin (p.P + 1)) (x : Fin (D.Xr c)) :
    D.xv (Function.update ι0 c x) c.val = (x.val : ℤ) + 1 := by
  unfold xv
  rw [dif_pos c.isLt]
  simp

theorem inp_update (y : Fin p.K → ℤ) (ι0 : D.IntV) (c : Fin (p.P + 1)) (x : Fin (D.Xr c))
    (i : Fin p.n) (hi : i.val + 1 ≠ c.val) :
    D.inp (Function.update ι0 c x) y i = D.inp ι0 y i := by
  unfold inp
  split_ifs
  · exact D.xv_update ι0 c x _ hi
  · rfl

theorem Dn_update (ι0 : D.IntV) (c : Fin (p.P + 1)) (x : Fin (D.Xr c)) (i : Fin p.n)
    (hi : p.par i ≤ c.val) : D.Dn τL (Function.update ι0 c x) i = D.Dn τL ι0 i := by
  apply D.Dn_causal τL
  intro c' hc'
  rw [Function.update_of_ne (fun h => by rw [h] at hc'; omega)]

theorem hc_update (y : Fin p.K → ℤ) (ι0 : D.IntV) (c : Fin (p.P + 1)) (x : Fin (D.Xr c)) :
    D.hc τL y (Function.update ι0 c x) c.val = D.hc τL y ι0 c.val := by
  unfold hc
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with h
  · rw [D.Dn_update τL ι0 c x i (by omega),
      D.inp_update y ι0 c x i (by have := p.par_le i; omega)]
  · rfl

/-- At `c = u+1` the partial point is affine in `x_c` with slope `D_u`. -/
theorem Gc_affine (y : Fin p.K → ℤ) (ι0 : D.IntV) (u : Fin p.P) (c : Fin (p.P + 1))
    (hc : c.val = u.val + 1) (x : Fin (D.Xr c)) :
    D.Gc τL y (Function.update ι0 c x) (u.val + 1) =
      (D.Gc τL y ι0 (u.val + 1) - D.Dn τL ι0 (p.recNode u) * D.xv ι0 (u.val + 1)) +
        D.Dn τL ι0 (p.recNode u) * ((x.val : ℤ) + 1) := by
  unfold Gc
  rw [D.xv_update ι0 c x 0 (by omega)]
  have hsplit : ∀ ι1 : D.IntV, (∑ i : Fin p.n, if p.par i < u.val + 1 then
      D.Dn τL ι1 i * D.inp ι1 y i else 0) = (∑ i : Fin p.n, if p.par i < u.val + 1 ∧ i ≠ p.recNode u
        then D.Dn τL ι1 i * D.inp ι1 y i else 0) +
        D.Dn τL ι1 (p.recNode u) * D.inp ι1 y (p.recNode u) := by
    intro ι1
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (p.recNode u))]
    rw [if_pos (show p.par (p.recNode u) < u.val + 1 by
      have := p.par_le (p.recNode u); simp [CUpUPar.recNode] at this ⊢; omega)]
    congr 1
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (p.recNode u))]
    rw [if_neg (by simp)]
    rw [add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    have hne := Finset.ne_of_mem_erase hi
    simp only [hne, ne_eq, not_false_eq_true, and_true]
  rw [hsplit, hsplit]
  have hrest : (∑ i : Fin p.n, if p.par i < u.val + 1 ∧ i ≠ p.recNode u then
      D.Dn τL (Function.update ι0 c x) i * D.inp (Function.update ι0 c x) y i else 0) =
      ∑ i : Fin p.n, if p.par i < u.val + 1 ∧ i ≠ p.recNode u then
        D.Dn τL ι0 i * D.inp ι0 y i else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    split_ifs with h
    · rw [D.Dn_update τL ι0 c x i (by omega), D.inp_update y ι0 c x i (by
        intro h'
        apply h.2
        exact Fin.ext (by simp [CUpUPar.recNode]; omega))]
    · rfl
  rw [hrest, D.Dn_update τL ι0 c x (p.recNode u) (by
    have := p.par_le (p.recNode u); simp [CUpUPar.recNode] at this ⊢; omega)]
  have hinp : ∀ ι1 : D.IntV, D.inp ι1 y (p.recNode u) = D.xv ι1 (u.val + 1) := by
    intro ι1; unfold inp; rw [dif_pos (by simp [CUpUPar.recNode])]; rfl
  rw [hinp, hinp, show u.val + 1 = c.val from hc.symm, D.xv_update_self]
  ring

end CUpUDat

end GelfondSarnak.PisotNumeration
