import GelfondSarnak.PisotNumeration.CUpUTent
import GelfondSarnak.PisotNumeration.CUpTLeafConcl

/-!
# The leaf system of c:upper-tree

Paper: c:upper-tree, "Leaf laws and stability". The tree of one datum gives a leaf system
(`CUpTLeaf`): internal variables `x_u` uniform in `[1, X_u]`, leaf values `y_e ∈ [1, Y_e]`,
`Y_e = ⌊Q^{E_e}⌋`, steps `S_e = D_e`, `r_e = 1`, draws in `[B_e]`, `B_e = ⌊Q^{2F_e}⌋`, every
label assigned to a leaf whose band contains it, and the tent law of the slope coefficients
(c:tent-draw) as the law of every copy direction; the extra directions are uniform.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Parameters GelfondSarnak.Targets GelfondSarnak.Drawing Filter Polynomial
open scoped BigOperators
open Classical

/-- `E_{K'+1}`. -/
def cupUEtop (F₀ : ℝ) : ℕ := ⌈F₀⌉₊ + 1

namespace CUpUPar

variable (p : CUpUPar) (F₀ : ℝ)

/-- `E_{e+1}`. -/
def Enext (e : Fin p.K) : ℕ := cupURev p.d p.s p.K (cupUEtop F₀) (p.K - e.val - 1)

/-- `F_e`. -/
def Fl (e : Fin p.K) : ℕ := cupLeafF p.d p.s p.K (p.Enext F₀ e)

/-- `E_e = 10 F_e`. -/
def El (e : Fin p.K) : ℕ := 10 * p.Fl F₀ e

/-- The largest leaf exponent. -/
def Emax : ℕ := cupURev p.d p.s p.K (cupUEtop F₀) p.K

theorem El_eq (e : Fin p.K) : p.El F₀ e = cupURev p.d p.s p.K (cupUEtop F₀) (p.K - e.val) := by
  have : p.K - e.val = (p.K - e.val - 1) + 1 := by have := e.isLt; omega
  rw [this]; rfl

theorem El_le_Enext {e e' : Fin p.K} (h : e.val < e'.val) : p.El F₀ e' ≤ p.Enext F₀ e := by
  rw [El_eq]; exact cupURev_mono _ _ _ _ p.hs (by omega)

theorem El_le_Emax (e : Fin p.K) : p.El F₀ e ≤ p.Emax F₀ := by
  rw [El_eq]; exact cupURev_mono _ _ _ _ p.hs (by omega)

theorem Enext_le_Emax (e : Fin p.K) : p.Enext F₀ e ≤ p.Emax F₀ :=
  cupURev_mono _ _ _ _ p.hs (by omega)

theorem F₀_le_Enext (e : Fin p.K) : F₀ ≤ p.Enext F₀ e := by
  have h1 : (cupUEtop F₀ : ℝ) ≤ p.Enext F₀ e := by
    exact_mod_cast cupURev_mono p.d p.s p.K (cupUEtop F₀) p.hs (Nat.zero_le _)
  have h2 : F₀ ≤ cupUEtop F₀ := by
    unfold cupUEtop; push_cast; linarith [Nat.le_ceil F₀]
  linarith

end CUpUPar

theorem cupU_sum_split (p : CUpUPar) (g : Fin p.n → ℤ) :
    ∑ i, g i = (∑ i : Fin p.n, if i.val < p.P then g i else 0) + ∑ e : Fin p.K, g (p.leafNode e) := by
  have h1 : ∑ i, g i = ∑ i : Fin p.n, ((if i.val < p.P then g i else 0) +
      (if p.P ≤ i.val ∧ i.val < p.P + p.K then g i else 0)) := by
    apply Finset.sum_congr rfl
    intro i _
    have := i.isLt; have := p.n_eq
    by_cases h : i.val < p.P
    · simp [h]
    · simp [h, show p.P ≤ i.val by omega, show i.val < p.P + p.K by omega]
  rw [h1, Finset.sum_add_distrib]
  congr 1
  have h2 := Local.sum_fin_interval (n := p.n) (k := p.P) (m := p.K) (by rw [p.n_eq])
    (fun j => if hj : j < p.n then g ⟨j, hj⟩ else 0)
  rw [cupU_sum_range'] at h2
  simp only [Fin.is_lt, dif_pos] at h2
  rw [h2]
  apply Finset.sum_congr rfl
  intro e _
  rw [dif_pos (by have := e.isLt; have := p.n_eq; omega)]
  rfl

namespace CUpUDat

variable {p : CUpUPar} {dstar : ℕ} (D : CUpUDat p dstar) (τL : Fin p.K → ℝ) (F₀ : ℝ)

/-- `Y_e = ⌊Q^{E_e}⌋`. -/
def Yl (e : Fin p.K) : ℕ := max 1 ⌊D.Q ^ p.El F₀ e⌋₊

/-- `B_e = ⌊Q^{2 F_e}⌋`. -/
def Bl (e : Fin p.K) : ℕ := max 1 ⌊D.Q ^ (2 * p.Fl F₀ e)⌋₊

/-- The bound `U = Q^{E_{e+1}}` of the future leaf values and of `t`. -/
def Ul (e : Fin p.K) : ℝ := D.Q ^ p.Enext F₀ e

theorem Yl_pos (e : Fin p.K) : 0 < D.Yl F₀ e := by unfold Yl; omega
theorem Bl_pos (e : Fin p.K) : 0 < D.Bl F₀ e := by unfold Bl; omega

/-- The internal part `X_int = x_o + ∑_{u internal} D_u x_u`. -/
def Xint (ι0 : D.IntV) : ℤ :=
  D.xv ι0 0 + ∑ i : Fin p.n, if i.val < p.P then D.Dn τL ι0 i * D.xv ι0 (i.val + 1) else 0

theorem Xp_split (ι0 : D.IntV) (y : Fin p.K → ℤ) :
    D.Xp τL ι0 y = D.Xint τL ι0 + ∑ e, D.Dn τL ι0 (p.leafNode e) * y e := by
  unfold Xp Xint
  rw [cupU_sum_split p, add_assoc]
  congr 2
  · apply Finset.sum_congr rfl
    intro i _
    split_ifs with h
    · unfold inp; rw [dif_pos h]
    · rfl
  · apply Finset.sum_congr rfl
    intro e _
    rw [inp_leaf]

/-- The steps of the slope input `(t, y_{e'})`: `d_st` and the later leaf steps. -/
def lsteps (ι0 : D.IntV) (e : Fin p.K) : Fin (1 + p.K) → ℝ :=
  fun q => if hq : q.val = 0 then (D.dst : ℝ) else
    if e.val < q.val - 1 then
      (D.Dn τL ι0 (p.leafNode ⟨q.val - 1, by have := q.isLt; omega⟩) : ℝ) else 0

/-- The slope polynomial `q_b(D_e Φ_{ι,1}(z + ∑_{e' > e} D_{e'} y_{e'} + d_st t))` at
coordinate `m`, as a polynomial in `(t, y)`. -/
def slope (ι0 : D.IntV) (e : Fin p.K) (b : D.ι) (j : Fin p.nS) (z : ℤ) (m : Fin p.d) :
    MvPolynomial (Fin (1 + p.K)) ℝ :=
  MvPolynomial.C (D.v b m) *
    formalDerivativePolynomial (D.P (D.grp b) j) 1 (D.Dn τL ι0 (p.leafNode e) : ℝ) (z : ℝ)
      (D.lsteps τL ι0 e)

theorem one_le_s : 1 ≤ p.s := by have := p.hs; omega

/-- The listed slope coefficients. -/
def slopeList (ι0 : D.IntV) (e : Fin p.K) (b : D.ι) (j : Fin p.nS) (z : ℤ) :
    Fin (coefficientCount p.d p.K p.s 1) → ℝ :=
  formalCoefficientList (one_le_s (p := p)) (D.slope τL ι0 e b j z)

/-- The law of a copy direction at leaf `e` (c:tent-draw). -/
def lawOf (e : Fin p.K) (b : D.ι) (j : Fin p.nS) (ι0 : D.IntV) (z : ℤ) :
    FiniteLaw (Fin (D.Bl F₀ e)) :=
  cupUTent (D.Bl_pos F₀ e) D.Q (D.Ul F₀ e) p.s (D.slopeList τL ι0 e b j z)

/-- The leaf of a label: a leaf whose band contains it. -/
def leafOf (b : D.ι) : Fin p.K :=
  if h : ∃ e, D.inBand b (p.leafNode e) then Classical.choose h else ⟨0, p.K_pos⟩

theorem leafOf_spec (hht : ∀ b, 0 ≤ D.ht b ∧ D.ht b ≤ p.Lstar) (b : D.ι) :
    D.inBand b (p.leafNode (D.leafOf b)) := by
  have hex : ∃ e, D.inBand b (p.leafNode e) := by
    obtain ⟨e, h1, h2, h3⟩ := p.coverage (code (D.grp b) (D.fam b)) (D.ht b + 1)
      (by linarith [(hht b).1]) (by linarith [(hht b).2])
    exact ⟨e, h1, h2, h3⟩
  unfold leafOf
  rw [dif_pos hex]
  exact Classical.choose_spec hex

/-- Paper: c:upper-tree. The leaf system of the datum. -/
def leafSys : CUpTLeaf D.ι p.nS where
  K := p.K
  hK := p.K_pos
  Int := D.IntV
  intLaw := FiniteLaw.independentPi (fun c => FiniteLaw.uniform (Fin (D.Xr c)))
  Y := D.Yl F₀
  hY := D.Yl_pos F₀
  Bl := D.Bl F₀
  B := ∑ e, D.Bl F₀ e
  hBl := fun e => Finset.single_le_sum (f := D.Bl F₀) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ e)
  hB := lt_of_lt_of_le (D.Bl_pos F₀ ⟨0, p.K_pos⟩)
    (Finset.single_le_sum (f := D.Bl F₀) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
  Xint := D.Xint τL
  S := fun ι0 e => D.Dn τL ι0 (p.leafNode e)
  r := fun _ => 1
  leafOf := D.leafOf
  lawOf := fun e b j ι0 z => D.lawOf τL F₀ e b j ι0 z
  tlaw := fun e _ =>
    haveI : Nonempty (Fin (D.Bl F₀ e)) := ⟨⟨0, D.Bl_pos F₀ e⟩⟩
    FiniteLaw.uniform (Fin (D.Bl F₀ e))

end CUpUDat

end GelfondSarnak.PisotNumeration
