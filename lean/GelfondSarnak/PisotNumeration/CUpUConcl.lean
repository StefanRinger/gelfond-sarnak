import GelfondSarnak.PisotNumeration.CUpUHyp

/-!
# The conclusion of c:upper-tree for one datum of the tree branch

Paper: c:upper-tree. Items 1–7 for the leaf system of a datum: the insertion estimate gives
items 1–2 and the insertion error, divisibility gives item 3, the step bounds item 4, the
leaf draw character item 6, and the leaf iteration item 7.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Parameters GelfondSarnak.Targets GelfondSarnak.Drawing Filter Polynomial
open scoped BigOperators
open Classical

theorem cupU_prod_complex_swap {α β : Type} [Fintype α] [Fintype β] (μ : FiniteLaw α)
    (ν : FiniteLaw β) (f : α × β → ℂ) :
    (μ.prod ν).complex f = ν.complex (fun b => μ.complex (fun a => f (a, b))) := by
  rw [FiniteLaw.prod_complex]
  simp only [FiniteLaw.complex, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro a _
  ring

theorem cupU_cupMean_ofReal (M : ℕ) (g : ℤ → ℝ) :
    cupMean M (fun z => ((g z : ℝ) : ℂ)) = ((cupRealMean M g : ℝ) : ℂ) := by
  unfold cupMean cupRealMean; push_cast; ring

namespace CUpUDat

variable {p : CUpUPar} {dstar : ℕ} (D : CUpUDat p dstar) (τL : Fin p.K → ℝ) (F₀ : ℝ)

theorem Xr_zero (hN : 1 ≤ D.N) : D.Xr 0 = ⌊D.N ^ 2⌋₊ := by
  unfold Xr
  rw [if_pos (by simp)]
  have : 1 ≤ ⌊D.N ^ 2⌋₊ := Nat.le_floor (by push_cast; nlinarith)
  omega

theorem leafXp (b : (D.leafSys τL F₀).Base) :
    (D.leafSys τL F₀).Xp b = D.Xp τL (b.1 : D.IntV) ((D.leafSys τL F₀).yvals b.2) := by
  exact (D.Xp_split τL b.1 ((D.leafSys τL F₀).yvals b.2)).symm

theorem yvals_abs (ω : (D.leafSys τL F₀).LeafV) {Yh : ℝ} (hY : ∀ e, (D.Yl F₀ e : ℝ) ≤ Yh)
    (e : Fin p.K) : |(((D.leafSys τL F₀).yvals ω e : ℤ) : ℝ)| ≤ Yh := by
  have h := (D.leafSys τL F₀).yvals_mem ω e
  rw [abs_of_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ _ by omega))]
  exact le_trans (by exact_mod_cast h.2) (hY e)

/-- Paper: c:upper-tree. The insertion estimate for the leaf system. -/
theorem hins (hN : 1 ≤ D.N) (hR : p.ReturnsAt dstar τL D.N) (hroot : D.RootTests)
    (hR₀ : 1 ≤ D.R₀) (hR₀N : (D.R₀ : ℝ) ≤ D.N ^ (76 / 100 : ℝ)) {Yh : ℝ} (hY1 : 1 ≤ Yh)
    (hY : ∀ e, (D.Yl F₀ e : ℝ) ≤ Yh) (J : ℤ → ℂ) (hJ : ∀ z, ‖J z‖ ≤ 1) :
    ‖((D.leafSys τL F₀).intLaw.prod (D.leafSys τL F₀).leafLaw).complex
        (fun b => J ((D.leafSys τL F₀).Xp b)) - cupMean ⌊D.N ^ 2⌋₊ J‖ ≤
      (p.P + 1) * (4 * p.n * Yh * D.N ^ (-(minimumGamma p.fixed / 2))) := by
  rw [cupU_prod_complex_swap, ← D.Xr_zero hN]
  have hc : cupMean (D.Xr 0) J = (D.leafSys τL F₀).leafLaw.complex (fun _ => cupMean (D.Xr 0) J) :=
    (FiniteLaw.complex_const _ _).symm
  rw [hc, ← FiniteLaw.complex_sub]
  apply FiniteLaw.norm_complex_le_const
  intro ω
  simp_rw [leafXp]
  exact D.insertion τL hN hR hroot hR₀ hR₀N _ hY1 (D.yvals_abs τL F₀ ω hY) J hJ

/-- The step-times-input bound `D_i |x_i| ≤ N^{1.77} Ŷ`. -/
theorem Dn_inp_le (hN : 1 ≤ D.N) (hR : p.ReturnsAt dstar τL D.N) (hroot : D.RootTests)
    (hR₀ : 1 ≤ D.R₀) (hR₀N : (D.R₀ : ℝ) ≤ D.N ^ (76 / 100 : ℝ)) (ι0 : D.IntV)
    (y : Fin p.K → ℤ) {Yh : ℝ} (hY1 : 1 ≤ Yh) (hy : ∀ e, |(y e : ℝ)| ≤ Yh) (i : Fin p.n) :
    |((D.Dn τL ι0 i * D.inp ι0 y i : ℤ) : ℝ)| ≤ D.N ^ (177 / 100 : ℝ) * Yh := by
  have hN0 : 0 < D.N := by linarith
  have hk := kappa_le_one p.fixed
  push_cast
  rw [abs_mul]
  obtain ⟨d1, d2⟩ := D.Dn_bound τL hN hR hroot hR₀ hR₀N ι0 i
  rw [abs_of_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ _ by omega))]
  have hinp := D.inp_abs_le hN ι0 y hY1 hy i
  calc (D.Dn τL ι0 i : ℝ) * |(D.inp ι0 y i : ℝ)| ≤
        D.N ^ ((176 / 100 : ℝ) + 2 * p.fixed.kappa / 1000000 - 2 * p.nuI (i.val + 1)) *
          (D.N ^ (2 * p.nuI (i.val + 1)) * Yh) :=
        mul_le_mul d2 hinp (abs_nonneg _) (by positivity)
    _ = D.N ^ ((176 / 100 : ℝ) + 2 * p.fixed.kappa / 1000000) * Yh := by
        rw [← mul_assoc, ← Real.rpow_add hN0]; ring_nf
    _ ≤ D.N ^ (177 / 100 : ℝ) * Yh := by
        gcongr
        linarith

/-- Paper: c:upper-tree, item 4. -/
theorem point_le (hN : 1 ≤ D.N) (hR : p.ReturnsAt dstar τL D.N) (hroot : D.RootTests)
    (hR₀ : 1 ≤ D.R₀) (hR₀N : (D.R₀ : ℝ) ≤ D.N ^ (76 / 100 : ℝ)) (ι0 : D.IntV)
    (y : Fin p.K → ℤ) {Yh : ℝ} (hY1 : 1 ≤ Yh) (hy : ∀ e, |(y e : ℝ)| ≤ Yh)
    (h4 : (p.n : ℝ) * (D.N ^ (177 / 100 : ℝ) * Yh) ≤ D.N ^ 2) :
    |(D.Xp τL ι0 y : ℝ)| ≤ 2 * D.N ^ 2 := by
  unfold Xp
  have hx := (ι0 0).isLt
  have hx0 : |(D.xv ι0 0 : ℝ)| ≤ D.N ^ 2 := by
    unfold xv
    rw [dif_pos (by omega)]
    have h1 : ((ι0 0).val : ℝ) + 1 ≤ (D.Xr 0 : ℝ) := by exact_mod_cast hx
    have h1' : ((ι0 0).val : ℝ) + 1 ≤ (⌊D.N ^ 2⌋₊ : ℝ) := by rw [← D.Xr_zero hN]; exact h1
    have h2 : (⌊D.N ^ 2⌋₊ : ℝ) ≤ D.N ^ 2 := Nat.floor_le (by positivity)
    push_cast
    rw [abs_of_nonneg (by positivity)]
    show ((ι0 0).val : ℝ) + 1 ≤ D.N ^ 2
    linarith
  have hs : |((∑ i : Fin p.n, D.Dn τL ι0 i * D.inp ι0 y i : ℤ) : ℝ)| ≤
      (p.n : ℝ) * (D.N ^ (177 / 100 : ℝ) * Yh) := by
    push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _i : Fin p.n, D.N ^ (177 / 100 : ℝ) * Yh := Finset.sum_le_sum (fun i _ => by
          have := D.Dn_inp_le τL hN hR hroot hR₀ hR₀N ι0 y hY1 hy i
          push_cast at this; exact this)
      _ = _ := by simp
  push_cast
  have := abs_add_le (D.xv ι0 0 : ℝ) ((∑ i : Fin p.n, D.Dn τL ι0 i * D.inp ι0 y i : ℤ) : ℝ)
  push_cast at this hs
  linarith

end CUpUDat

end GelfondSarnak.PisotNumeration
