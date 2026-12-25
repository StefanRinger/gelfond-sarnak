import GelfondSarnak.PisotNumeration.CUpUIns2
import GelfondSarnak.PisotNumeration.CUpTLeafConcl

/-!
# The hypotheses of the leaf iteration for the tree of c:upper-tree

Paper: c:upper-tree, "Leaf laws and stability". For the leaf system of a datum the
hypotheses `CUpTLeaf.Hyp` of the leaf iteration hold for every unimodular branch of the
factors, with `σ_{e,b} = 1/R_b + 2 b R_b Q^{-24}`, `δ_e = N^{-γ_{par e}/2}` and `err_L` the sum
of the leaf errors, under explicit numerical conditions (discharged in `CUpUNumer`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Parameters GelfondSarnak.Targets GelfondSarnak.Drawing Filter Polynomial
open scoped BigOperators
open Classical

namespace CUpUDat

variable {p : CUpUPar} {dstar : ℕ} (D : CUpUDat p dstar) (τL : Fin p.K → ℝ) (F₀ : ℝ)

/-- The binomial of the leaf returns. -/
def bR : ℝ := ((1 + p.K + (p.s - 1)).choose (p.s - 1) : ℝ)

/-- `σ_{e,b} = 1/R_b + 2 b R_b Q^{-24}`. -/
def sig (R : D.ι → ℕ) (_e : Fin p.K) (b : D.ι) : ℝ :=
  1 / (R b : ℝ) + bR (p := p) * 2 * (D.Q ^ 24)⁻¹ * R b

/-- The leaf error of leaf `e`. -/
def errE (d₀ : ℕ) (R : D.ι → ℕ) (e : Fin p.K) : ℝ :=
  ((2 : ℝ) ^ (D.leafSys τL F₀).off d₀ e * p.nS) * ∑ b, (2 : ℝ) ^ ((D.leafSys τL F₀).na d₀ e - 1) *
      (2 * (p.d * (80 * ((p.s : ℝ) + 1) * D.sig R e b))) +
    vdError ((D.leafSys τL F₀).na d₀ e) (1 * D.Bl F₀ e) (D.Yl F₀ e)

/-- The total leaf error. -/
def errLv (d₀ : ℕ) (R : D.ι → ℕ) : ℝ := ∑ e, D.errE τL F₀ d₀ R e

theorem sig_nonneg (R : D.ι → ℕ) (hQ : 0 < D.Q) (e : Fin p.K) (b : D.ι) : 0 ≤ D.sig R e b := by
  unfold sig bR; positivity

theorem errE_nonneg (d₀ : ℕ) (R : D.ι → ℕ) (hQ : 0 < D.Q) (e : Fin p.K) :
    0 ≤ D.errE τL F₀ d₀ R e := by
  unfold errE
  have h1 := vdError_nonneg ((D.leafSys τL F₀).na d₀ e) (1 * D.Bl F₀ e) (D.Yl F₀ e)
  have h2 : 0 ≤ ∑ b, (2 : ℝ) ^ ((D.leafSys τL F₀).na d₀ e - 1) *
      (2 * (p.d * (80 * ((p.s : ℝ) + 1) * D.sig R e b))) :=
    Finset.sum_nonneg (fun b _ => by have := D.sig_nonneg R hQ e b; positivity)
  positivity

/-- The numerical conditions at the leaves. -/
structure LeafOK (d₀ : ℕ) (R : D.ι → ℕ) (T : ℕ) : Prop where
  hQ2 : 2 ≤ D.Q
  hN : 1 ≤ D.N
  hT : ∀ e, (T : ℝ) ≤ D.Ul F₀ e
  hR4 : ∀ b, 4 ≤ R b
  hRL : ∀ e b, R b ^ 6 * (1 * D.Bl F₀ e) ≤ D.Yl F₀ e
  hmargin : ∀ e : Fin p.K, 1 + (((D.leafSys τL F₀).na d₀ e : ℝ) + 1) * ((1 * D.Bl F₀ e : ℕ) : ℝ) ≤ D.Yl F₀ e
  hshift : ∀ e : Fin p.K, 1 * (D.leafSys τL F₀).na d₀ e * D.Bl F₀ e ≤ D.Yl F₀ e
  hδR : ∀ e b, (p.s : ℝ) * D.delta (p.leafNode e) * (3 * (D.Yl F₀ e : ℝ)) ^ p.s ≤
    1 / (R b : ℝ) ^ 10
  hσ1 : ∀ e b, D.sig R e b ≤ 1

theorem Yl_le_Ul (hQ : 1 ≤ D.Q) {e e' : Fin p.K} (h : e.val < e'.val) :
    (D.Yl F₀ e' : ℝ) ≤ D.Ul F₀ e := by
  unfold Yl Ul
  have h1 : (1 : ℝ) ≤ D.Q ^ p.El F₀ e' := one_le_pow₀ hQ
  have h2 : D.Q ^ p.El F₀ e' ≤ D.Q ^ p.Enext F₀ e := pow_le_pow_right₀ hQ (p.El_le_Enext F₀ h)
  have h3 : (⌊D.Q ^ p.El F₀ e'⌋₊ : ℝ) ≤ D.Q ^ p.El F₀ e' := Nat.floor_le (by linarith)
  rcases le_total 1 ⌊D.Q ^ p.El F₀ e'⌋₊ with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; push_cast; linarith

/-- Paper: c:upper-tree. The hypotheses of the leaf iteration, for every unit branch. -/
theorem hyp (d₀ : ℕ) (T : ℕ) (tw : MvPolynomial (Fin 2) ℝ) (R : D.ι → ℕ)
    (hT1 : 1 ≤ T) (htw : tw.totalDegree ≤ d₀) (hP : ∀ g j, (D.P g j).natDegree ≤ p.s)
    (hht : ∀ b, 0 ≤ D.ht b ∧ D.ht b ≤ p.Lstar)
    (hcl : ∀ i, D.Claim τL T (fun e => 2 * (D.Yl F₀ e : ℝ)) D.delta i)
    (HL : D.LeafOK τL F₀ d₀ R T)
    (f' : D.ι → Fin p.nS → (Fin p.d → ℝ) → ℂ) (hgrid : ∀ b j, CUpGridFunction p.d (R b) (f' b j))
    (hunit : ∀ b j y, ‖f' b j y‖ = 1) :
    (D.leafSys τL F₀).Hyp d₀ (D.data T tw f') p.s R (D.sig R) (fun e => D.delta (p.leafNode e))
      (D.errLv τL F₀ d₀ R) where
  hT := by show 0 < T; omega
  hs := by have := p.hs; omega
  htw := htw
  hP := hP
  hgrid := hgrid
  hunit := hunit
  hR := HL.hR4
  hr := fun _ => Nat.one_pos
  hBl := D.Bl_pos F₀
  hRL := HL.hRL
  hmargin := HL.hmargin
  hshift := HL.hshift
  hδ := fun e => by unfold delta; exact Real.rpow_nonneg (by linarith [HL.hN]) _
  hδR := HL.hδR
  hσ := fun e b => by
    unfold sig bR
    have : 0 ≤ ((1 + p.K + (p.s - 1)).choose (p.s - 1) : ℝ) * 2 * (D.Q ^ 24)⁻¹ * R b := by
      have := HL.hQ2; positivity
    linarith
  hσ1 := HL.hσ1
  hlin := D.leaf_hlin τL F₀ hht hcl tw f'
  hret := fun e b _ j ι0 _ z q q' hq hq' yv hyv t ht1 htT m => by
    have hQ2 := HL.hQ2
    have h := D.leaf_hret τL F₀ hP hQ2 (T := T) HL.hT
      (fun e => one_le_pow₀ (by linarith)) (fun e e' h => D.Yl_le_Ul F₀ (by linarith) h)
      e b j ι0 z q q' hq hq' yv hyv t ht1 htT m
    refine h.trans ?_
    have hR0 : (0 : ℝ) < R b := by have := HL.hR4 b; exact_mod_cast (by omega : 0 < R b)
    unfold sig bR
    rw [add_div, mul_div_assoc, div_self hR0.ne', mul_one]
    have : 0 ≤ 1 / (R b : ℝ) / R b := by positivity
    linarith
  herr := fun e => by
    unfold errLv
    have := Finset.single_le_sum (f := D.errE τL F₀ d₀ R)
      (fun e _ => D.errE_nonneg τL F₀ d₀ R (by linarith [HL.hQ2]) e) (Finset.mem_univ e)
    exact this

end CUpUDat

end GelfondSarnak.PisotNumeration
