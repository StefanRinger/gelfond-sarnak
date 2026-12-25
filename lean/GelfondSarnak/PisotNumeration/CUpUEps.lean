import GelfondSarnak.PisotNumeration.CUpUFin

/-!
# The choice of `ε` in the tree branch of c:upper-tree

Paper: c:upper-tree, "Choose `ε`". The leaf scales `τ_e = 2F_e ε` lie below the parent
margins for small `ε`, and with `Q ≍ N^ε`, `Q ≥ K_q^2`, they satisfy the window
`Q^{F_e} ≤ N^{τ_e} ≤ Q^{3F_e}`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Parameters GelfondSarnak.Targets GelfondSarnak.Drawing Filter Polynomial
open scoped BigOperators
open Classical

/-- Paper: c:upper-tree. The leaf scale window. -/
theorem cupU_window {N Q ε Kq F : ℝ} (hN : 1 ≤ N) (hF : 0 ≤ F) (hKq : 1 ≤ Kq) (hQK : Kq ^ 2 ≤ Q)
    (h1 : N ^ ε ≤ Kq * Q) (h2 : Q ≤ Kq * N ^ ε) :
    Q ^ F ≤ N ^ (2 * F * ε) ∧ N ^ (2 * F * ε) ≤ Q ^ (3 * F) := by
  have hQ0 : 0 ≤ Q := by nlinarith
  have hN0 : 0 ≤ N := by linarith
  have hsq : Kq ≤ Real.sqrt Q := Real.le_sqrt_of_sq_le hQK
  have hsq0 : 0 ≤ Real.sqrt Q := Real.sqrt_nonneg Q
  have hQs : Real.sqrt Q * Real.sqrt Q = Q := Real.mul_self_sqrt hQ0
  have hNe : N ^ (2 * F * ε) = (N ^ ε) ^ (2 * F) := by
    rw [← Real.rpow_mul hN0]; ring_nf
  have hsqrt : Real.sqrt Q = Q ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow Q
  have hNε0 : 0 ≤ N ^ ε := Real.rpow_nonneg hN0 _
  rw [hNe]
  constructor
  · have hlow : Real.sqrt Q ≤ N ^ ε := by
      have : Kq * Real.sqrt Q ≤ Kq * N ^ ε := by nlinarith
      exact le_of_mul_le_mul_left this (by linarith)
    calc Q ^ F = (Real.sqrt Q) ^ (2 * F) := by
          rw [hsqrt, ← Real.rpow_mul hQ0]; ring_nf
      _ ≤ (N ^ ε) ^ (2 * F) := Real.rpow_le_rpow hsq0 hlow (by linarith)
  · have hup : N ^ ε ≤ Q ^ (3 / 2 : ℝ) := by
      have : Q ^ (3 / 2 : ℝ) = Real.sqrt Q * Q := by
        rw [hsqrt, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add' hQ0 (by norm_num),
          Real.rpow_one]
      rw [this]
      nlinarith
    calc (N ^ ε) ^ (2 * F) ≤ (Q ^ (3 / 2 : ℝ)) ^ (2 * F) :=
          Real.rpow_le_rpow hNε0 hup (by linarith)
      _ = Q ^ (3 * F) := by rw [← Real.rpow_mul hQ0]; ring_nf

namespace CUpUPar

variable (p : CUpUPar) (F₀ : ℝ)

/-- The smallest parent scale of a leaf. -/
def nuMin : ℝ :=
  Finset.univ.inf' ⟨⟨0, p.K_pos⟩, Finset.mem_univ _⟩ (fun e : Fin p.K => p.nuI (p.par (p.leafNode e)))

theorem nuMin_pos : 0 < p.nuMin := by
  unfold nuMin
  obtain ⟨e, _, he⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ)
    ⟨⟨0, p.K_pos⟩, Finset.mem_univ _⟩ (fun e : Fin p.K => p.nuI (p.par (p.leafNode e)))
  rw [he]
  exact p.nuI_pos _

theorem nuMin_le (e : Fin p.K) : p.nuMin ≤ p.nuI (p.par (p.leafNode e)) :=
  Finset.inf'_le _ (Finset.mem_univ e)

theorem Fl_le_Emax (e : Fin p.K) : (p.Fl F₀ e : ℝ) ≤ p.Emax F₀ := by
  have h := p.El_le_Emax F₀ e
  have : p.Fl F₀ e ≤ p.El F₀ e := by unfold El; omega
  exact_mod_cast this.trans h

theorem Fl_pos (e : Fin p.K) : (0 : ℝ) < p.Fl F₀ e := by
  have : 1 ≤ p.Fl F₀ e := Nat.one_le_iff_ne_zero.mpr (by
    unfold CUpUPar.Fl cupLeafF; have := p.hs; simp; omega)
  exact_mod_cast this

/-- The leaf scales `τ_e = 2 F_e ε`. -/
def tauL (ε : ℝ) (e : Fin p.K) : ℝ := 2 * (p.Fl F₀ e : ℝ) * ε

/-- The scale bound on `ε`. -/
def epsScale : ℝ := p.lam / 2 ^ p.s * p.nuMin / 1000000 / (2 * (p.Emax F₀ : ℝ) + 2)

theorem epsScale_pos : 0 < p.epsScale F₀ := by
  unfold epsScale
  have := p.lam_pos
  have := p.nuMin_pos
  positivity

theorem leafScaleOK {ε : ℝ} (hε : 0 < ε) (hε₀ : ε ≤ p.epsScale F₀) :
    p.LeafScaleOK (p.tauL F₀ ε) := by
  intro e
  have hF := p.Fl_pos F₀ e
  have hFE := p.Fl_le_Emax F₀ e
  refine ⟨by unfold tauL; positivity, ?_⟩
  unfold tauL
  have hlam := p.lam_pos
  have hmin := p.nuMin_le e
  have hE0 : (0 : ℝ) < 2 * (p.Emax F₀ : ℝ) + 2 := by positivity
  have h1 : 2 * (p.Fl F₀ e : ℝ) * ε ≤ (2 * (p.Emax F₀ : ℝ) + 2) * ε := by nlinarith
  have h2 : (2 * (p.Emax F₀ : ℝ) + 2) * ε ≤ p.lam / 2 ^ p.s * p.nuMin / 1000000 := by
    unfold epsScale at hε₀
    rw [le_div_iff₀ hE0] at hε₀
    linarith
  have h3 : p.lam / 2 ^ p.s * p.nuMin / 1000000 ≤
      p.lam / 2 ^ p.s * p.nuI (p.par (p.leafNode e)) / 1000000 := by
    gcongr
  linarith

end CUpUPar

end GelfondSarnak.PisotNumeration
