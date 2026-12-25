import GelfondSarnak.PisotNumeration.CUpUEps

/-!
# The eventual numerical conditions of c:upper-tree

Paper: c:upper-tree, "for all sufficiently large `N`". The finitely many numerical conditions
used for one datum hold for all large `Q` (`QGood`), resp. for all large `N` and all
`Q ≍ N^ε` (`NGood`), once `ε` is small.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Parameters GelfondSarnak.Targets GelfondSarnak.Drawing Filter Polynomial
open scoped BigOperators
open Classical

namespace CUpUPar

variable (p : CUpUPar) (F₀ cgrid Kq : ℝ) (Amax : ℕ)

/-- The conditions for large `Q`. -/
def QGood (Q : ℝ) : Prop :=
  2 ≤ Q ∧ 4 ≤ cgrid * Q ∧ Kq ^ 2 ≤ Q ∧ p.CharEv F₀ Q ∧
    (∀ e, 2 ^ 7 * Q ^ (60 + 2 * p.Fl F₀ e) ≤ Q ^ (10 * p.Fl F₀ e)) ∧
    (∀ e, 2 * ((Amax : ℝ) + 2) * Q ^ (2 * p.Fl F₀ e) ≤ Q ^ (10 * p.Fl F₀ e)) ∧
    4 * CUpUDat.bR (p := p) * Q ^ 10 ≤ 3 / 4 * Q ^ 24

theorem Fl_big (e : Fin p.K) : 10 ^ 10 ≤ p.Fl F₀ e := by
  unfold Fl
  exact cupU_leafF_ge _ _ _ _ (by have := p.hs; omega)

theorem qgood_eventually (hcg : 0 < cgrid) : ∀ᶠ Q : ℝ in atTop, p.QGood F₀ cgrid Kq Amax Q := by
  have hb0 : 0 ≤ CUpUDat.bR (p := p) := by unfold CUpUDat.bR; positivity
  set M : ℝ := 2 + 4 / cgrid + Kq ^ 2 + 2 ^ 7 + 2 * ((Amax : ℝ) + 2) + 16 * CUpUDat.bR (p := p)
    with hM
  have h4c : 0 ≤ 4 / cgrid := by positivity
  have hK2 : 0 ≤ Kq ^ 2 := by positivity
  have hA0 : (0 : ℝ) ≤ Amax := by positivity
  filter_upwards [p.charEv_eventually F₀, eventually_ge_atTop M] with Q hc hQ
  have hQ2 : 2 ≤ Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  refine ⟨hQ2, ?_, by linarith, hc, fun e => ?_, fun e => ?_, ?_⟩
  · have : 4 / cgrid ≤ Q := by linarith
    rw [div_le_iff₀ hcg] at this
    linarith
  · have := p.Fl_big F₀ e
    exact cupU_pow_gap (by omega) hQ1 (by linarith)
  · have := p.Fl_big F₀ e
    exact cupU_pow_gap (by omega) hQ1 (by linarith)
  · have h := cupU_pow_gap (M := 16 / 3 * CUpUDat.bR (p := p)) (a := 10) (b := 24) (by norm_num)
      hQ1 (by linarith)
    linarith

variable (dstar : ℕ) (ε CA C₀ : ℝ)

/-- The constant `Cbig` of the claim budget, from the fixed parameters. -/
def CbigP : ℝ := ((p.d : ℝ) + 1) * (CA + 1) * ((p.s : ℝ) + 1) * 2 ^ p.s *
  (((p.n : ℝ) + 2) ^ p.n) ^ p.s * ((p.n : ℝ) + p.s + 1) ^ p.s

/-- The absorbed powers of `Q`. -/
def QPow (N Q : ℝ) : Prop :=
  Q ^ C₀ ≤ N ^ (minimumGamma p.fixed / 100) ∧
  2 ^ p.s * Q ^ ((p.Emax F₀ * p.s : ℕ) : ℝ) ≤ N ^ (minimumGamma p.fixed / 100) ∧
  (p.s : ℝ) * 3 ^ p.s * 2 ^ 10 * Q ^ ((p.Emax F₀ * p.s + 100 : ℕ) : ℝ) ≤
    N ^ (minimumGamma p.fixed / 2) ∧
  2 * (p.n : ℝ) * Q ^ ((p.Emax F₀ : ℕ) : ℝ) ≤ N ^ (23 / 100 : ℝ) ∧
  ((p.P : ℝ) + 1) * 8 * p.n * Q ^ ((p.Emax F₀ + 5 : ℕ) : ℝ) ≤ N ^ (minimumGamma p.fixed / 2)

/-- The conditions for large `N`. -/
def NGood (N : ℝ) : Prop :=
  1 ≤ N ∧ p.ReturnsAt dstar (p.tauL F₀ ε) N ∧
    (∀ Q, N ^ ε ≤ Kq * Q → p.QGood F₀ cgrid Kq Amax Q) ∧
    (∀ Q, 0 ≤ Q → Q ≤ Kq * N ^ ε → p.QPow F₀ C₀ N Q) ∧
    2 * p.CbigP CA ≤ N ^ (minimumGamma p.fixed / 4)

/-- The bound `X` of the absorbed exponents. -/
def Xexp : ℝ := C₀ + (p.Emax F₀ : ℝ) * p.s + p.Emax F₀ + 105

theorem minimumGamma_le_small : minimumGamma p.fixed ≤ 1 / 1000 := by
  have h1 := minimumGamma_le_root p.fixed
  have h2 := p.gamI_le_nuI (c := 0) (by omega)
  rw [p.gamI_zero, p.nuI_zero] at h2
  have := kappa_le_one p.fixed
  linarith

theorem ngood_eventually (hcg : 0 < cgrid) (hKq : 1 ≤ Kq) (hC₀ : 0 ≤ C₀) (hdstar : dstar ≤ p.d)
    (hε : 0 < ε) (hεs : ε ≤ p.epsScale F₀)
    (hεX : ε * p.Xexp F₀ C₀ < minimumGamma p.fixed / 100) :
    ∀ᶠ N : ℝ in atTop, p.NGood F₀ cgrid Kq Amax dstar ε CA C₀ N := by
  have hm0 := minimumGamma_pos p.fixed
  have hm1 := p.minimumGamma_le_small
  have hE0 : (0 : ℝ) ≤ p.Emax F₀ := by positivity
  have hs0 : (0 : ℝ) ≤ p.s := by positivity
  have hX : ∀ a : ℝ, 0 ≤ a → a ≤ p.Xexp F₀ C₀ → ∀ b : ℝ, minimumGamma p.fixed / 100 ≤ b →
      ε * a < b := by
    intro a ha haX b hb
    have : ε * a ≤ ε * p.Xexp F₀ C₀ := mul_le_mul_of_nonneg_left haX hε.le
    linarith
  unfold Xexp at hX
  have hEs : (0 : ℝ) ≤ (p.Emax F₀ : ℝ) * p.s := by positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    p.eventually_returnsAt (dstar := dstar) (τL := p.tauL F₀ ε) hdstar (p.leafScaleOK F₀ hε hεs),
    cupU_Qev (Kq := Kq) hε (by linarith) (p.qgood_eventually F₀ cgrid Kq Amax hcg),
    cupU_absorb (a := C₀) (b := minimumGamma p.fixed / 100) hC₀
      (hX _ hC₀ (by linarith) _ le_rfl) hKq 1,
    cupU_absorb (a := ((p.Emax F₀ * p.s : ℕ) : ℝ)) (b := minimumGamma p.fixed / 100) (by positivity)
      (hX _ (by positivity) (by push_cast; linarith) _ le_rfl) hKq (2 ^ p.s),
    cupU_absorb (a := ((p.Emax F₀ * p.s + 100 : ℕ) : ℝ)) (b := minimumGamma p.fixed / 2)
      (by positivity) (hX _ (by positivity) (by push_cast; linarith) _ (by linarith)) hKq
      ((p.s : ℝ) * 3 ^ p.s * 2 ^ 10),
    cupU_absorb (a := ((p.Emax F₀ : ℕ) : ℝ)) (b := 23 / 100) (by positivity)
      (hX _ (by positivity) (by nlinarith) _ (by linarith)) hKq (2 * (p.n : ℝ)),
    cupU_absorb (a := ((p.Emax F₀ + 5 : ℕ) : ℝ)) (b := minimumGamma p.fixed / 2) (by positivity)
      (hX _ (by positivity) (by push_cast; nlinarith) _ (by linarith)) hKq
      (((p.P : ℝ) + 1) * 8 * p.n),
    cupU_eventually_le_rpow (by positivity : 0 < minimumGamma p.fixed / 4) (2 * p.CbigP CA)]
    with N h1 h2 h3 h4 h5 h6 h7 h8 h9
  refine ⟨h1, h2, h3, fun Q hQ0 hQ => ⟨?_, h5 Q hQ0 hQ, h6 Q hQ0 hQ, h7 Q hQ0 hQ, h8 Q hQ0 hQ⟩, h9⟩
  have := h4 Q hQ0 hQ
  linarith

end CUpUPar

end GelfondSarnak.PisotNumeration
