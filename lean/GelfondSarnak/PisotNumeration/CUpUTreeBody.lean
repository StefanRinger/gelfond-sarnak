import GelfondSarnak.PisotNumeration.CUpUGood
import GelfondSarnak.PisotNumeration.CUpUSimple

/-!
# The tree branch of c:upper-tree

Paper: c:upper-tree, case `s ≥ 2`, `d ≥ 1`. For small `ε` (below the leaf-scale bound and
`m/(100(X+1))`) the constants are `C = cFin`, `c = 1`, `A_max` the number of directions for
`⌊4L_*/ε + 40⌋` labels, and `N₀` from the eventual numerical conditions; every datum is then
handled by the leaf system of its tree (`CUpUDat.datum`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Parameters GelfondSarnak.Targets GelfondSarnak.Drawing Filter Polynomial
open scoped BigOperators
open Classical

/-- Paper: c:upper-tree, the tree branch `s ≥ 2`, `d ≥ 1`. -/
theorem cupU_tree_body (s d₀ ng nS nfam d dstar : ℕ) (C₀ CA cgrid υ F₀ Lstar Kq : ℝ)
    (hs2 : 2 ≤ s) (hd1 : 1 ≤ d) (hdstar : dstar ≤ d) (hC₀ : 0 ≤ C₀) (hCA : 0 ≤ CA)
    (hcg : 0 < cgrid) (hυ : 0 < υ) (hυ1 : υ ≤ 1 / 10) (hL : 0 < Lstar) (hKq : 1 ≤ Kq) :
    CUpUBody s d₀ ng nS nfam d dstar C₀ CA cgrid υ F₀ Lstar Kq := by
  let p : CUpUPar := ⟨s, d, nS, ng, nfam, υ, Lstar, hs2, hd1, hυ, hυ1, hL⟩
  have hm0 := minimumGamma_pos p.fixed
  have hX0 : 0 < p.Xexp F₀ C₀ := by unfold CUpUPar.Xexp; positivity
  refine ⟨min (p.epsScale F₀) (minimumGamma p.fixed / 100 / (p.Xexp F₀ C₀ + 1)),
    lt_min (p.epsScale_pos F₀) (by positivity), ?_⟩
  intro ε hε hεlt
  have hεs : ε ≤ p.epsScale F₀ := (lt_min_iff.1 hεlt).1.le
  have hεX : ε * p.Xexp F₀ C₀ < minimumGamma p.fixed / 100 := by
    have h := (lt_min_iff.1 hεlt).2
    rw [lt_div_iff₀ (by positivity)] at h
    nlinarith
  let Cι : ℕ := ⌊4 * Lstar / ε + 40⌋₊
  let Amax : ℕ := cupTOff (Cι * nS) d₀ p.K
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1
    (p.ngood_eventually F₀ cgrid Kq Amax dstar ε CA C₀ hcg hKq hC₀ hdstar hε hεs hεX)
  refine ⟨CUpUDat.cFin p Amax Cι cgrid, 1, N₀, Amax, one_pos, ?_⟩
  intro N Q hN hNQ hQN ι _ _ grp fam ht v R f P Cl dst R₀ T tw α g₀ hband hcard hRb hf hP _ htw
    hR₀ hR₀N hroot hT1 hTQ
  obtain ⟨hN1, hRet, hQG, hQP, hbig⟩ := hN₀ N hN
  obtain ⟨hQ2, hcg4, hKQ, hchar, hL1, hL2, hσQ⟩ := hQG Q hNQ
  have hQ1 : 1 ≤ Q := by linarith
  have hQ0 : 0 ≤ Q := by linarith
  obtain ⟨pa, pb, pc, pd, pe⟩ := hQP Q hQ0 hQN
  let D : CUpUDat p dstar :=
    CUpUDat.mk N Q C₀ CA ι grp fam ht v P Cl dst R₀ (fun m => Cl g₀ * α m)
  let τL := p.tauL F₀ ε
  have hcardC : Fintype.card ι ≤ Cι := Nat.le_floor hcard
  have hAT : (D.leafSys τL F₀).AT d₀ ≤ Amax :=
    cupTOff_mono_c (Nat.mul_le_mul_right _ hcardC) d₀ p.K
  let Yh : ℝ := 2 * Q ^ p.Emax F₀
  have hQE : (1 : ℝ) ≤ Q ^ p.Emax F₀ := one_le_pow₀ hQ1
  have H : D.NumOK Yh := by
    refine ⟨hN1, hQ1, hCA, by show (1 : ℝ) ≤ 2 * Q ^ p.Emax F₀; linarith, pa, ?_, hbig⟩
    show (2 * Q ^ p.Emax F₀) ^ p.s ≤ _
    rw [Real.rpow_natCast] at pb
    rw [mul_pow, ← pow_mul]
    exact pb
  have hYb : ∀ e, 2 * (D.Yl F₀ e : ℝ) ≤ Yh := by
    intro e
    have h1 := D.Yl_le F₀ hQ1 e
    have h2 : Q ^ p.El F₀ e ≤ Q ^ p.Emax F₀ := pow_le_pow_right₀ hQ1 (p.El_le_Emax F₀ e)
    show 2 * (D.Yl F₀ e : ℝ) ≤ 2 * Q ^ p.Emax F₀
    have : (D.Yl F₀ e : ℝ) ≤ Q ^ p.Emax F₀ := h1.trans h2
    linarith
  have hF₀E : F₀ ≤ (p.Emax F₀ : ℝ) := by
    have h1 := p.F₀_le_Enext F₀ ⟨0, p.K_pos⟩
    have h2 : (p.Enext F₀ ⟨0, p.K_pos⟩ : ℝ) ≤ p.Emax F₀ := by
      exact_mod_cast p.Enext_le_Emax F₀ ⟨0, p.K_pos⟩
    linarith
  have hTY : (T : ℝ) ≤ Yh := by
    have h1 : Q ^ F₀ ≤ Q ^ ((p.Emax F₀ : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ1 hF₀E
    rw [Real.rpow_natCast] at h1
    show (T : ℝ) ≤ 2 * Q ^ p.Emax F₀
    linarith
  have HL : D.LeafOK τL F₀ d₀ R T := by
    refine D.leafOK_of τL F₀ d₀ R T Amax cgrid (fun e => (D.na_le_AT τL F₀ d₀ e).trans hAT)
      hN1 hQ2 hTQ hRb hcg4 hL1 hL2 hσQ ?_
    rw [Real.rpow_natCast] at pc
    exact pc
  have hinhQ : ∀ e, D.Q ^ (p.Fl F₀ e : ℝ) ≤ D.N ^ τL e ∧ D.N ^ τL e ≤ D.Q ^ (3 * (p.Fl F₀ e : ℝ)) :=
    fun e => cupU_window hN1 (p.Fl_pos F₀ e).le hKq hKQ hNQ hQN
  have hC : 1 ≤ CUpUDat.cFin p Amax Cι cgrid := by
    unfold CUpUDat.cFin
    have : 0 ≤ (p.K : ℝ) ^ 2 * ((2 : ℝ) ^ Amax * 2 ^ (2 ^ Amax)) * CUpUDat.cE p Amax Cι cgrid := by
      unfold CUpUDat.cE CUpUDat.bR; positivity
    have : (0 : ℝ) ≤ 2 ^ Amax * 2 ^ (2 ^ Amax) := by positivity
    linarith
  have hN0 : 0 < N := by linarith
  have h4 : (p.n : ℝ) * (D.N ^ (177 / 100 : ℝ) * Yh) ≤ D.N ^ 2 := by
    rw [Real.rpow_natCast] at pd
    show (p.n : ℝ) * (N ^ (177 / 100 : ℝ) * (2 * Q ^ p.Emax F₀)) ≤ N ^ 2
    have e1 : N ^ (177 / 100 : ℝ) * N ^ (23 / 100 : ℝ) = N ^ 2 := by
      rw [← Real.rpow_add hN0, ← Real.rpow_natCast]; norm_num
    have : (p.n : ℝ) * (N ^ (177 / 100 : ℝ) * (2 * Q ^ p.Emax F₀)) =
        N ^ (177 / 100 : ℝ) * (2 * p.n * Q ^ p.Emax F₀) := by ring
    rw [this, ← e1]
    exact mul_le_mul_of_nonneg_left pd (by positivity)
  have hη' : D.etaI Yh ≤ D.Q ^ (-5 : ℝ) := by
    rw [Real.rpow_natCast] at pe
    show ((p.P : ℝ) + 1) * (4 * p.n * (2 * Q ^ p.Emax F₀) * N ^ (-(minimumGamma p.fixed / 2))) ≤
      Q ^ (-5 : ℝ)
    have hQ5 : Q ^ (-5 : ℝ) = (Q ^ 5)⁻¹ := by
      rw [Real.rpow_neg hQ0, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hNm : N ^ (-(minimumGamma p.fixed / 2)) = (N ^ (minimumGamma p.fixed / 2))⁻¹ :=
      Real.rpow_neg hN0.le _
    rw [hQ5, hNm]
    have hNp : 0 < N ^ (minimumGamma p.fixed / 2) := by positivity
    have hQp : 0 < Q ^ 5 := by positivity
    rw [pow_add] at pe
    rw [show ((p.P : ℝ) + 1) * (4 * p.n * (2 * Q ^ p.Emax F₀) * (N ^ (minimumGamma p.fixed / 2))⁻¹) =
      (((p.P : ℝ) + 1) * 8 * p.n * Q ^ p.Emax F₀) / N ^ (minimumGamma p.fixed / 2) by
        field_simp; ring]
    rw [div_le_iff₀ hNp, ← div_eq_inv_mul, le_div_iff₀ hQp]
    linarith
  have hη0 : 0 ≤ D.etaI Yh := by
    unfold CUpUDat.etaI; positivity
  have hη : D.etaI Yh ≤ CUpUDat.cFin p Amax Cι cgrid * D.Q ^ (-5 : ℝ) := by
    have : 0 ≤ D.Q ^ (-5 : ℝ) := by positivity
    nlinarith
  have hfin := D.fin_of τL F₀ d₀ R Amax Cι hcg hAT hcardC hQ2 hRb HL.hR4 hη0 hη'
  exact ⟨_, _, hAT, D.datum τL F₀ d₀ T tw R f _ hN1 hRet hroot hband hP hR₀ hR₀N hT1 htw hf H
    hYb hTY HL hchar hinhQ hC h4 hη hfin⟩

/-- Paper: c:upper-tree (Lemma "Adaptive upper-window elimination"). -/
theorem upperTree_holds : UpperTreeStatement := by
  rw [upperTreeStatement_iff_body]
  intro s d₀ ng nS nfam d dstar C₀ CA cgrid υ F₀ Lstar Kq hs hdstar hC₀ hCA hcg hυ hυ1 _ hL hKq
  by_cases hsd : s = 1 ∨ d = 0
  · exact cupU_simple_body s d₀ ng nS nfam d dstar C₀ CA cgrid υ F₀ Lstar Kq hsd hs hdstar hcg hυ
      hυ1 hKq
  · push Not at hsd
    exact cupU_tree_body s d₀ ng nS nfam d dstar C₀ CA cgrid υ F₀ Lstar Kq (by omega) (by omega)
      hdstar hC₀ hCA hcg hυ hυ1 hL hKq

end GelfondSarnak.PisotNumeration
