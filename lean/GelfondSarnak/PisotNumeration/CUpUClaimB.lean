import GelfondSarnak.PisotNumeration.CUpUBudget

/-!
# The claims of c:upper-tree with explicit bounds

Paper: c:upper-tree, "Claim". The claim budget with `δ_v = N^{-γ_{par v}/2}`, hence the
claims at every node under the numerical conditions `NumOK`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Parameters GelfondSarnak.Targets GelfondSarnak.Drawing Filter Polynomial
open scoped BigOperators
open Classical

namespace CUpUDat

variable {p : CUpUPar} {dstar : ℕ} (D : CUpUDat p dstar) (τL : Fin p.K → ℝ)

theorem root_ineq {Yh : ℝ} (H : D.NumOK Yh) (v : Fin p.n) (hv : p.par v = 0) :
    p.d * (D.CA * D.Q ^ D.C₀ * D.N ^ ((p.nd v).parentGamma / 20)) *
      D.N ^ (-nodeGamma (p.lam / 2 ^ p.s) 1 p.d p.s) ≤ D.delta v := by
  have hN := H.hN
  have hN0 : 0 < D.N := by linarith
  set r := rootGamma p.fixed with hr
  have hpg : (p.nd v).parentGamma = r := by rw [p.parentGamma_eq, hv, p.gamI_zero]
  have hdel : D.delta v = D.N ^ (-(r / 2)) := by unfold delta; rw [hv, p.gamI_zero]
  rw [hpg, hdel]
  have hmr : minimumGamma p.fixed ≤ r := minimumGamma_le_root p.fixed
  have hm0 := minimumGamma_pos p.fixed
  have hr' := p.rootGamma_le'
  have hCA := H.hCA
  have hQ0 : 0 ≤ D.Q ^ D.C₀ := Real.rpow_nonneg (by linarith [H.hQ]) _
  have hC1 : ((p.d : ℝ) + 1) * (D.CA + 1) ≤ D.Cbig := by
    have h := D.Cbig_ge H
    have h1 : (1 : ℝ) ≤ (((p.n : ℝ) + 2) ^ p.n) ^ p.s * ((p.n : ℝ) + p.s + 1) ^ p.s := by
      have a1 : (1 : ℝ) ≤ (((p.n : ℝ) + 2) ^ p.n) ^ p.s := one_le_pow₀ (one_le_pow₀ (by linarith))
      have a2 : (1 : ℝ) ≤ ((p.n : ℝ) + p.s + 1) ^ p.s := one_le_pow₀ (by linarith)
      nlinarith
    have h0 : 0 ≤ ((p.d : ℝ) + 1) * (D.CA + 1) := by positivity
    nlinarith
  have e1 : p.d * (D.CA * D.Q ^ D.C₀ * D.N ^ (r / 20)) *
      D.N ^ (-nodeGamma (p.lam / 2 ^ p.s) 1 p.d p.s) ≤
      ((p.d : ℝ) + 1) * ((D.CA + 1) * D.N ^ (minimumGamma p.fixed / 100) * D.N ^ (r / 20)) *
        D.N ^ (-r) := by
    gcongr
    all_goals first | exact H.hQC | linarith
  have e2 : ((p.d : ℝ) + 1) * ((D.CA + 1) * D.N ^ (minimumGamma p.fixed / 100) * D.N ^ (r / 20)) *
      D.N ^ (-r) = ((p.d : ℝ) + 1) * (D.CA + 1) *
        D.N ^ (minimumGamma p.fixed / 100 + r / 20 + -r) := by
    rw [Real.rpow_add hN0, Real.rpow_add hN0]; ring
  have e3 : ((p.d : ℝ) + 1) * (D.CA + 1) * D.N ^ (minimumGamma p.fixed / 100 + r / 20 + -r) ≤
      D.Cbig * D.N ^ (minimumGamma p.fixed / 100 + r / 20 + -r) :=
    mul_le_mul_of_nonneg_right hC1 (by positivity)
  have e4 := cupU_exp_key (a := minimumGamma p.fixed / 100 + r / 20 + -r) (b := -(r / 2)) hN
    H.hbig (by linarith)
  have e5 : 0 ≤ D.N ^ (-(r / 2)) := by positivity
  linarith

/-- Paper: c:upper-tree. The claim budget. -/
def budget (hR : p.ReturnsAt dstar τL D.N) (hroot : D.RootTests) {Yh : ℝ} (H : D.NumOK Yh)
    {Tmax : ℕ} {Ybd : Fin p.K → ℝ} (hYb : ∀ e, Ybd e ≤ Yh) (hT : (Tmax : ℝ) ≤ Yh) :
    D.ClaimBudget τL Tmax Ybd D.delta where
  bnd := D.bndT Yh
  hbnd := fun ι0 y hy => D.Tv_bound τL H.hN hR hroot ι0 y H.hY1 (fun e => (hy e).trans (hYb e))
  U := fun u => ((p.n : ℝ) + 2) ^ p.n *
    D.N ^ (3 * p.gamI (u.val + 1) / (1000 * (p.s : ℝ) ^ 2)) * Yh
  hU1 := fun u => by
    have a1 : (1 : ℝ) ≤ ((p.n : ℝ) + 2) ^ p.n := one_le_pow₀ (by linarith)
    have a2 : (1 : ℝ) ≤ D.N ^ (3 * p.gamI (u.val + 1) / (1000 * (p.s : ℝ) ^ 2)) :=
      Real.one_le_rpow H.hN (by have := p.gamI_pos' (u.val + 1) (by omega); positivity)
    have := mul_le_mul a1 a2 (by norm_num) (by linarith)
    have := mul_le_mul this H.hY1 (by norm_num) (by linarith)
    linarith
  hUT := fun u => by
    have a1 : (1 : ℝ) ≤ ((p.n : ℝ) + 2) ^ p.n := one_le_pow₀ (by linarith)
    have a2 : (1 : ℝ) ≤ D.N ^ (3 * p.gamI (u.val + 1) / (1000 * (p.s : ℝ) ^ 2)) :=
      Real.one_le_rpow H.hN (by have := p.gamI_pos' (u.val + 1) (by omega); positivity)
    have := mul_le_mul a1 a2 (by norm_num) (by linarith)
    have hY := H.hY1
    nlinarith
  hUw := fun u q hq hq1 => by
    have hY := H.hY1
    have a2 : (1 : ℝ) ≤ D.N ^ (3 * p.gamI (u.val + 1) / (1000 * (p.s : ℝ) ^ 2)) :=
      Real.one_le_rpow H.hN (by have := p.gamI_pos' (u.val + 1) (by omega); positivity)
    unfold bndT
    split_ifs with hw
    · have hl := p.nu_later_le u ⟨u.val + q, hw⟩ (by simp only; omega)
      simp only at hl
      have b1 : ((p.n : ℝ) + 2) ^ (p.n - (u.val + q)) ≤ ((p.n : ℝ) + 2) ^ p.n :=
        pow_le_pow_right₀ (by linarith) (by omega)
      have b2 : D.N ^ (3 * p.nuI (u.val + q + 1)) ≤
          D.N ^ (3 * p.gamI (u.val + 1) / (1000 * (p.s : ℝ) ^ 2)) :=
        Real.rpow_le_rpow_of_exponent_le H.hN (by
          have : 3 * p.nuI (u.val + q + 1) ≤ 3 * (p.gamI (u.val + 1) / (1000 * (p.s : ℝ) ^ 2)) := by
            linarith
          linarith [show 3 * (p.gamI (u.val + 1) / (1000 * (p.s : ℝ) ^ 2)) =
            3 * p.gamI (u.val + 1) / (1000 * (p.s : ℝ) ^ 2) by ring])
      gcongr
      all_goals first | exact Real.rpow_nonneg (by linarith [H.hN]) _ | linarith
    · have a1 : (1 : ℝ) ≤ ((p.n : ℝ) + 2) ^ p.n := one_le_pow₀ (by linarith)
      have := mul_le_mul a1 a2 (by norm_num) (by linarith)
      nlinarith
  T0 := fun u => ((p.n : ℝ) + 2) ^ p.n * D.N ^ (3 * p.nuI (u.val + 1)) * Yh
  hT01 := fun u => by
    have a1 : (1 : ℝ) ≤ ((p.n : ℝ) + 2) ^ p.n := one_le_pow₀ (by linarith)
    have a2 : (1 : ℝ) ≤ D.N ^ (3 * p.nuI (u.val + 1)) :=
      Real.one_le_rpow H.hN (by have := p.nuI_pos (u.val + 1); positivity)
    have := mul_le_mul a1 a2 (by norm_num) (by linarith)
    have := mul_le_mul this H.hY1 (by norm_num) (by linarith)
    linarith
  ht0 := fun ι0 y hy u v _ => by
    have hyY : ∀ e, |(y e : ℝ)| ≤ Yh := fun e => (hy e).trans (hYb e)
    have hbud := D.budget_ineq τL H.hN hR hroot ι0 y H.hY1 hyY (p.recNode u)
    have hTv := D.Tv_bound τL H.hN hR hroot ι0 y H.hY1 hyY
    have hterm : ∀ j : Fin p.n, |((if p.par j = (p.recNode u).val + 1 then
        D.mult τL ι0 j * D.Tv τL ι0 y j else 0 : ℤ) : ℝ)| ≤
        if p.par j = (p.recNode u).val + 1 then |(D.mult τL ι0 j : ℝ)| * D.bndT Yh j else 0 := by
      intro j
      split_ifs
      · push_cast; rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hTv j) (abs_nonneg _)
      · simp
    have hnn : ∀ j : Fin p.n, 0 ≤ (if p.par j = (p.recNode u).val + 1 then
        |(D.mult τL ι0 j : ℝ)| * D.bndT Yh j else 0) := by
      intro j
      split_ifs
      · exact mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans (hTv j))
      · exact le_rfl
    have hsum : |((∑ j ∈ Finset.univ.erase v, if p.par j = (p.recNode u).val + 1 then
        D.mult τL ι0 j * D.Tv τL ι0 y j else 0 : ℤ) : ℝ)| ≤ ∑ j : Fin p.n,
        if p.par j = (p.recNode u).val + 1 then |(D.mult τL ι0 j : ℝ)| * D.bndT Yh j else 0 := by
      push_cast
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans (Finset.sum_le_sum (fun j _ => ?_)) (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset v Finset.univ) (fun j _ _ => hnn j))
      have := hterm j
      push_cast at this
      exact this
    have hb : D.bndT Yh (p.recNode u) ≤
        ((p.n : ℝ) + 2) ^ p.n * D.N ^ (3 * p.nuI (u.val + 1)) * Yh := by
      unfold bndT
      rw [if_pos (show (p.recNode u).val < p.P from u.isLt)]
      have b1 : ((p.n : ℝ) + 2) ^ (p.n - (p.recNode u).val) ≤ ((p.n : ℝ) + 2) ^ p.n :=
        pow_le_pow_right₀ (by linarith) (by omega)
      have : 0 ≤ D.N ^ (3 * p.nuI (u.val + 1)) * Yh :=
        mul_nonneg (Real.rpow_nonneg (by linarith [H.hN]) _) (by linarith [H.hY1])
      have := mul_le_mul_of_nonneg_right b1 this
      simp only [CUpUPar.recNode] at this ⊢
      linarith
    calc _ ≤ |(D.inp ι0 y (p.recNode u) : ℝ)| + |((∑ j ∈ Finset.univ.erase v,
          if p.par j = (p.recNode u).val + 1 then
            D.mult τL ι0 j * D.Tv τL ι0 y j else 0 : ℤ) : ℝ)| := by
          push_cast; exact abs_add_le _ _
      _ ≤ _ := by linarith
  hδ0 := fun i => by unfold delta; have := H.hN; positivity
  hCA := H.hCA
  hQ := by linarith [H.hQ]
  hroot := fun v hv => D.root_ineq H v hv
  hrec := fun v u hv => D.rec_ineq H v u hv

end CUpUDat

end GelfondSarnak.PisotNumeration
