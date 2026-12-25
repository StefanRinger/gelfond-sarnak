import GelfondSarnak.PisotNumeration.CUpUBound

/-!
# The claim budget of c:upper-tree

Paper: c:upper-tree, "Claim" and "Scales". With `δ_v = N^{-γ_{par v}/2}`, the pending bound
`U_u = (n+2)^n N^{3γ_u/(1000 s^2)} Ŷ` and the own bound `T_u = (n+2)^n N^{3ν_u} Ŷ`, the
recursive inequality of the claim holds once `Q^{C₀}, Ŷ^s ≤ N^{m/100}` and the constants are at
most `N^{m/4}/2`, `m` the minimum contraction of the tree.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Parameters GelfondSarnak.Targets GelfondSarnak.Drawing Filter Polynomial
open scoped BigOperators
open Classical

theorem cupU_exp_key {N m a b C : ℝ} (hN : 1 ≤ N) (hbig : 2 * C ≤ N ^ (m / 4))
    (hab : a + m / 4 ≤ b) : C * N ^ a ≤ N ^ b / 2 := by
  have hN0 : 0 < N := by linarith
  have h1 : C * N ^ a ≤ N ^ (m / 4) / 2 * N ^ a :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h2 : N ^ (m / 4) / 2 * N ^ a = N ^ (a + m / 4) / 2 := by
    rw [Real.rpow_add hN0]; ring
  have h3 : N ^ (a + m / 4) ≤ N ^ b := Real.rpow_le_rpow_of_exponent_le hN hab
  linarith

theorem cupU_rpow_pow {N a : ℝ} (hN : 0 ≤ N) (k : ℕ) : (N ^ a) ^ k = N ^ (a * k) := by
  rw [Real.rpow_mul_natCast hN]

namespace CUpUDat

variable {p : CUpUPar} {dstar : ℕ} (D : CUpUDat p dstar) (τL : Fin p.K → ℝ)

/-- The constant of the claim budget. -/
def Cbig : ℝ := ((p.d : ℝ) + 1) * (D.CA + 1) * ((p.s : ℝ) + 1) * 2 ^ p.s *
  (((p.n : ℝ) + 2) ^ p.n) ^ p.s * ((p.n : ℝ) + p.s + 1) ^ p.s

/-- The numerical conditions of the claim budget. -/
structure NumOK (Yh : ℝ) : Prop where
  hN : 1 ≤ D.N
  hQ : 1 ≤ D.Q
  hCA : 0 ≤ D.CA
  hY1 : 1 ≤ Yh
  hQC : D.Q ^ D.C₀ ≤ D.N ^ (minimumGamma p.fixed / 100)
  hYs : Yh ^ p.s ≤ D.N ^ (minimumGamma p.fixed / 100)
  hbig : 2 * D.Cbig ≤ D.N ^ (minimumGamma p.fixed / 4)

/-- The claim bounds `δ_v = N^{-γ_{par v}/2}`. -/
def delta (i : Fin p.n) : ℝ := D.N ^ (-(p.gamI (p.par i) / 2))

theorem Cbig_ge {Yh : ℝ} (H : D.NumOK Yh) :
    ((p.d : ℝ) + 1) * (D.CA + 1) * ((((p.n : ℝ) + 2) ^ p.n) ^ p.s * ((p.n : ℝ) + p.s + 1) ^ p.s)
      ≤ D.Cbig := by
  unfold Cbig
  have h1 : (1 : ℝ) ≤ ((p.s : ℝ) + 1) * 2 ^ p.s := by
    have : (1 : ℝ) ≤ 2 ^ p.s := one_le_pow₀ (by norm_num)
    nlinarith [(Nat.cast_nonneg p.s : (0 : ℝ) ≤ p.s)]
  have h0 : 0 ≤ ((p.d : ℝ) + 1) * (D.CA + 1) *
      ((((p.n : ℝ) + 2) ^ p.n) ^ p.s * ((p.n : ℝ) + p.s + 1) ^ p.s) := by
    have := H.hCA; positivity
  nlinarith

theorem Cbig_nonneg {Yh : ℝ} (H : D.NumOK Yh) : 0 ≤ D.Cbig := by
  unfold Cbig; have := H.hCA; positivity

set_option maxHeartbeats 1000000 in
/-- Paper: c:upper-tree. The recursive inequality at a child `v` of the processed node `u`. -/
theorem rec_ineq {Yh : ℝ} (H : D.NumOK Yh) (v : Fin p.n) (u : Fin p.P) (hv : p.par v = u.val + 1) :
    p.d * (D.CA * D.Q ^ D.C₀ * D.N ^ ((p.nd v).parentGamma / 20)) *
        (((1 + p.pend u + (p.s - ordR u)).choose (p.s - ordR u) : ℝ) *
          (((p.n : ℝ) + 2) ^ p.n * D.N ^ (3 * p.gamI (u.val + 1) / (1000 * (p.s : ℝ) ^ 2)) * Yh)
            ^ (p.s - ordR u) *
          D.N ^ (-nodeGamma (p.lam / 2 ^ p.s) (p.nuI (u.val + 1)) (cnt u) (ordR u))) +
      (p.s + 1) * 2 ^ p.s * (D.N ^ p.nuI (u.val + 1)) ^ p.s *
        (((p.n : ℝ) + 2) ^ p.n * D.N ^ (3 * p.nuI (u.val + 1)) * Yh) ^ p.s * p.d * 1 *
        D.delta (p.recNode u) ≤ D.delta v := by
  have hN := H.hN
  have hN0 : 0 < D.N := by linarith
  have hN0' : 0 ≤ D.N := hN0.le
  set m := minimumGamma p.fixed with hm
  set γ := p.gamI (u.val + 1) with hγ
  set Γ := p.gamI (p.par (p.recNode u)) with hΓ
  set ν := p.nuI (u.val + 1) with hν
  have hsR := p.sR
  have hmγ : m ≤ γ := p.minimumGamma_le_gamI (by omega)
  have hmΓ : m ≤ Γ := p.minimumGamma_le_gamI (by
    have := p.par_le_P (p.recNode u); omega)
  have hm0 : 0 < m := minimumGamma_pos p.fixed
  have hνΓ : ν ≤ Γ / (1000 * (p.s : ℝ) ^ 2) := p.nu_rec_le u
  have hγΓ : γ ≤ Γ / 1000000 := p.gam_rec_le u
  have hν0 : 0 < ν := p.nuI_pos _
  have hpg : (p.nd v).parentGamma = γ := by rw [p.parentGamma_eq, hv]
  have hγ' : γ ≤ nodeGamma (p.lam / 2 ^ p.s) ν (cnt u) (ordR u) := by
    rw [hγ, p.gamI_rec_eq]; exact p.nodeGamma_le' _ hν0.le _ _
  have hdel : D.delta v = D.N ^ (-(γ / 2)) := by unfold delta; rw [hv]
  have hdelu : D.delta (p.recNode u) = D.N ^ (-(Γ / 2)) := rfl
  rw [hpg, hdel, hdelu]
  have hCb := D.Cbig_ge H
  have hCb0 := D.Cbig_nonneg H
  have hCA := H.hCA
  have hY1 := H.hY1
  -- the first term
  have hbin : ((1 + p.pend u + (p.s - ordR u)).choose (p.s - ordR u) : ℝ) ≤
      ((p.n : ℝ) + p.s + 1) ^ p.s := by
    have h1 := Nat.choose_le_pow (1 + p.pend u + (p.s - ordR u)) (p.s - ordR u)
    have h2 : (1 + p.pend u + (p.s - ordR u)) ^ (p.s - ordR u) ≤ (p.n + p.s + 1) ^ p.s := by
      have := (p.frontier u).2.2.1
      calc (1 + p.pend u + (p.s - ordR u)) ^ (p.s - ordR u) ≤ (p.n + p.s + 1) ^ (p.s - ordR u) :=
            Nat.pow_le_pow_left (by omega) _
        _ ≤ (p.n + p.s + 1) ^ p.s := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast h1.trans h2
  set W := ((p.n : ℝ) + 2) ^ p.n with hW
  have hW1 : 1 ≤ W := one_le_pow₀ (by linarith)
  have hUpow : (W * D.N ^ (3 * γ / (1000 * (p.s : ℝ) ^ 2)) * Yh) ^ (p.s - ordR u) ≤
      W ^ p.s * D.N ^ (3 * γ / (1000 * (p.s : ℝ))) * D.N ^ (m / 100) := by
    have hge : 1 ≤ W * D.N ^ (3 * γ / (1000 * (p.s : ℝ) ^ 2)) * Yh := by
      have : 1 ≤ D.N ^ (3 * γ / (1000 * (p.s : ℝ) ^ 2)) :=
        Real.one_le_rpow hN (by have := p.gamI_pos' (u.val + 1) (by omega); positivity)
      have := mul_le_mul hW1 this (by norm_num) (by linarith)
      nlinarith
    calc _ ≤ (W * D.N ^ (3 * γ / (1000 * (p.s : ℝ) ^ 2)) * Yh) ^ p.s :=
          pow_le_pow_right₀ hge (by omega)
      _ = W ^ p.s * D.N ^ (3 * γ / (1000 * (p.s : ℝ))) * Yh ^ p.s := by
          rw [mul_pow, mul_pow, cupU_rpow_pow hN0']
          congr 2
          congr 1
          field_simp
      _ ≤ _ := by
          gcongr
          exact H.hYs
  have hNg : D.N ^ (-nodeGamma (p.lam / 2 ^ p.s) ν (cnt u) (ordR u)) ≤ D.N ^ (-γ) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hT1 : p.d * (D.CA * D.Q ^ D.C₀ * D.N ^ (γ / 20)) *
      (((1 + p.pend u + (p.s - ordR u)).choose (p.s - ordR u) : ℝ) *
        (W * D.N ^ (3 * γ / (1000 * (p.s : ℝ) ^ 2)) * Yh) ^ (p.s - ordR u) *
        D.N ^ (-nodeGamma (p.lam / 2 ^ p.s) ν (cnt u) (ordR u))) ≤
      D.Cbig * D.N ^ (m / 100 + γ / 20 + (3 * γ / (1000 * (p.s : ℝ)) + m / 100) + -γ) := by
    have hd : (p.d : ℝ) ≤ p.d + 1 := by linarith
    have e1 : p.d * (D.CA * D.Q ^ D.C₀ * D.N ^ (γ / 20)) ≤
        ((p.d : ℝ) + 1) * ((D.CA + 1) * D.N ^ (m / 100) * D.N ^ (γ / 20)) := by
      have hQ0 : 0 ≤ D.Q ^ D.C₀ := Real.rpow_nonneg (by linarith [H.hQ]) _
      gcongr
      all_goals first | exact H.hQC | linarith
    have e2 : ((1 + p.pend u + (p.s - ordR u)).choose (p.s - ordR u) : ℝ) *
        (W * D.N ^ (3 * γ / (1000 * (p.s : ℝ) ^ 2)) * Yh) ^ (p.s - ordR u) *
        D.N ^ (-nodeGamma (p.lam / 2 ^ p.s) ν (cnt u) (ordR u)) ≤
        ((p.n : ℝ) + p.s + 1) ^ p.s *
          (W ^ p.s * D.N ^ (3 * γ / (1000 * (p.s : ℝ))) * D.N ^ (m / 100)) * D.N ^ (-γ) := by
      gcongr
    calc _ ≤ ((p.d : ℝ) + 1) * ((D.CA + 1) * D.N ^ (m / 100) * D.N ^ (γ / 20)) *
          (((p.n : ℝ) + p.s + 1) ^ p.s *
            (W ^ p.s * D.N ^ (3 * γ / (1000 * (p.s : ℝ))) * D.N ^ (m / 100)) * D.N ^ (-γ)) :=
          mul_le_mul e1 e2 (by positivity) (by positivity)
      _ = ((p.d : ℝ) + 1) * (D.CA + 1) * (W ^ p.s * ((p.n : ℝ) + p.s + 1) ^ p.s) *
          D.N ^ (m / 100 + γ / 20 + (3 * γ / (1000 * (p.s : ℝ)) + m / 100) + -γ) := by
          rw [Real.rpow_add hN0, Real.rpow_add hN0, Real.rpow_add hN0, Real.rpow_add hN0]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCb (by positivity)
  have hT1' : D.Cbig * D.N ^ (m / 100 + γ / 20 + (3 * γ / (1000 * (p.s : ℝ)) + m / 100) + -γ) ≤
      D.N ^ (-(γ / 2)) / 2 := by
    apply cupU_exp_key hN H.hbig
    have : 3 * γ / (1000 * (p.s : ℝ)) ≤ 3 * γ / 1000 := by
      apply div_le_div_of_nonneg_left (by linarith) (by norm_num) (by nlinarith)
    linarith
  -- the second term
  have hT2 : (p.s + 1) * 2 ^ p.s * (D.N ^ ν) ^ p.s *
      (W * D.N ^ (3 * ν) * Yh) ^ p.s * p.d * 1 * D.N ^ (-(Γ / 2)) ≤
      D.Cbig * D.N ^ (ν * p.s + (3 * ν * p.s + m / 100) + -(Γ / 2)) := by
    have e : (p.s + 1) * 2 ^ p.s * (D.N ^ ν) ^ p.s *
        (W * D.N ^ (3 * ν) * Yh) ^ p.s * p.d * 1 * D.N ^ (-(Γ / 2)) =
        ((p.s : ℝ) + 1) * 2 ^ p.s * (p.d : ℝ) * W ^ p.s * Yh ^ p.s *
          D.N ^ (ν * p.s + 3 * ν * p.s + -(Γ / 2)) := by
      rw [mul_pow, mul_pow, cupU_rpow_pow hN0', cupU_rpow_pow hN0', Real.rpow_add hN0,
        Real.rpow_add hN0]
      ring
    rw [e]
    set X : ℝ := ((p.s : ℝ) + 1) * 2 ^ p.s with hX
    set Pn : ℝ := D.N ^ (ν * p.s + 3 * ν * p.s + -(Γ / 2)) with hPn
    have hX0 : 0 ≤ X := by positivity
    have hPn0 : 0 ≤ Pn := by positivity
    have hWs : 0 ≤ W ^ p.s := by positivity
    have h1 : (p.d : ℝ) * Yh ^ p.s ≤ ((p.d : ℝ) + 1) * D.N ^ (m / 100) :=
      mul_le_mul (by linarith : (p.d : ℝ) ≤ p.d + 1) H.hYs (pow_nonneg (by linarith) _)
        (by linarith)
    have hsplit : D.N ^ (ν * p.s + (3 * ν * p.s + m / 100) + -(Γ / 2)) = Pn * D.N ^ (m / 100) := by
      rw [hPn, ← Real.rpow_add hN0]; ring_nf
    rw [hsplit]
    have hC2 : X * ((p.d : ℝ) + 1) * W ^ p.s ≤ D.Cbig := by
      unfold Cbig
      rw [← hW]
      have h1 : (1 : ℝ) ≤ (D.CA + 1) * ((p.n : ℝ) + p.s + 1) ^ p.s := by
        have : (1 : ℝ) ≤ ((p.n : ℝ) + p.s + 1) ^ p.s := one_le_pow₀ (by linarith)
        nlinarith
      have h0 : 0 ≤ X * ((p.d : ℝ) + 1) * W ^ p.s := by positivity
      calc X * ((p.d : ℝ) + 1) * W ^ p.s ≤ X * ((p.d : ℝ) + 1) * W ^ p.s *
            ((D.CA + 1) * ((p.n : ℝ) + p.s + 1) ^ p.s) := le_mul_of_one_le_right h0 h1
        _ = _ := by rw [hX]; ring
    calc X * (p.d : ℝ) * W ^ p.s * Yh ^ p.s * Pn = X * W ^ p.s * Pn * ((p.d : ℝ) * Yh ^ p.s) := by
          ring
      _ ≤ X * W ^ p.s * Pn * (((p.d : ℝ) + 1) * D.N ^ (m / 100)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (X * ((p.d : ℝ) + 1) * W ^ p.s) * (Pn * D.N ^ (m / 100)) := by ring
      _ ≤ D.Cbig * (Pn * D.N ^ (m / 100)) := mul_le_mul_of_nonneg_right hC2 (by positivity)
  have hT2' : D.Cbig * D.N ^ (ν * p.s + (3 * ν * p.s + m / 100) + -(Γ / 2)) ≤
      D.N ^ (-(γ / 2)) / 2 := by
    apply cupU_exp_key hN H.hbig
    have h1 : ν * p.s ≤ Γ / 1000 := by
      have : ν * p.s ≤ Γ / (1000 * (p.s : ℝ) ^ 2) * p.s := by gcongr
      have h2 : Γ / (1000 * (p.s : ℝ) ^ 2) * p.s ≤ Γ / 1000 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        have hΓ0 := p.gamI_pos' (p.par (p.recNode u)) (by
          have := p.par_le_P (p.recNode u); omega)
        have hss : (p.s : ℝ) ≤ (p.s : ℝ) ^ 2 := by nlinarith
        have := mul_le_mul_of_nonneg_left hss hΓ0.le
        nlinarith
      linarith
    linarith
  linarith

end CUpUDat

end GelfondSarnak.PisotNumeration
