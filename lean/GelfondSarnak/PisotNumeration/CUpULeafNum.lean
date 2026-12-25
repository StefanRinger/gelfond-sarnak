import GelfondSarnak.PisotNumeration.CUpUNumer

/-!
# The numerical leaf conditions of c:upper-tree

Paper: c:upper-tree, "Leaf laws and stability". From `Y_e ≥ Q^{10F_e}/2`, `B_e ≤ Q^{2F_e}`,
`c_grid Q ≤ R_b ≤ 2Q^{10}` and polynomial inequalities in `Q` (true for large `Q`), the
conditions `LeafOK` of the leaf iteration hold.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Parameters GelfondSarnak.Targets GelfondSarnak.Drawing Filter Polynomial
open scoped BigOperators
open Classical

namespace CUpUDat

variable {p : CUpUPar} {dstar : ℕ} (D : CUpUDat p dstar) (τL : Fin p.K → ℝ) (F₀ : ℝ)

theorem Yl_ge (hQ : 1 ≤ D.Q) (e : Fin p.K) : D.Q ^ p.El F₀ e / 2 ≤ (D.Yl F₀ e : ℝ) :=
  cupU_floor_half (one_le_pow₀ hQ)

theorem Yl_le (hQ : 1 ≤ D.Q) (e : Fin p.K) : (D.Yl F₀ e : ℝ) ≤ D.Q ^ p.El F₀ e := by
  unfold Yl
  have h1 : (1 : ℝ) ≤ D.Q ^ p.El F₀ e := one_le_pow₀ hQ
  rcases le_total 1 ⌊D.Q ^ p.El F₀ e⌋₊ with h | h
  · rw [max_eq_right h]; exact Nat.floor_le (by linarith)
  · rw [max_eq_left h]; push_cast; exact h1

theorem Bl_le (hQ : 1 ≤ D.Q) (e : Fin p.K) : (D.Bl F₀ e : ℝ) ≤ D.Q ^ (2 * p.Fl F₀ e) := by
  unfold Bl
  have h1 : (1 : ℝ) ≤ D.Q ^ (2 * p.Fl F₀ e) := one_le_pow₀ hQ
  rcases le_total 1 ⌊D.Q ^ (2 * p.Fl F₀ e)⌋₊ with h | h
  · rw [max_eq_right h]; exact Nat.floor_le (by linarith)
  · rw [max_eq_left h]; push_cast; exact h1

theorem delta_le (hN : 1 ≤ D.N) (i : Fin p.n) :
    D.delta i ≤ D.N ^ (-(minimumGamma p.fixed / 2)) := by
  unfold delta
  apply Real.rpow_le_rpow_of_exponent_le hN
  have := p.minimumGamma_le_gamI (c := p.par i) (p.par_le_P i)
  linarith

/-- Paper: c:upper-tree. The numerical leaf conditions. -/
theorem leafOK_of (d₀ : ℕ) (R : D.ι → ℕ) (T : ℕ) (A₁ : ℕ) (cgrid : ℝ)
    (hna : ∀ e : Fin p.K, (D.leafSys τL F₀).na d₀ e ≤ A₁)
    (hN : 1 ≤ D.N) (hQ2 : 2 ≤ D.Q) (hTQ : (T : ℝ) ≤ D.Q ^ F₀)
    (hRb : ∀ b, cgrid * D.Q ≤ R b ∧ (R b : ℝ) ≤ 2 * D.Q ^ 10) (hcg4 : 4 ≤ cgrid * D.Q)
    (hL1 : ∀ e, 2 ^ 7 * D.Q ^ (60 + 2 * p.Fl F₀ e) ≤ D.Q ^ (10 * p.Fl F₀ e))
    (hL2 : ∀ e, 2 * ((A₁ : ℝ) + 2) * D.Q ^ (2 * p.Fl F₀ e) ≤ D.Q ^ (10 * p.Fl F₀ e))
    (hσQ : 4 * bR (p := p) * D.Q ^ 10 ≤ 3 / 4 * D.Q ^ 24)
    (hδQ : (p.s : ℝ) * 3 ^ p.s * 2 ^ 10 * D.Q ^ (p.Emax F₀ * p.s + 100) ≤
      D.N ^ (minimumGamma p.fixed / 2)) :
    D.LeafOK τL F₀ d₀ R T := by
  have hQ1 : 1 ≤ D.Q := by linarith
  have hQ0 : 0 < D.Q := by linarith
  have hR4 : ∀ b, 4 ≤ R b := fun b => by
    have : (4 : ℝ) ≤ R b := hcg4.trans (hRb b).1
    exact_mod_cast this
  have hEl : ∀ e, p.El F₀ e = 10 * p.Fl F₀ e := fun e => rfl
  refine ⟨hQ2, hN, ?_, hR4, ?_, ?_, ?_, ?_, ?_⟩
  · -- `T ≤ U_e`
    intro e
    refine hTQ.trans ?_
    unfold Ul
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hQ1 (p.F₀_le_Enext F₀ e)
  · -- `R^6 B ≤ Y`
    intro e b
    have hR0 : (0 : ℝ) ≤ R b := by positivity
    have h1 : ((R b : ℝ)) ^ 6 * (1 * (D.Bl F₀ e : ℝ)) ≤ (2 * D.Q ^ 10) ^ 6 * D.Q ^ (2 * p.Fl F₀ e) := by
      rw [one_mul]
      exact mul_le_mul (pow_le_pow_left₀ hR0 (hRb b).2 6) (D.Bl_le F₀ hQ1 e) (by positivity)
        (by positivity)
    have h2 : (2 * D.Q ^ 10) ^ 6 * D.Q ^ (2 * p.Fl F₀ e) = 2 ^ 6 * D.Q ^ (60 + 2 * p.Fl F₀ e) := by
      rw [mul_pow, ← pow_mul, pow_add]; ring
    have h3 := D.Yl_ge F₀ hQ1 e
    rw [hEl] at h3
    have h4 := hL1 e
    have : ((R b : ℝ)) ^ 6 * (1 * (D.Bl F₀ e : ℝ)) ≤ D.Yl F₀ e := by linarith
    exact_mod_cast this
  · -- margin
    intro e
    have h1 : (1 : ℝ) ≤ D.Bl F₀ e := by exact_mod_cast D.Bl_pos F₀ e
    have h2 := D.Bl_le F₀ hQ1 e
    have h3 : ((D.leafSys τL F₀).na d₀ e : ℝ) ≤ A₁ := by exact_mod_cast hna e
    have h4 := D.Yl_ge F₀ hQ1 e
    rw [hEl] at h4
    have h5 := hL2 e
    push_cast
    have : (1 : ℝ) + ((D.leafSys τL F₀).na d₀ e + 1) * (1 * D.Bl F₀ e) ≤
        ((A₁ : ℝ) + 2) * D.Q ^ (2 * p.Fl F₀ e) := by
      have : 0 ≤ ((D.leafSys τL F₀).na d₀ e : ℝ) := by positivity
      nlinarith
    linarith
  · -- shift
    intro e
    have h1 : (1 : ℝ) ≤ D.Bl F₀ e := by exact_mod_cast D.Bl_pos F₀ e
    have h2 := D.Bl_le F₀ hQ1 e
    have h3 : ((D.leafSys τL F₀).na d₀ e : ℝ) ≤ A₁ := by exact_mod_cast hna e
    have h4 := D.Yl_ge F₀ hQ1 e
    rw [hEl] at h4
    have h5 := hL2 e
    have : (1 : ℝ) * (D.leafSys τL F₀).na d₀ e * D.Bl F₀ e ≤ D.Yl F₀ e := by
      have : 0 ≤ ((D.leafSys τL F₀).na d₀ e : ℝ) := by positivity
      have : (1 : ℝ) * (D.leafSys τL F₀).na d₀ e * D.Bl F₀ e ≤ ((A₁ : ℝ) + 2) * D.Q ^ (2 * p.Fl F₀ e) := by
        nlinarith
      linarith
    exact_mod_cast this
  · -- `s δ (3Y)^s ≤ R^{-10}`
    intro e b
    have hδ := D.delta_le hN (p.leafNode e)
    have hδ0 : 0 ≤ D.delta (p.leafNode e) := by unfold delta; positivity
    have hY := D.Yl_le F₀ hQ1 e
    have hYE : D.Q ^ p.El F₀ e ≤ D.Q ^ p.Emax F₀ := pow_le_pow_right₀ hQ1 (p.El_le_Emax F₀ e)
    have h3Y : (3 * (D.Yl F₀ e : ℝ)) ^ p.s ≤ 3 ^ p.s * D.Q ^ (p.Emax F₀ * p.s) := by
      rw [mul_pow, pow_mul]
      gcongr
      linarith
    have hR0 : (0 : ℝ) < R b := by have := hR4 b; exact_mod_cast (by omega : 0 < R b)
    have hR10 : (R b : ℝ) ^ 10 ≤ 2 ^ 10 * D.Q ^ 100 := by
      calc (R b : ℝ) ^ 10 ≤ (2 * D.Q ^ 10) ^ 10 := pow_le_pow_left₀ hR0.le (hRb b).2 10
        _ = 2 ^ 10 * D.Q ^ 100 := by rw [mul_pow, ← pow_mul]
    have hNm : D.N ^ (-(minimumGamma p.fixed / 2)) * D.N ^ (minimumGamma p.fixed / 2) = 1 := by
      rw [← Real.rpow_add (by linarith)]; simp
    rw [le_div_iff₀ (by positivity)]
    have hs0 : (0 : ℝ) ≤ p.s := by positivity
    calc (p.s : ℝ) * D.delta (p.leafNode e) * (3 * (D.Yl F₀ e : ℝ)) ^ p.s * (R b : ℝ) ^ 10 ≤
          (p.s : ℝ) * D.N ^ (-(minimumGamma p.fixed / 2)) * (3 ^ p.s * D.Q ^ (p.Emax F₀ * p.s)) *
            (2 ^ 10 * D.Q ^ 100) := by
          gcongr
      _ = D.N ^ (-(minimumGamma p.fixed / 2)) *
          ((p.s : ℝ) * 3 ^ p.s * 2 ^ 10 * D.Q ^ (p.Emax F₀ * p.s + 100)) := by
          rw [pow_add]; ring
      _ ≤ D.N ^ (-(minimumGamma p.fixed / 2)) * D.N ^ (minimumGamma p.fixed / 2) :=
          mul_le_mul_of_nonneg_left hδQ (by positivity)
      _ = 1 := hNm
  · -- `σ ≤ 1`
    intro e b
    unfold sig
    have hR0 : (4 : ℝ) ≤ R b := by exact_mod_cast hR4 b
    have hRp : (0 : ℝ) < R b := by linarith
    have h1 : 1 / (R b : ℝ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hRp (by norm_num)]; linarith
    have hb0 : 0 ≤ bR (p := p) := by unfold bR; positivity
    have hQ24 : 0 < D.Q ^ 24 := by positivity
    have h2 : bR (p := p) * 2 * (D.Q ^ 24)⁻¹ * R b ≤ 3 / 4 := by
      have h3 : bR (p := p) * 2 * (D.Q ^ 24)⁻¹ * R b ≤ bR (p := p) * 2 * (D.Q ^ 24)⁻¹ * (2 * D.Q ^ 10) :=
        mul_le_mul_of_nonneg_left (hRb b).2 (by positivity)
      have h4 : bR (p := p) * 2 * (D.Q ^ 24)⁻¹ * (2 * D.Q ^ 10) = (4 * bR (p := p) * D.Q ^ 10) / D.Q ^ 24 := by
        field_simp; ring
      rw [h4] at h3
      have h5 : 4 * bR (p := p) * D.Q ^ 10 / D.Q ^ 24 ≤ 3 / 4 := by
        rw [div_le_iff₀ hQ24]; linarith
      linarith
    linarith

end CUpUDat

end GelfondSarnak.PisotNumeration
