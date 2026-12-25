import GelfondSarnak.PisotNumeration.COstLScale

/-!
# Ostrowski local estimate: the lower bound for unit-modulus discarded factors

Paper, c:ostrowski-lower-bound for discarded factors of modulus one:
`𝓛^{2^J} ≤ C (σ + σ^{-2J} 𝒜(c))` for `Q^{-1/10} ≤ σ ≤ 1` and `N ≥ N₀`, from
c:ostrowski-directions (`costc_directions`), `costl_unit_bound` and the numerics.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset MeasureTheory GelfondSarnak

/-- `J ≥ 1` for `ε < 1`: the slot `(g, 2)` exists. -/
lemma costl_J_pos {ng : ℕ} (g₀ : Fin ng) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < costlJ g₀ ε := by
  have hH : 2 ≤ costlH ε := by
    unfold costlH
    have : (1 : ℝ) < 1 / ε := by rw [lt_div_iff₀ hε0]; linarith
    have := Nat.lt_ceil.2 (show ((1 : ℕ) : ℝ) < 1 / ε by simpa using this)
    omega
  unfold costlJ
  refine card_pos.2 ⟨(g₀, 2), ?_⟩
  unfold costlSlots
  refine mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, mem_Icc.2 ⟨by norm_num, hH⟩⟩, ?_⟩
  simp

lemma costl_cubeA_nonneg {a : ℕ → ℕ} (h : ℕ) {r : ℕ} (θ c : Fin r → ℝ) (J : ℕ) :
    0 ≤ costcCubeA a h θ c J :=
  setIntegral_nonneg (MeasurableSet.univ_pi fun _ => measurableSet_Ico) fun _ _ => norm_nonneg _

lemma costl_K₀_nonneg (A J nC : ℕ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) : 0 ≤ costlK₀ A J nC C₀ := by
  unfold costlK₀; positivity

/-- The statement `c:ostrowski-lower-bound` for discarded factors of modulus one. -/
def COstLowerBoundUnitStatement : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), Bounded a A → ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∀ (ng : ℕ) (g₀ : Fin ng) (Cp : Type) [Fintype Cp] [DecidableEq Cp] (grp : Cp → Fin ng)
      (κ₀ : Cp), ∃ (C N₀ : ℝ), ∀ N : ℝ, N₀ ≤ N →
      ∀ (vel : Fin ng → ℝ) (arg : Cp → ℤ → ℝ),
        DirTests a (costlQ ε N) (costlH ε) vel g₀ →
        (∀ κ, COstLAffine a ε N (vel (grp κ)) (arg κ)) →
        ∀ F : Cp → COstLFactors, (∀ κ r w, ‖(F κ).disc r w‖ = 1) →
        ∀ (r : ℕ) (e : Fin r → Cp), Function.Injective e →
          (∀ j, grp (e j) = g₀) → (∀ κ, grp κ = g₀ → ∃ j, e j = κ) →
        ∀ σ : ℝ, costlQ ε N ^ (-(1 / 10) : ℝ) ≤ σ → σ ≤ 1 →
          ‖cupMean (costlT ε N) (fun t =>
              ∏ κ, costlLowerValue a g₀ ε N (grp κ) (F κ) (arg κ t))‖ ^ (2 ^ costlJ g₀ ε) ≤
            C * (σ + σ ^ (-(2 * (costlJ g₀ ε : ℤ))) *
              costcCubeA a (costlh a ε N 1) (fun j => (F (e j)).θ)
                (fun j => alpha a * (arg (e j) 0 - arg κ₀ 0)) (costlJ g₀ ε))

/-- Paper, c:ostrowski-lower-bound (discarded factors of modulus one). -/
theorem costl_lowerBound_unit : COstLowerBoundUnitStatement := by
  intro a A hb ε hε0 hε1 ng g₀ Cp _ _ grp κ₀
  obtain ⟨C₀, hC₀, hdir⟩ := costc_directions A
  set J := costlJ g₀ ε with hJdef
  set nC := Fintype.card Cp with hnC
  refine ⟨(2 * C₀) ^ J + costlK₀ A J nC C₀, costlN₀ A J C₀ ε, ?_⟩
  intro N hN vel arg hDT haff F hF r e he hg hs σ hσ1 hσ2
  set Q := costlQ ε N with hQdef
  have hQ := costl_Q_ge hC₀.le hε0 hN
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hQ1 : 1 ≤ Q := by linarith
  have hQ0 : 0 < Q := by linarith
  have hNpos := costl_N_pos hN
  have hσ0 : 0 < σ := lt_of_lt_of_le (Real.rpow_pos_of_pos hQ0 _) hσ1
  obtain ⟨hlawσ, hdiscC, hsqC⟩ := hdir a hb Q hQ1 (costlH ε) vel g₀ hDT
  obtain ⟨hl1, hl2⟩ := hlawσ σ hσ1 hσ2
  set Δ := σ / Q with hΔdef
  have hΔ0 : 0 < Δ := by positivity
  have hΔQ : Δ ≤ 1 / Q := by rw [hΔdef]; exact div_le_div_of_nonneg_right hσ2 hQ0.le
  have h9 : 9 * Δ ≤ 1 := by
    have : 9 * (1 / Q) ≤ 1 := by rw [mul_one_div, div_le_one hQ0]; linarith
    linarith
  obtain ⟨hn0, hu1, hu2, hnle⟩ := costl_mesh_bounds hΔ0 (by linarith : Δ ≤ 1 / 2)
  have hN4 := costl_N4_le hε1 hε0 hN hC₀.le hσ1
  have hAQ : (A : ℝ) + 1 < Q := by linarith
  -- the explicit bound
  have hub := costl_unit_bound (a := a) (A := A) hb hNpos haff hF he hg hs κ₀
    (costl_J_pos g₀ hε0 hε1) (B₀ := C₀ * σ ^ (-2 : ℤ) * Δ) (D := σ * Δ) (K := C₀ * Δ ^ 2)
    (ρq := (A + 1) * Q) hΔ0 h9
    (by
      have : 2 * (J : ℝ) * (1 / Q) ≤ 1 := by
        rw [mul_one_div, div_le_one hQ0]; linarith
      have h2 : 2 * (J : ℝ) * Δ ≤ 2 * (J : ℝ) * (1 / Q) :=
        mul_le_mul_of_nonneg_left hΔQ (by positivity)
      linarith)
    (by positivity) (by positivity) (by positivity) (costl_T_pos hQ1)
    (costl_range (J := J) (by linarith)) hN4 (by linarith)
    (fun r' h2 hH => costl_q_small hb hε1 hε0 hN hC₀.le hσ1 (by omega) hH)
    (fun r' h2 _ => by
      have hlt := costl_h_lt hb hAQ (show 1 ≤ r' by omega)
      have hQr : 1 < Q ^ (r' - 1) := one_lt_pow₀ (by linarith) (by omega)
      have hfb := (costl_first_bounds hb hQr).1
      refine ⟨hfb, hlt.1, ?_⟩
      rw [div_le_iff₀ (cost_q_pos_real hb _)]
      exact hlt.2)
    hl1 hl2
    (fun i b ℓ h0 h1 => (hdiscC i b ℓ h0 h1).trans (costl_D_le (by linarith) hQ1 hC₀.le hσ1))
    (fun r' h2 hH i y => by
      have := hsqC r' h2 hH i σ hσ1 hσ2 (1 / (⌊1 / Δ⌋₊ : ℝ)) hu1 (by linarith) y
      rw [show C₀ * (σ / Q) ^ 2 = C₀ * Δ ^ 2 by rfl] at this
      exact this)
  refine hub.trans ?_
  -- the numerics
  have hrn : r ≤ nC := by
    have := Fintype.card_le_of_injective e he
    rwa [Fintype.card_fin] at this
  have hq₁ := (costl_first_bounds hb (show 1 < Q by linarith)).2.2
  have herr := costl_err_le (A := A) (J := J) (nC := nC) (r := r) (n := ⌊1 / Δ⌋₊)
    (P := costcP Q) (T := costlT ε N) (σ := σ) (Δ := Δ) (ν := N ^ (-4 : ℝ)) (D := σ * Δ)
    (C₀ := C₀) (ρq := (A + 1) * Q) (q₁ := q a (costlh a ε N 1)) (K := C₀ * Δ ^ 2)
    hσ0 hσ2 hΔ0 hC₀.le rfl hrn (Nat.cast_nonneg _)
    (by
      rw [costl_h_one]
      calc (q a (costcFirst a Q) : ℝ) * Δ ≤ ((A + 1) * Q) * Δ :=
            mul_le_mul_of_nonneg_right hq₁ hΔ0.le
        _ = (A + 1) * σ := by rw [hΔdef]; field_simp)
    (by positivity) (by rw [hΔdef]; field_simp; exact le_rfl) hn0 hu2
    (by
      have := mul_le_mul_of_nonneg_right hnle hΔ0.le
      rwa [one_div_mul_cancel hΔ0.ne'] at this)
    (Real.rpow_nonneg hNpos.le _) hN4 (by positivity) le_rfl (costl_T_pos hQ1)
    (costl_PT hQ1 hσ1)
  -- the main term
  have hmain : (2 * (C₀ * σ ^ (-2 : ℤ) * Δ) * (⌊1 / Δ⌋₊ : ℝ)) ^ J ≤
      (2 * C₀) ^ J * σ ^ (-(2 * (J : ℤ))) := by
    have h1 : 2 * (C₀ * σ ^ (-2 : ℤ) * Δ) * (⌊1 / Δ⌋₊ : ℝ) ≤ 2 * C₀ * σ ^ (-2 : ℤ) := by
      have hnΔ : Δ * (⌊1 / Δ⌋₊ : ℝ) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hnle hΔ0.le
        rwa [mul_one_div_cancel hΔ0.ne'] at this
      have hc : 0 ≤ 2 * C₀ * σ ^ (-2 : ℤ) := by positivity
      calc 2 * (C₀ * σ ^ (-2 : ℤ) * Δ) * (⌊1 / Δ⌋₊ : ℝ) =
          2 * C₀ * σ ^ (-2 : ℤ) * (Δ * (⌊1 / Δ⌋₊ : ℝ)) := by ring
        _ ≤ 2 * C₀ * σ ^ (-2 : ℤ) * 1 := mul_le_mul_of_nonneg_left hnΔ hc
        _ = 2 * C₀ * σ ^ (-2 : ℤ) := mul_one _
    calc (2 * (C₀ * σ ^ (-2 : ℤ) * Δ) * (⌊1 / Δ⌋₊ : ℝ)) ^ J ≤ (2 * C₀ * σ ^ (-2 : ℤ)) ^ J :=
          pow_le_pow_left₀ (by positivity) h1 J
      _ = (2 * C₀) ^ J * σ ^ (-(2 * (J : ℤ))) := by
          rw [mul_pow, ← zpow_natCast (σ ^ (-2 : ℤ)), ← zpow_mul]
          congr 2
  have hA := costl_cubeA_nonneg (a := a) (costlh a ε N 1) (fun j => (F (e j)).θ)
    (fun j => alpha a * (arg (e j) 0 - arg κ₀ 0)) J
  have hK₀ := costl_K₀_nonneg A J nC hC₀.le
  have hzp : 0 ≤ σ ^ (-(2 * (J : ℤ))) := zpow_nonneg hσ0.le _
  have hm2 : (2 * (C₀ * σ ^ (-2 : ℤ) * Δ) * (⌊1 / Δ⌋₊ : ℝ)) ^ J *
      costcCubeA a (costlh a ε N 1) (fun j => (F (e j)).θ)
        (fun j => alpha a * (arg (e j) 0 - arg κ₀ 0)) J ≤
      (2 * C₀) ^ J * σ ^ (-(2 * (J : ℤ))) *
      costcCubeA a (costlh a ε N 1) (fun j => (F (e j)).θ)
        (fun j => alpha a * (arg (e j) 0 - arg κ₀ 0)) J :=
    mul_le_mul_of_nonneg_right hmain hA
  have h2C : 0 ≤ (2 * C₀) ^ J := by positivity
  have hprod : 0 ≤ σ ^ (-(2 * (J : ℤ))) * costcCubeA a (costlh a ε N 1)
      (fun j => (F (e j)).θ) (fun j => alpha a * (arg (e j) 0 - arg κ₀ 0)) J :=
    mul_nonneg hzp hA
  nlinarith

end GelfondSarnak.PisotNumeration.COst
