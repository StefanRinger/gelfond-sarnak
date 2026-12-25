import GelfondSarnak.LocalLaws.BlockRetLRep
import GelfondSarnak.PisotNumeration.COstLBound

/-!
# Retained first-window functions: the lower bound `c:ostrowski-lower-bound`

Paper, c:ostrowski-lower-bound (in the proof of Theorem `c:ostrowski-local`), with the retained
factor of the distinguished group kept as a bounded function of the first window (Section
`cllt:block-transfer`: "Every other bounded complex value `z` is the average of
`exp(i arg z + i arccos|z|)` and `exp(i arg z − i arccos|z|)` [...] thus the phase-only
eliminations apply by linearity and the triangle inequality"):

* `brl_lowerBound_unit`: unit-modulus discarded factors, from c:ostrowski-directions
  (`costc_directions`), `brl_unit_bound` and the numerics;
* `brl_lowerBound : BrlLowerBoundStatement`: bounded discarded factors, by the branch expansion
  (`costl_branch_expand`) and Jensen; the retained factor is not expanded.

Adapted from `PisotNumeration/COstLBoundU.lean` and `PisotNumeration/COstLBound.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst

/-- The statement `c:ostrowski-lower-bound` for discarded factors of modulus one. -/
def BrlLowerBoundUnitStatement : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), Bounded a A → ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∀ (ng : ℕ) (g₀ : Fin ng) (Cp : Type) [Fintype Cp] [DecidableEq Cp] (grp : Cp → Fin ng)
      (κ₀ : Cp), ∃ (C N₀ : ℝ), ∀ N : ℝ, N₀ ≤ N →
      ∀ (vel : Fin ng → ℝ) (arg : Cp → ℤ → ℝ),
        DirTests a (costlQ ε N) (costlH ε) vel g₀ →
        (∀ κ, COstLAffine a ε N (vel (grp κ)) (arg κ)) →
        ∀ F : Cp → COstRFactors, (∀ κ r w, ‖(F κ).disc r w‖ = 1) → (∀ κ w, ‖(F κ).ret w‖ ≤ 1) →
        ∀ (r : ℕ) (e : Fin r → Cp), Function.Injective e →
          (∀ j, grp (e j) = g₀) → (∀ κ, grp κ = g₀ → ∃ j, e j = κ) →
        ∀ σ : ℝ, costlQ ε N ^ (-(1 / 10) : ℝ) ≤ σ → σ ≤ 1 →
          ‖cupMean (costlT ε N) (fun t =>
              ∏ κ, costrLowerValue a g₀ ε N (grp κ) (F κ) (arg κ t))‖ ^ (2 ^ costlJ g₀ ε) ≤
            C * (σ + σ ^ (-(2 * (costlJ g₀ ε : ℤ))) *
              brlCubeA a (costlh a ε N 1) (fun j => (F (e j)).ret)
                (fun j => alpha a * (arg (e j) 0 - arg κ₀ 0)) (costlJ g₀ ε))

/-- Paper, c:ostrowski-lower-bound (discarded factors of modulus one). -/
theorem brl_lowerBound_unit : BrlLowerBoundUnitStatement := by
  intro a A hb ε hε0 hε1 ng g₀ Cp _ _ grp κ₀
  obtain ⟨C₀, hC₀, hdir⟩ := costc_directions A
  set J := costlJ g₀ ε with hJdef
  set nC := Fintype.card Cp with hnC
  refine ⟨(2 * C₀) ^ J + costlK₀ A J nC C₀, costlN₀ A J C₀ ε, ?_⟩
  intro N hN vel arg hDT haff F hF hret r e he hg hs σ hσ1 hσ2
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
  have hub := brl_unit_bound (a := a) (A := A) hb hNpos haff hF hret he hg hs κ₀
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
  have hA := brl_cubeA_nonneg (a := a) (costlh a ε N 1) (fun j => (F (e j)).ret)
    (fun j => alpha a * (arg (e j) 0 - arg κ₀ 0)) J
  have hK₀ := costl_K₀_nonneg A J nC hC₀.le
  have hzp : 0 ≤ σ ^ (-(2 * (J : ℤ))) := zpow_nonneg hσ0.le _
  have hm2 : (2 * (C₀ * σ ^ (-2 : ℤ) * Δ) * (⌊1 / Δ⌋₊ : ℝ)) ^ J *
      brlCubeA a (costlh a ε N 1) (fun j => (F (e j)).ret)
        (fun j => alpha a * (arg (e j) 0 - arg κ₀ 0)) J ≤
      (2 * C₀) ^ J * σ ^ (-(2 * (J : ℤ))) *
      brlCubeA a (costlh a ε N 1) (fun j => (F (e j)).ret)
        (fun j => alpha a * (arg (e j) 0 - arg κ₀ 0)) J :=
    mul_le_mul_of_nonneg_right hmain hA
  have h2C : 0 ≤ (2 * C₀) ^ J := by positivity
  have hprod : 0 ≤ σ ^ (-(2 * (J : ℤ))) * brlCubeA a (costlh a ε N 1)
      (fun j => (F (e j)).ret) (fun j => alpha a * (arg (e j) 0 - arg κ₀ 0)) J :=
    mul_nonneg hzp hA
  nlinarith

/-- Paper, c:ostrowski-lower-bound with retained first-window functions: for one
configuration of copies satisfying the direction tests and test 2 and every enumeration
`e : Fin r → Cp` of the copies of the distinguished group with `e 0 = κ₀`,
`𝓛^{2^J} ≤ C (σ + σ^{−2J} 𝒜(c))` for `Q^{-1/10} ≤ σ ≤ 1`, where `𝒜(c)` is the retained cube
`brlCubeA` of the streams `ret_{e j}` at the offsets `c_j = α(v_{e j}(0) − v_{κ₀}(0))`. As
`COstLowerBoundStatement`, with `COstRFactors` in place of `COstLFactors`. -/
def BrlLowerBoundStatement : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), Bounded a A → ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∀ (ng : ℕ) (g₀ : Fin ng) (Cp : Type) [Fintype Cp] [DecidableEq Cp] (grp : Cp → Fin ng)
      (κ₀ : Cp), ∃ (C N₀ : ℝ), ∀ N : ℝ, N₀ ≤ N →
      ∀ (vel : Fin ng → ℝ) (arg : Cp → ℤ → ℝ),
        DirTests a (costlQ ε N) (costlH ε) vel g₀ →
        (∀ κ, COstLAffine a ε N (vel (grp κ)) (arg κ)) →
        ∀ F : Cp → COstRFactors, (∀ κ, (F κ).Bounded) →
        ∀ (r : ℕ) (hr : 1 ≤ r) (e : Fin r → Cp), Function.Injective e →
          (∀ j, grp (e j) = g₀) → (∀ κ, grp κ = g₀ → ∃ j, e j = κ) → e ⟨0, hr⟩ = κ₀ →
        ∀ σ : ℝ, costlQ ε N ^ (-(1 / 10) : ℝ) ≤ σ → σ ≤ 1 →
          ‖cupMean (costlT ε N) (fun t =>
              ∏ κ, costrLowerValue a g₀ ε N (grp κ) (F κ) (arg κ t))‖ ^ (2 ^ costlJ g₀ ε) ≤
            C * (σ + σ ^ (-(2 * (costlJ g₀ ε : ℤ))) *
              brlCubeA a (costlh a ε N 1) (fun j => (F (e j)).ret)
                (fun j => alpha a * (arg (e j) 0 - arg κ₀ 0)) (costlJ g₀ ε))

/-- The branch `β` of the discarded factors of the copies. -/
def brlBranch (H : ℕ) {Cp : Type} (F : Cp → COstRFactors) (β : Cp × Fin (H + 1) → Bool)
    (κ : Cp) : COstRFactors where
  disc := fun r w => if hr : r < H + 1 then cloc_um (β (κ, ⟨r, hr⟩)) ((F κ).disc r w) else 1
  ret := (F κ).ret

lemma brl_branch_unit (H : ℕ) {Cp : Type} {F : Cp → COstRFactors} (hF : ∀ κ, (F κ).Bounded)
    (β : Cp × Fin (H + 1) → Bool) (κ : Cp) (r : ℕ) (w : List ℕ) :
    ‖(brlBranch H F β κ).disc r w‖ = 1 := by
  simp only [brlBranch]
  split_ifs
  · exact cloc_norm_um _ ((hF κ).1 r w)
  · simp

/-- Paper, c:ostrowski-lower-bound. -/
theorem brl_lowerBound : BrlLowerBoundStatement := by
  intro a A hb ε hε0 hε1 ng g₀ Cp _ _ grp κ₀
  obtain ⟨C, N₀, hC⟩ := brl_lowerBound_unit a A hb ε hε0 hε1 ng g₀ Cp grp κ₀
  refine ⟨C, N₀, fun N hN vel arg hDT haff F hF r _ e he hg hs _ σ hσ1 hσ2 => ?_⟩
  classical
  set H := costlH ε
  set X := Cp × Fin (H + 1)
  set w : ℝ := (1 / 2 : ℝ) ^ Fintype.card X with hw
  set 𝒜 := brlCubeA a (costlh a ε N 1) (fun j => (F (e j)).ret)
    (fun j => alpha a * (arg (e j) 0 - arg κ₀ 0)) (costlJ g₀ ε) with h𝒜
  -- the branch bounds
  have hbr : ∀ β : X → Bool, ‖cupMean (costlT ε N) (fun t =>
      ∏ κ, costrLowerValue a g₀ ε N (grp κ) (brlBranch H F β κ) (arg κ t))‖ ^
        (2 ^ costlJ g₀ ε) ≤ C * (σ + σ ^ (-(2 * (costlJ g₀ ε : ℤ))) * 𝒜) := fun β =>
    hC N hN vel arg hDT haff (brlBranch H F β) (brl_branch_unit H hF β) (fun κ w => (hF κ).2 w) r e he hg hs σ hσ1
      hσ2
  -- the expansion
  have hexp : ∀ t : ℤ, ∏ κ, costrLowerValue a g₀ ε N (grp κ) (F κ) (arg κ t) =
      ∑ β : X → Bool, ((w : ℝ) : ℂ) *
        ∏ κ, costrLowerValue a g₀ ε N (grp κ) (brlBranch H F β κ) (arg κ t) := by
    intro t
    simp only [costrLowerValue, prod_mul_distrib]
    rw [costl_branch_expand g₀ ε grp (fun κ r => (F κ).disc r (costlWin a ε N r
      (alpha a * arg κ t))), sum_mul]
    refine sum_congr rfl fun β _ => ?_
    rw [hw]
    push_cast
    rw [mul_assoc]
    rfl
  have hmean : cupMean (costlT ε N) (fun t =>
      ∏ κ, costrLowerValue a g₀ ε N (grp κ) (F κ) (arg κ t)) =
      ∑ β : X → Bool, ((w : ℝ) : ℂ) * cupMean (costlT ε N) (fun t =>
        ∏ κ, costrLowerValue a g₀ ε N (grp κ) (brlBranch H F β κ) (arg κ t)) := by
    simp_rw [hexp]
    rw [cloc_cupMean_sum]
    exact sum_congr rfl fun β _ => cloc_cupMean_const_mul _ _ _
  have hw0 : 0 ≤ w := by positivity
  have hwsum : ∑ _β : X → Bool, w = 1 := by
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul, hw]
    push_cast
    rw [← mul_pow]; norm_num
  have hnorm : ‖cupMean (costlT ε N) (fun t =>
      ∏ κ, costrLowerValue a g₀ ε N (grp κ) (F κ) (arg κ t))‖ ≤
      ∑ β : X → Bool, w * ‖cupMean (costlT ε N) (fun t =>
        ∏ κ, costrLowerValue a g₀ ε N (grp κ) (brlBranch H F β κ) (arg κ t))‖ := by
    rw [hmean]
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun β _ => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw0]
  have hjen := Real.pow_arith_mean_le_arith_mean_pow (s := (univ : Finset (X → Bool)))
    (fun _ => w) (fun β => ‖cupMean (costlT ε N) (fun t =>
        ∏ κ, costrLowerValue a g₀ ε N (grp κ) (brlBranch H F β κ) (arg κ t))‖)
    (fun _ _ => hw0) hwsum (fun _ _ => norm_nonneg _) (2 ^ costlJ g₀ ε)
  calc ‖cupMean (costlT ε N) (fun t =>
        ∏ κ, costrLowerValue a g₀ ε N (grp κ) (F κ) (arg κ t))‖ ^ (2 ^ costlJ g₀ ε) ≤
      (∑ β : X → Bool, w * ‖cupMean (costlT ε N) (fun t =>
        ∏ κ, costrLowerValue a g₀ ε N (grp κ) (brlBranch H F β κ) (arg κ t))‖) ^
          (2 ^ costlJ g₀ ε) := pow_le_pow_left₀ (norm_nonneg _) hnorm _
    _ ≤ ∑ β : X → Bool, w * ‖cupMean (costlT ε N) (fun t =>
        ∏ κ, costrLowerValue a g₀ ε N (grp κ) (brlBranch H F β κ) (arg κ t))‖ ^
          (2 ^ costlJ g₀ ε) := hjen
    _ ≤ ∑ _β : X → Bool, w * (C * (σ + σ ^ (-(2 * (costlJ g₀ ε : ℤ))) * 𝒜)) :=
        sum_le_sum fun β _ => mul_le_mul_of_nonneg_left (hbr β) hw0
    _ = C * (σ + σ ^ (-(2 * (costlJ g₀ ε : ℤ))) * 𝒜) := by
        rw [← sum_mul, hwsum, one_mul]

end GelfondSarnak.LocalLaws
