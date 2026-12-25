import GelfondSarnak.PisotNumeration.CQLowCent
import GelfondSarnak.PisotNumeration.CQLowCentBad
import GelfondSarnak.PisotNumeration.CLowFCentStab

/-!
# Paired lower elimination: stability of the central word, numerically

Paper, proof of Proposition `c:quadratic-local`, paragraph "Central word": the digits
`|i| < A_1 W` are read from a coding of depth `b_0 + A_1 W − 1` of the same point `p_{b_0}(v)`
as the central factor of case (P), and the strip margins become `O(Q^{3(A_1+1)−B_1})`.

For draws in the central box (`‖(p − p') n_c v_i‖ ≤ 2 Q^{-B_1}` mod `ℤ^{d−1}`) the central words
(`cqlocCentWord`, the digits `|i| < A_1 W`) of `v(t+σ)` and `v(t+σ+δ)` agree except for a
proportion `O(Q^{-κ})` of `t ∈ [T]` (`cqlow_cent_stab`, the analogue of `clowF_cent_stab`): the
coding depth is `D' = b_0 + A_1 W − 1 ≤ 2(A_1+1)W`, so the margins are
`τ₁ = β^{D'} s_Δ S_β`, `τ₂ = τ₁ + β^{D'} g_δ S_β = O(Q^{3(A_1+1) − B_1})` (`cqlow_cent_bad`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak GelfondSarnak.Pisot Matrix MeasureTheory Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- `β^{D'} ≤ Q^{2(A_1+1)}`. -/
theorem cqlow_beta_centDepth (hβ : 1 < β) (ε N : ℝ) :
    (β : ℝ) ^ cqlowCentDepth β ε N ≤ csampQ β ε N ^ (2 * ((csampA1 β : ℝ) + 1)) := by
  have hQ1 : 1 ≤ csampQ β ε N := clowF_Q_ge_one hβ _
  have hQ0 : 0 < csampQ β ε N := by linarith
  have h1 : cqlowCentDepth β ε N ≤ csampB0 β ε N + csampA1 β * csampW β ε N := by
    unfold cqlowCentDepth; omega
  have h2 : (β : ℝ) ^ (csampA1 β * csampW β ε N) ≤ csampQ β ε N ^ ((csampA1 β : ℝ) + 1) := by
    rw [mul_comm, pow_mul]
    rw [show ((β : ℝ) ^ csampW β ε N) = csampQ β ε N from rfl, ← Real.rpow_natCast]
    exact clowF_rpow_mono hQ1 (by linarith)
  calc (β : ℝ) ^ cqlowCentDepth β ε N ≤ β ^ (csampB0 β ε N + csampA1 β * csampW β ε N) :=
        pow_le_pow_right₀ hβ.le h1
    _ = β ^ csampB0 β ε N * β ^ (csampA1 β * csampW β ε N) := pow_add _ _ _
    _ ≤ csampQ β ε N ^ ((csampA1 β : ℝ) + 1) * csampQ β ε N ^ ((csampA1 β : ℝ) + 1) := by
        rw [clowF_beta_b0_rpow]
        exact mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hQ0.le _)
    _ = csampQ β ε N ^ (2 * ((csampA1 β : ℝ) + 1)) := by
        rw [clowF_rpow_mul hQ0]; congr 1; ring

set_option maxHeartbeats 2000000 in
open Classical in
/-- Paper, c:quadratic-local (proof): stability of the central word along the affine
arguments, for draws in the central box. -/
theorem cqlow_cent_stab (hP : IsPisot β) (hd : 2 ≤ dimP β) (mk : CLowMarker β) :
    ∃ κ C : ℝ, 0 < κ ∧ ∃ W₀ : ℕ, ∀ ε N : ℝ, W₀ ≤ csampW β ε N → 1 ≤ N →
      N ^ (-5 : ℝ) ≤ csampQ β ε N ^ (-(csampF2 β : ℝ)) →
      csampB0 β ε N ≤ csampM0 β ε N →
      ∀ (vel : Fin (dimP β - 1) → ℝ) (arg : ℤ → ℝ), CLocAffine (1 : Fld β) ε N vel arg →
      (∀ k : Fin (dimP β - 1) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ csampQ β ε N ^ csampF1 β →
        csampQ β ε N ^ (-(10 * (dimP β : ℝ) * csampF1 β)) ≤
          dZ (dotR k ((((calgNβ β : ℤ) ^ (csampM0 β ε N - csampB0 β ε N) : ℤ) : ℝ) • vel))) →
      ∀ σ : ℤ, |(σ : ℝ)| + ((clowFm β (csampW β ε N) + 1 : ℕ) : ℝ) + 1 ≤
        2 * (csampT β ε N : ℝ) →
      ∀ x : Fin (clowFm β (csampW β ε N) + 1) × Fin (clowFm β (csampW β ε N) + 1),
        x ∈ clowFCentLoc (csampQ β ε N ^ (-(csampB1 β : ℝ)))
          ((((calgNβ β : ℤ) ^ (csampM0 β ε N - csampB0 β ε N) : ℤ) : ℝ) • vel) →
        (csampT β ε N : ℝ)⁻¹ * ((range (csampT β ε N)).filter fun n : ℕ =>
          ¬ cqlocCentWord β ε N (arg (1 + n + σ)) =
            cqlocCentWord β ε N (arg (1 + n + σ + drawDifference x))).card ≤
          C * csampQ β ε N ^ (-κ) := by
  classical
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  have hc' : (1 : Fld β) ≠ 0 := one_ne_zero
  obtain ⟨hA, hB1, hF1, hF2, hη, hη1, hd2⟩ := clowF_exps hP hd
  have hA1 : 1 ≤ csampA1 β := by
    have : (1 : ℝ) ≤ csampA1 β := by nlinarith
    exact_mod_cast this
  have hB1p : (1 : ℝ) ≤ csampB1 β := by rw [hB1]; nlinarith
  have hF1B : (csampB1 β : ℝ) + 2 ≤ csampF1 β := by rw [hF1]; nlinarith
  obtain ⟨Gt, hGt, cb, Cb, hcb, hCb, hbadF⟩ := cqlow_cent_bad hP hd mk hc'
  obtain ⟨CA, hCA, hAb⟩ := ctorTor_Amul_iter_bound hP
  obtain ⟨Cg, hCg, hWent⟩ := clowF_calgW_entry_le hP (1 : Fld β)
  obtain ⟨Sβ, hSβ⟩ : ∃ S : ℝ, (∑ k : Fin (dimP β), β ^ (k : ℕ)) = S := ⟨_, rfl⟩
  have hSβ0 : 0 < Sβ := hSβ ▸ Finset.sum_pos (fun k _ => pow_pos hβ0 _)
    (Finset.univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩)
  obtain ⟨cn, hcn⟩ : ∃ t : ℝ, ((dimP β - 1 : ℕ) : ℝ) = t := ⟨_, rfl⟩
  have hcn0 : 0 ≤ cn := hcn ▸ Nat.cast_nonneg _
  have hd0 : (0 : ℝ) < dimP β := by linarith
  have hε0 := mk.ε_pos
  obtain ⟨X, hX⟩ : ∃ t : ℝ, 3 * cn * Cg + 1 = t := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by rw [← hX]; have := mul_nonneg hcn0 hCg.le; linarith
  have hn1 : 1 ≤ dimP β - 1 := by omega
  obtain ⟨W₁, hW₁⟩ := hbadF (2 * Sβ * X) (by positivity)
  obtain ⟨W₂, hW₂⟩ := clowF_grid_cost hβ (csampB1 β) (csampF1 β) (dimP β - 1)
    (10 * (dimP β : ℝ) * csampF1 β) (csampF2 β) hn1
    (by
      have : (((dimP β - 1 : ℕ) : ℝ)) ≤ dimP β := by exact_mod_cast Nat.sub_le _ _
      rw [hF1]; nlinarith)
    (by
      have : (((dimP β - 1 : ℕ) : ℝ)) ≤ dimP β := by exact_mod_cast Nat.sub_le _ _
      have h0 : (0 : ℝ) ≤ ((dimP β - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hF1p : (0 : ℝ) ≤ csampF1 β := by linarith
      rw [hF2]
      nlinarith [mul_le_mul_of_nonneg_right this hF1p,
        mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ csampB1 β by linarith)])
  obtain ⟨W₃, hW₃⟩ := clowF_absorb_const hβ (16 * dimP β * CA * X / mk.ε)
    (show (0 : ℝ) < 1 by norm_num)
  refine ⟨min cb (1 / 2), Cb + 1 + 2, lt_min hcb (by norm_num),
    max (max W₁ W₂) (max W₃ (2 * mk.J₀ + 2)), ?_⟩
  intro ε N hW hN1 hN5 hb0 vel arg haff htest σ hσ x hx
  have hWa : W₁ ≤ csampW β ε N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hW
  have hWb : W₂ ≤ csampW β ε N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hW
  have hWc : W₃ ≤ csampW β ε N :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hW
  have hWe : 2 * mk.J₀ + 2 ≤ csampW β ε N :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hW
  have hW1 : 1 ≤ csampW β ε N := by omega
  have hβb := clowF_beta_b0_rpow (β := β) ε N
  have hβD := cqlow_beta_centDepth hβ ε N
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, csampQ β ε N = Q := ⟨_, rfl⟩
  have hQW : (β : ℝ) ^ csampW β ε N = Q := hQdef
  rw [hQdef] at htest hN5 hx hβb hβD ⊢
  have hQ1 : 1 ≤ Q := hQW ▸ clowF_Q_ge_one hβ _
  have hQ0 : 0 < Q := by linarith
  obtain ⟨ω, hω⟩ : ∃ ω : Fin (dimP β - 1) → ℝ,
      (((calgNβ β : ℤ) ^ (csampM0 β ε N - csampB0 β ε N) : ℤ) : ℝ) • vel = ω := ⟨_, rfl⟩
  rw [hω] at htest hx
  -- the parameters
  obtain ⟨Ng, hNg⟩ : ∃ n : ℕ, ⌈((β : ℝ) ^ csampW β ε N) ^ csampB1 β⌉₊ = n := ⟨_, rfl⟩
  have hNgQ : Q ^ (csampB1 β : ℝ) ≤ (Ng : ℝ) := by
    rw [← hNg, ← hQW, Real.rpow_natCast]; exact Nat.le_ceil _
  have hQB : 0 < Q ^ (csampB1 β : ℝ) := Real.rpow_pos_of_pos hQ0 _
  have hNgr : (0 : ℝ) < Ng := lt_of_lt_of_le hQB hNgQ
  have hNg0 : 0 < Ng := by exact_mod_cast hNgr
  have hNgi : 1 / (Ng : ℝ) ≤ Q ^ (-(csampB1 β : ℝ)) := by
    rw [Real.rpow_neg hQ0.le, one_div]; exact inv_anti₀ hQB hNgQ
  obtain ⟨K, hK⟩ : ∃ n : ℕ, ⌊((β : ℝ) ^ csampW β ε N) ^ csampF1 β⌋₊ = n := ⟨_, rfl⟩
  obtain ⟨δr, hδr⟩ : ∃ t : ℝ, Q ^ (-(10 * (dimP β : ℝ) * csampF1 β)) = t := ⟨_, rfl⟩
  rw [hδr] at htest
  have hδr0 : 0 < δr := hδr ▸ Real.rpow_pos_of_pos hQ0 _
  have hN50 : 0 ≤ N ^ (-5 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hbD0 : (0 : ℝ) < β ^ cqlowCentDepth β ε N := pow_pos hβ0 _
  -- the exponents
  have hE1 : (1 / 2 : ℝ) + (((csampA1 β : ℝ) + 1) + -(csampB1 β : ℝ)) ≤ -1 := by
    rw [hB1]; nlinarith
  have hE3 : -(csampF2 β : ℝ) ≤ ((csampA1 β : ℝ) + 1) + -(csampB1 β : ℝ) := by
    rw [hF2, hF1]; nlinarith
  -- the grid displacement and the admissible size
  obtain ⟨gδ, hgδ⟩ : ∃ t : ℝ, cn * (Cg * β ^ csampB0 β ε N) * (1 / Ng) = t := ⟨_, rfl⟩
  obtain ⟨sΔ, hsΔ⟩ : ∃ t : ℝ,
      cn * (Cg * β ^ csampB0 β ε N) * (2 * Q ^ (-(csampB1 β : ℝ))) + N ^ (-5 : ℝ) = t :=
    ⟨_, rfl⟩
  have hgδ0 : 0 ≤ gδ := by rw [← hgδ]; positivity
  have hsΔ0 : 0 ≤ sΔ := by rw [← hsΔ]; exact add_nonneg (by positivity) hN50
  have hgδb : gδ ≤ X * Q ^ (((csampA1 β : ℝ) + 1) + -(csampB1 β : ℝ)) := by
    rw [← hgδ, hβb, ← clowF_rpow_mul hQ0 ((csampA1 β : ℝ) + 1) (-(csampB1 β : ℝ)), ← hX]
    have hQa : 0 ≤ Q ^ ((csampA1 β : ℝ) + 1) := Real.rpow_nonneg hQ0.le _
    calc cn * (Cg * Q ^ ((csampA1 β : ℝ) + 1)) * (1 / Ng) ≤
          cn * (Cg * Q ^ ((csampA1 β : ℝ) + 1)) * Q ^ (-(csampB1 β : ℝ)) :=
          mul_le_mul_of_nonneg_left hNgi (by positivity)
      _ = (cn * Cg) * (Q ^ ((csampA1 β : ℝ) + 1) * Q ^ (-(csampB1 β : ℝ))) := by ring
      _ ≤ (3 * cn * Cg + 1) * (Q ^ ((csampA1 β : ℝ) + 1) * Q ^ (-(csampB1 β : ℝ))) :=
          mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hcn0 hCg.le]) (by positivity)
  have hsΔb : sΔ ≤ X * Q ^ (((csampA1 β : ℝ) + 1) + -(csampB1 β : ℝ)) := by
    have h1 : N ^ (-5 : ℝ) ≤ Q ^ (((csampA1 β : ℝ) + 1) + -(csampB1 β : ℝ)) :=
      hN5.trans (clowF_rpow_mono hQ1 hE3)
    rw [← hsΔ, hβb, ← hX]
    have h2 : cn * (Cg * Q ^ ((csampA1 β : ℝ) + 1)) * (2 * Q ^ (-(csampB1 β : ℝ))) =
        2 * cn * Cg * Q ^ (((csampA1 β : ℝ) + 1) + -(csampB1 β : ℝ)) := by
      rw [← clowF_rpow_mul hQ0 ((csampA1 β : ℝ) + 1) (-(csampB1 β : ℝ))]; ring
    rw [h2]
    have h3 : 0 ≤ cn * Cg * Q ^ (((csampA1 β : ℝ) + 1) + -(csampB1 β : ℝ)) := by positivity
    nlinarith
  have hsmallQ : ∀ s : ℝ, 0 ≤ s → s ≤ X * Q ^ (((csampA1 β : ℝ) + 1) + -(csampB1 β : ℝ)) →
      ∀ j : ℕ, 2 * j ≤ csampW β ε N → (dimP β : ℝ) * (CA * β ^ j) * s ≤ mk.ε / 16 := by
    intro s hs0 hs j hj
    have hbj : (β : ℝ) ^ j ≤ Q ^ (1 / 2 : ℝ) := hQW ▸ clowF_beta_pow_le hβ (by
      have : ((2 * j : ℕ) : ℝ) ≤ csampW β ε N := by exact_mod_cast hj
      push_cast at this; linarith)
    have hab := hW₃ _ hWc
    rw [Real.rpow_one, hQW] at hab
    calc (dimP β : ℝ) * (CA * β ^ j) * s
        ≤ (dimP β : ℝ) * (CA * Q ^ (1 / 2 : ℝ)) *
            (X * Q ^ (((csampA1 β : ℝ) + 1) + -(csampB1 β : ℝ))) := by gcongr
      _ = (dimP β : ℝ) * CA * X *
            Q ^ ((1 / 2 : ℝ) + (((csampA1 β : ℝ) + 1) + -(csampB1 β : ℝ))) := by
          rw [← clowF_rpow_mul hQ0 (1 / 2 : ℝ) (((csampA1 β : ℝ) + 1) + -(csampB1 β : ℝ))]; ring
      _ ≤ (dimP β : ℝ) * CA * X * Q ^ (-1 : ℝ) :=
          mul_le_mul_of_nonneg_left (clowF_rpow_mono hQ1 hE1) (by positivity)
      _ ≤ mk.ε / 16 := by
          rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hQ0]
          calc (dimP β : ℝ) * CA * X = (16 * dimP β * CA * X / mk.ε) * (mk.ε / 16) := by
                field_simp
            _ ≤ Q * (mk.ε / 16) := mul_le_mul_of_nonneg_right hab (by positivity)
            _ = mk.ε / 16 * Q := by ring
  -- the trials
  have he2 : ∀ j, 2 * clowTrials Gt (csampW β ε N) j ≤ csampW β ε N :=
    fun j => clow_trials_le Gt _ j
  have heJ : ∀ j, clowTrials Gt (csampW β ε N) j + mk.J₀ ≤ csampW β ε N := fun j => by
    have := he2 j; omega
  -- the margins
  obtain ⟨τ₁, hτ₁⟩ : ∃ t : ℝ, β ^ cqlowCentDepth β ε N * (sΔ * Sβ) = t := ⟨_, rfl⟩
  obtain ⟨τ₂, hτ₂⟩ : ∃ t : ℝ, τ₁ + β ^ cqlowCentDepth β ε N * (gδ * Sβ) = t := ⟨_, rfl⟩
  have hτ₂0 : 0 ≤ τ₂ := by rw [← hτ₂, ← hτ₁]; positivity
  have hτ₂b : τ₂ ≤ 2 * Sβ * X * Q ^ (3 * ((csampA1 β : ℝ) + 1) - csampB1 β) := by
    have hb : β ^ cqlowCentDepth β ε N * (sΔ + gδ) ≤ Q ^ (2 * ((csampA1 β : ℝ) + 1)) *
        (2 * (X * Q ^ (((csampA1 β : ℝ) + 1) + -(csampB1 β : ℝ)))) :=
      mul_le_mul hβD (by linarith) (by linarith) (Real.rpow_nonneg hQ0.le _)
    have he : Q ^ (2 * ((csampA1 β : ℝ) + 1)) * (2 * (X * Q ^ (((csampA1 β : ℝ) + 1) +
        -(csampB1 β : ℝ)))) = 2 * X * Q ^ (3 * ((csampA1 β : ℝ) + 1) - csampB1 β) := by
      rw [show 3 * ((csampA1 β : ℝ) + 1) - csampB1 β =
        2 * ((csampA1 β : ℝ) + 1) + (((csampA1 β : ℝ) + 1) + -(csampB1 β : ℝ)) by ring,
        ← clowF_rpow_mul hQ0 (2 * ((csampA1 β : ℝ) + 1))
          (((csampA1 β : ℝ) + 1) + -(csampB1 β : ℝ))]
      ring
    have h1 : τ₂ = β ^ cqlowCentDepth β ε N * (sΔ + gδ) * Sβ := by rw [← hτ₂, ← hτ₁]; ring
    rw [h1]
    calc β ^ cqlowCentDepth β ε N * (sΔ + gδ) * Sβ ≤
          (2 * X * Q ^ (3 * ((csampA1 β : ℝ) + 1) - csampB1 β)) * Sβ :=
          mul_le_mul_of_nonneg_right (hb.trans he.le) hSβ0.le
      _ = _ := by ring
  -- resonances (test (a))
  have hres : ∀ k : Fin (dimP β - 1) → ℤ, k ≠ 0 → (∀ i, |k i| ≤ (K : ℤ)) →
      δr ≤ dZ (dotR k ω) := by
    intro k hk hki
    refine htest k hk ?_
    refine (pi_norm_le_iff_of_nonneg (pow_nonneg hQ0.le _)).2 fun i => ?_
    rw [Int.norm_eq_abs, ← Int.cast_abs]
    have h1 : ((|k i| : ℤ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hki i
    refine h1.trans ?_
    rw [← hK, ← hQW]
    exact Nat.floor_le (pow_nonneg (pow_nonneg hβ0.le _) _)
  -- the grid relaxation
  have hgrid : ∀ δ : Fin (dimP β - 1) → ℝ, (∀ i, |δ i| < 1 / Ng) →
      (∀ j i, |(Amul^[clowTrials Gt (csampW β ε N) j]
        (((calgW (1 : Fld β) (csampB0 β ε N) (csampB0 β ε N)).map (fun z : ℤ => (z : ℝ))) *ᵥ
          δ)) i| ≤ mk.ε / 4) ∧
        β ^ cqlowCentDepth β ε N * |phys β (((calgW (1 : Fld β) (csampB0 β ε N)
          (csampB0 β ε N)).map (fun z : ℤ => (z : ℝ))) *ᵥ δ)| ≤ τ₂ - τ₁ := by
    intro δ hδ
    have hG : ∀ i, |(((calgW (1 : Fld β) (csampB0 β ε N) (csampB0 β ε N)).map
        (fun z : ℤ => (z : ℝ))) *ᵥ δ) i| ≤ gδ := fun i => by
      have := clowF_W_mulVec_le (1 : Fld β) (csampB0 β ε N) (hWent _) δ
        (fun m => (hδ m).le) i
      rw [hcn, hgδ] at this
      exact this
    refine ⟨fun j i => ?_, ?_⟩
    · refine (hAb _ _ gδ hG i).trans ?_
      have := hsmallQ gδ hgδ0 hgδb _ (he2 j)
      linarith
    · rw [← hτ₂, add_sub_cancel_left]
      refine mul_le_mul_of_nonneg_left ?_ hbD0.le
      have := abs_phys_le hβ0 hG
      rwa [hSβ] at this
  -- the displacement
  have hσδ : |(σ : ℝ)| + |((drawDifference x : ℤ) : ℝ)| + 1 ≤ 2 * (csampT β ε N : ℝ) := by
    have := clow_abs_drawDifference_le x
    linarith
  obtain ⟨kz, hkz⟩ := clow_cent_pair_loc ω x hx.1 hx.2
  obtain ⟨z, hz⟩ : ∃ z : Fin (dimP β - 1) → ℝ,
      z = fun m => ((drawDifference x : ℤ) : ℝ) * ω m - kz m := ⟨_, rfl⟩
  have hzeq : ∀ m, ((drawDifference x : ℤ) : ℝ) * ω m = z m + kz m := by
    intro m; rw [hz]; ring
  have hzb : ∀ m, |z m| ≤ 2 * Q ^ (-(csampB1 β : ℝ)) := fun m => by rw [hz]; exact hkz m
  have hzs : ∀ i, |(((calgW (1 : Fld β) (csampB0 β ε N) (csampB0 β ε N)).map
      (fun z : ℤ => (z : ℝ))) *ᵥ z) i| + N ^ (-5 : ℝ) ≤ sΔ := by
    intro i
    have := clowF_W_mulVec_le (1 : Fld β) (csampB0 β ε N) (hWent _) z hzb i
    rw [hcn] at this
    rw [← hsΔ]; linarith
  have hN5s : N ^ (-5 : ℝ) ≤ sΔ := by
    rw [← hsΔ]
    have : 0 ≤ cn * (Cg * β ^ csampB0 β ε N) * (2 * Q ^ (-(csampB1 β : ℝ))) := by positivity
    linarith
  -- admissibility
  have hsmall : ∀ Δ : Fin (dimP β) → ℝ, (∀ i, |Δ i| ≤ sΔ) →
      (∀ j i, |(Amul^[clowTrials Gt (csampW β ε N) j] Δ) i| < mk.ε / 4) ∧
        β ^ cqlowCentDepth β ε N * |phys β Δ| ≤ τ₁ := by
    intro Δ hΔ
    refine ⟨fun j i => ?_, ?_⟩
    · refine lt_of_le_of_lt ((hAb _ Δ sΔ hΔ i).trans (hsmallQ sΔ hsΔ0 hsΔb _ (he2 j))) ?_
      linarith
    · rw [← hτ₁]
      refine mul_le_mul_of_nonneg_left ?_ hbD0.le
      have := abs_phys_le hβ0 hΔ
      rwa [hSβ] at this
  rw [← hω] at hres hzeq
  have hstab := cqlow_cent_stable hP mk haff hW1 hA1 (e := clowTrials Gt (csampW β ε N)) heJ
    hb0 hNg0 hδr0 hres hgrid σ (drawDifference x) hσδ z kz hzeq hzs hN5s hsmall
  have hgridc := hW₂ _ hWb (csampT β ε N) (clowF_T_bounds hβ ε N).1
  rw [hK, hNg, hQW, hδr] at hgridc
  have hκ1 : Q ^ (-cb) ≤ Q ^ (-min cb (1 / 2)) :=
    clowF_rpow_mono hQ1 (neg_le_neg (min_le_left _ _))
  have hκ2 : Q ^ (-(1 / 2 : ℝ)) ≤ Q ^ (-min cb (1 / 2)) :=
    clowF_rpow_mono hQ1 (neg_le_neg (min_le_right _ _))
  have hκ3 : Q ^ (-1 : ℝ) ≤ Q ^ (-min cb (1 / 2)) :=
    clowF_rpow_mono hQ1 (by
      have : min cb (1 / 2 : ℝ) ≤ 1 / 2 := min_le_right _ _
      linarith)
  have hbadv := hW₁ _ hWa (cqlowCentDepth β ε N) τ₂ hτ₂0 (by rw [hQW]; exact hτ₂b)
    (csampPt β ((1 : Fld β) : ℝ) (csampB0 β ε N) (arg 0))
  rw [hQW] at hbadv
  rw [inv_mul_eq_div]
  refine hstab.trans ?_
  calc _ ≤ (Cb * Q ^ (-cb) + Q ^ (-(1 / 2 : ℝ))) + 2 * Q ^ (-1 : ℝ) :=
        add_le_add hbadv hgridc
    _ ≤ (Cb * Q ^ (-min cb (1 / 2)) + Q ^ (-min cb (1 / 2))) + 2 * Q ^ (-min cb (1 / 2)) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hκ1 hCb) hκ2)
          (mul_le_mul_of_nonneg_left hκ3 zero_le_two)
    _ = (Cb + 1 + 2) * Q ^ (-min cb (1 / 2)) := by ring

end GelfondSarnak.PisotNumeration
