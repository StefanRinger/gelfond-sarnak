import GelfondSarnak.PisotNumeration.CLowFCentAux

/-!
# The bad central points, numerically

Paper, c:pisot-lower-elimination (proof), central factor: "the points of the central torus
whose level-`b_0` image has no good trial have measure `O(Q^{-c})`: the non-marker part by the
trials (`k w_{b_0} ≠ 0` for `0 < |k| ≤ Q`, `c:pisot-separation`), the strips by slicing in the
first coordinate (`phys(w_{b_0} e_0) ≠ 0`) times the number `Q^{O(1)}` of lattice translates."

`clowF_cent_bad`: for `b_0 = (A_1 + 1) W`, trial scale `u = W` and every margin
`τ ≤ C_τ Q^{2(A_1+1) − B_1}`, the Haar measure of
`{x : ¬ good(Ψ_P(x))}` on `𝕋^{d−1}` is at most `C Q^{-c} + Q^{-1/2}`, uniformly in `P`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak GelfondSarnak.Pisot Matrix MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- `β^{(A_1+1)W} = Q^{A_1+1}`. -/
theorem clowF_beta_b0 (W : ℕ) :
    (β : ℝ) ^ ((csampA1 β + 1) * W) = ((β : ℝ) ^ W) ^ (csampA1 β + 1) := by
  rw [← pow_mul, mul_comm]

set_option maxHeartbeats 1000000 in
/-- Paper, c:pisot-lower-elimination (proof): the measure of the central points without a good
trial, for the level `b_0 = (A_1+1)W`, trial scale `W` and margins `τ ≤ C_τ Q^{2(A_1+1) − B_1}`. -/
theorem clowF_cent_bad (hP : IsPisot β) (hd : 2 ≤ dimP β) (mk : CLowMarker β) {c : Fld β}
    (hc : c ≠ 0) :
    ∃ Gt : ℕ, 1 ≤ Gt ∧ ∃ cb Cb : ℝ, 0 < cb ∧ 0 ≤ Cb ∧ ∀ Cτ : ℝ, 0 ≤ Cτ → ∃ W₀ : ℕ,
      ∀ W : ℕ, W₀ ≤ W → ∀ τ₂ : ℝ, 0 ≤ τ₂ →
        τ₂ ≤ Cτ * ((β : ℝ) ^ W) ^ (2 * ((csampA1 β : ℝ) + 1) - csampB1 β) →
        ∀ P : Fin (dimP β) → ℝ,
          (volume {x : UnitAddTorus (Fin (dimP β - 1)) |
            ¬ clowGood mk ((csampA1 β + 1) * W) (clowTrials Gt W) (mk.ε / 2) τ₂
              (clowPsi P (calgW c ((csampA1 β + 1) * W) ((csampA1 β + 1) * W)) x)}).toReal ≤
            Cb * ((β : ℝ) ^ W) ^ (-cb) + ((β : ℝ) ^ W) ^ (-(1 / 2 : ℝ)) := by
  classical
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  obtain ⟨hA, hB1, hF1, hF2, hη, hη1, hd2⟩ := clowF_exps hP hd
  obtain ⟨Gt, hGt, cb, Cb, Cs, hcb, hCb, hCs, ub, hbad⟩ := clow_cent_bad_volume hP mk
  refine ⟨Gt, hGt, cb, Cb, hcb, hCb, fun Cτ hCτ => ?_⟩
  obtain ⟨Cg, hCg, hWent⟩ := clowF_calgW_entry_le hP c
  obtain ⟨Csep, hCsep, hrow⟩ := clowF_W_row_ne_zero hP hd hc
  obtain ⟨CA, hCA, hAb⟩ := ctorTor_Amul_iter_bound hP
  have hn : 0 < dimP β - 1 := by omega
  obtain ⟨Pb, hPb⟩ : ∃ t : ℝ, |(∑ k, (calgB c k ⟨0, hn⟩ : ℝ) * β ^ (k : ℕ))⁻¹| = t := ⟨_, rfl⟩
  have hPb0 : 0 ≤ Pb := hPb ▸ abs_nonneg _
  obtain ⟨amax, hamax⟩ : ∃ t : ℝ, ∑ i, |mk.a i| = t := ⟨_, rfl⟩
  have hamax0 : 0 ≤ amax := hamax ▸ Finset.sum_nonneg fun i _ => abs_nonneg _
  obtain ⟨cn, hcn⟩ : ∃ t : ℝ, ((dimP β - 1 : ℕ) : ℝ) = t := ⟨_, rfl⟩
  have hcn0 : 0 ≤ cn := hcn ▸ Nat.cast_nonneg _
  have hd0 : (0 : ℝ) ≤ dimP β := by linarith
  obtain ⟨CR, hCR⟩ : ∃ t : ℝ, amax + 2 + dimP β * CA * cn * Cg = t := ⟨_, rfl⟩
  have hCR1 : 1 ≤ CR := by
    rw [← hCR]
    have := mul_nonneg (mul_nonneg (mul_nonneg hd0 hCA.le) hcn0) hCg.le
    linarith
  obtain ⟨W₁, hW₁⟩ := clowF_absorb hβ (Cs * (2 * CR + 3) ^ dimP β * Pb * Cτ) 1
    (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨W₂, hW₂⟩ := clowF_absorb_const hβ (Csep + 1) (show (0 : ℝ) < 1 by norm_num)
  refine ⟨max (max W₁ W₂) ub, fun W hW τ₂ hτ₂0 hτ₂ P => ?_⟩
  have hWa : W₁ ≤ W := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hW
  have hWb : W₂ ≤ W := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hW
  have hWc : ub ≤ W := le_trans (le_max_right _ _) hW
  obtain ⟨Q, hQ⟩ : ∃ t : ℝ, (β : ℝ) ^ W = t := ⟨_, rfl⟩
  have hQ1 : 1 ≤ Q := hQ ▸ clowF_Q_ge_one hβ W
  have hQ0 : 0 < Q := by linarith
  rw [hQ] at hτ₂ ⊢
  obtain ⟨b, hb⟩ : ∃ t : ℕ, (csampA1 β + 1) * W = t := ⟨_, rfl⟩
  rw [hb]
  have hβb : (β : ℝ) ^ b = Q ^ (csampA1 β + 1) := by rw [← hb, clowF_beta_b0, hQ]
  -- the radius of the lattice translates
  obtain ⟨R, hR⟩ : ∃ t : ℕ, ⌈CR * Q ^ (csampA1 β + 2)⌉₊ = t := ⟨_, rfl⟩
  have hQA2 : (1 : ℝ) ≤ Q ^ (csampA1 β + 2) := one_le_pow₀ hQ1
  have hRlo : CR * Q ^ (csampA1 β + 2) ≤ R := hR ▸ Nat.le_ceil _
  have hRhi : (R : ℝ) ≤ (CR + 1) * Q ^ (csampA1 β + 2) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ CR * Q ^ (csampA1 β + 2) by positivity)
    rw [hR] at this
    nlinarith
  -- the hypotheses of `clow_cent_bad_volume`
  have hcol := clowF_W_col_phys_bound hP hc b ⟨0, hn⟩
  have hrowc : ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ (β ^ W) ^ (1 : ℝ) →
      k ᵥ* calgW c b b ≠ 0 := by
    intro k hk hkQ
    rw [Real.rpow_one, hQ] at hkQ
    refine hrow k b hk ?_
    have h1 : (Csep + 1) ≤ Q := by have := hW₂ W hWb; rwa [Real.rpow_one, hQ] at this
    have hk0 : (0 : ℝ) ≤ ‖k‖ := norm_nonneg _
    have hkd : ‖k‖ ^ dimP β ≤ Q ^ dimP β := pow_le_pow_left₀ hk0 hkQ _
    have hQd : 0 < Q ^ dimP β := pow_pos hQ0 _
    calc Csep * ‖k‖ ^ dimP β ≤ Csep * Q ^ dimP β := mul_le_mul_of_nonneg_left hkd hCsep.le
      _ < (Csep + 1) * Q ^ dimP β := by nlinarith
      _ ≤ Q * Q ^ dimP β := mul_le_mul_of_nonneg_right h1 hQd.le
      _ = Q ^ (dimP β + 1) := by ring
      _ ≤ Q ^ (csampA1 β + 1) := pow_le_pow_right₀ hQ1 (by
          have : (dimP β : ℝ) + 1 ≤ csampA1 β := by nlinarith
          have h2 : dimP β + 1 ≤ csampA1 β := by exact_mod_cast this
          omega)
      _ = β ^ b := hβb.symm
  have hNset : ∀ e' : ℕ, 2 * e' ≤ W → ∀ (x : Fin (dimP β - 1) → ℝ),
      (∀ i, x i ∈ Set.Ioc (0 : ℝ) 1) → ∀ m : Fin (dimP β) → ℤ,
      (Amul^[e'] (P + ((calgW c b b).map (fun z : ℤ => (z : ℝ))) *ᵥ x) -
        fun k => (m k : ℝ)) ∈ ctorBox mk.a (mk.ε / 2) → m ∈ clowFIntBox (Amul^[e'] P) R := by
    intro e' he' x hx m hm
    refine clowF_int_box_mem _ _ _ fun i => ?_
    have hxi : ∀ j, |x j| ≤ 1 := fun j => by
      rw [abs_le]; exact ⟨by linarith [(hx j).1], (hx j).2⟩
    have hG := clowF_W_mulVec_le c b (hWent b) x hxi
    have hAG := hAb e' _ _ hG i
    have hsplit := ctorTor_Amul_iter_add e' P (((calgW c b b).map (fun z : ℤ => (z : ℝ))) *ᵥ x)
    simp only [ctorBox, Set.mem_setOf_eq] at hm
    have hmi := hm i
    rw [hsplit, Pi.sub_apply, Pi.add_apply] at hmi
    have hai : |mk.a i| ≤ amax := hamax ▸
      Finset.single_le_sum (f := fun j => |mk.a j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have hbe : (β : ℝ) ^ e' ≤ Q := hQ ▸ pow_le_pow_right₀ hβ.le (by omega)
    have hε2 : mk.ε / 2 ≤ 1 := by linarith [mk.ε_le]
    have hbound : (dimP β : ℝ) * (CA * β ^ e') * (((dimP β - 1 : ℕ) : ℝ) * (Cg * β ^ b) * 1) ≤
        dimP β * CA * cn * Cg * Q ^ (csampA1 β + 2) := by
      rw [hcn, hβb, mul_one]
      calc (dimP β : ℝ) * (CA * β ^ e') * (cn * (Cg * Q ^ (csampA1 β + 1)))
          ≤ (dimP β : ℝ) * (CA * Q) * (cn * (Cg * Q ^ (csampA1 β + 1))) := by
            gcongr
        _ = dimP β * CA * cn * Cg * Q ^ (csampA1 β + 2) := by ring
    have key : |(m i : ℝ) - (Amul^[e'] P) i| ≤
        |(Amul^[e'] P) i + (Amul^[e'] (((calgW c b b).map (fun z : ℤ => (z : ℝ))) *ᵥ x)) i -
          (m i : ℝ) - mk.a i| + |mk.a i| +
          |(Amul^[e'] (((calgW c b b).map (fun z : ℤ => (z : ℝ))) *ᵥ x)) i| := by
      rw [abs_le]
      constructor <;> linarith [neg_abs_le ((Amul^[e'] P) i + (Amul^[e'] (((calgW c b b).map
          (fun z : ℤ => (z : ℝ))) *ᵥ x)) i - (m i : ℝ) - mk.a i), le_abs_self ((Amul^[e'] P) i +
          (Amul^[e'] (((calgW c b b).map (fun z : ℤ => (z : ℝ))) *ᵥ x)) i - (m i : ℝ) - mk.a i),
        neg_abs_le (mk.a i), le_abs_self (mk.a i),
        neg_abs_le ((Amul^[e'] (((calgW c b b).map (fun z : ℤ => (z : ℝ))) *ᵥ x)) i),
        le_abs_self ((Amul^[e'] (((calgW c b b).map (fun z : ℤ => (z : ℝ))) *ᵥ x)) i)]
    have hCRQ : (amax + 1) + dimP β * CA * cn * Cg * Q ^ (csampA1 β + 2) ≤
        CR * Q ^ (csampA1 β + 2) := by
      rw [← hCR]; nlinarith
    linarith
  have hbv := hbad W hWc b τ₂ hτ₂0 hn P (calgW c b b) hcol.1 hrowc
    (fun e' => clowFIntBox (Amul^[e'] P) R) ((2 * R + 1) ^ dimP β)
    (fun e' => by
      have := clowF_int_box_card (Amul^[e'] P) R
      rwa [Fintype.card_fin] at this) hNset
  rw [hQ] at hbv
  -- numerics
  have hNc : (((2 * R + 1) ^ dimP β : ℕ) : ℝ) ≤
      (2 * CR + 3) ^ dimP β * Q ^ ((csampA1 β + 2) * dimP β) := by
    push_cast
    rw [pow_mul, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    nlinarith
  have hphys : |(∑ k, (calgW c b b k ⟨0, hn⟩ : ℝ) * β ^ (k : ℕ))⁻¹| ≤
      Q ^ (csampA1 β + 1) * Pb := by
    rw [← hβb, ← hPb]; exact hcol.2
  have hW1 := hW₁ W hWa
  rw [pow_one, hQ] at hW1
  have hexp : ((((csampA1 β + 2) * dimP β : ℕ) : ℝ) + ((csampA1 β + 1 : ℕ) : ℝ)) +
      (2 * ((csampA1 β : ℝ) + 1) - csampB1 β) ≤ -1 := by
    push_cast
    rw [hB1]
    nlinarith
  have hmain : Cs * W * (((2 * R + 1) ^ dimP β : ℕ) : ℝ) *
      |(∑ k, (calgW c b b k ⟨0, hn⟩ : ℝ) * β ^ (k : ℕ))⁻¹| * τ₂ ≤ Q ^ (-(1 / 2 : ℝ)) := by
    have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
    have h1 : Cs * W * (((2 * R + 1) ^ dimP β : ℕ) : ℝ) *
        |(∑ k, (calgW c b b k ⟨0, hn⟩ : ℝ) * β ^ (k : ℕ))⁻¹| * τ₂ ≤
        Cs * W * ((2 * CR + 3) ^ dimP β * Q ^ ((csampA1 β + 2) * dimP β)) *
          (Q ^ (csampA1 β + 1) * Pb) *
          (Cτ * Q ^ (2 * ((csampA1 β : ℝ) + 1) - csampB1 β)) := by
      gcongr
    have h2 : Cs * W * ((2 * CR + 3) ^ dimP β * Q ^ ((csampA1 β + 2) * dimP β)) *
          (Q ^ (csampA1 β + 1) * Pb) *
          (Cτ * Q ^ (2 * ((csampA1 β : ℝ) + 1) - csampB1 β)) =
        (Cs * (2 * CR + 3) ^ dimP β * Pb * Cτ * W) *
          Q ^ (((((csampA1 β + 2) * dimP β : ℕ) : ℝ) + ((csampA1 β + 1 : ℕ) : ℝ)) +
            (2 * ((csampA1 β : ℝ) + 1) - csampB1 β)) := by
      rw [← clowF_rpow_mul hQ0, ← clowF_rpow_mul hQ0, Real.rpow_natCast, Real.rpow_natCast]
      ring
    have h3 : (Cs * (2 * CR + 3) ^ dimP β * Pb * Cτ * W) *
          Q ^ (((((csampA1 β + 2) * dimP β : ℕ) : ℝ) + ((csampA1 β + 1 : ℕ) : ℝ)) +
            (2 * ((csampA1 β : ℝ) + 1) - csampB1 β)) ≤ Q ^ (1 / 2 : ℝ) * Q ^ (-1 : ℝ) :=
      mul_le_mul hW1 (clowF_rpow_mono hQ1 hexp) (Real.rpow_nonneg hQ0.le _)
        (Real.rpow_nonneg hQ0.le _)
    have h4 : Q ^ (1 / 2 : ℝ) * Q ^ (-1 : ℝ) = Q ^ (-(1 / 2 : ℝ)) := by
      rw [clowF_rpow_mul hQ0]; norm_num
    linarith
  have hnn : 0 ≤ Cb * Q ^ (-cb) + Q ^ (-(1 / 2 : ℝ)) :=
    add_nonneg (mul_nonneg hCb (Real.rpow_nonneg hQ0.le _)) (Real.rpow_nonneg hQ0.le _)
  refine ENNReal.toReal_le_of_le_ofReal hnn (hbv.trans (ENNReal.ofReal_le_ofReal ?_))
  linarith

end GelfondSarnak.PisotNumeration
