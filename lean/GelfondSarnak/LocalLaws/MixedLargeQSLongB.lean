import GelfondSarnak.LocalLaws.MixedLargeQSLongA
import GelfondSarnak.PisotNumeration.CSmp4RepAux
import GelfondSarnak.PisotNumeration.CSmp4Err

/-!
# Mixed character bounds, case Q: scale lemmas for the long boxes

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-translation`, case Q: elementary facts
used in the error bookkeeping of a long box.

* `mixedQ_pow_exp_le`, `mixedQ_pow_exp_ge`: `N^a ≤ [a]^+ = Q^{⌈a log_Q N⌉} ≤ Q N^a`;
* `mixedQ_Jz_spec`: the window `J_z` with `Q^{J_z} ≤ T < Q^{J_z + 1}`;
* `mixedQ_rep_add`: adding at most a few summands to the represented set;
* `mixedQ_tc_quot`: the quotient `(D + q_{L_p}) / q_{L_p − 1}` of the high-word count.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset

/-- `[a]^+ = Q^{⌈a log_Q N⌉} ≤ Q N^a`. -/
theorem mixedQ_pow_exp_le {q : ℕ} {ε N a : ℝ} (hε : 0 < ε) (ha : 0 < a)
    (hsc : MixedQScaleOK q ε N) :
    (mixedQRadix q ε N : ℝ) ^ mixedQExp q ε N a ≤ (mixedQRadix q ε N : ℝ) * N ^ a := by
  set Q : ℝ := (mixedQRadix q ε N : ℝ) with hQ
  have hQ1 : 1 < Q := hsc.Q_gt
  have hN0 : 0 < N := by linarith [hsc.N_gt]
  have hlt := mixedQ_exp_lt hε ha hsc
  rw [← Real.rpow_natCast]
  calc Q ^ (mixedQExp q ε N a : ℝ) ≤ Q ^ (a * Real.logb Q N + 1) :=
        Real.rpow_le_rpow_of_exponent_le hQ1.le hlt.le
    _ = Q * N ^ a := by
        rw [Real.rpow_add (by linarith), Real.rpow_one, mul_comm a, Real.rpow_mul (by linarith),
          Real.rpow_logb (by linarith) hQ1.ne' hN0]
        ring

/-- `N^a ≤ [a]^+`. -/
theorem mixedQ_pow_exp_ge {q : ℕ} {ε N a : ℝ} (hε : 0 < ε) (ha : 0 ≤ a)
    (hsc : MixedQScaleOK q ε N) :
    N ^ a ≤ (mixedQRadix q ε N : ℝ) ^ mixedQExp q ε N a := by
  set Q : ℝ := (mixedQRadix q ε N : ℝ) with hQ
  have hQ1 : 1 < Q := hsc.Q_gt
  have hN0 : 0 < N := by linarith [hsc.N_gt]
  have hge : a * Real.logb Q N ≤ mixedQExp q ε N a := Nat.le_ceil _
  rw [← Real.rpow_natCast]
  calc N ^ a = Q ^ (a * Real.logb Q N) := by
        rw [mul_comm a, Real.rpow_mul (by linarith), Real.rpow_logb (by linarith) hQ1.ne' hN0]
    _ ≤ Q ^ (mixedQExp q ε N a : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ1.le hge

/-- The window `J = ⌊log_Q T⌋`: `Q^J ≤ T < Q^{J+1}`. -/
theorem mixedQ_Jz_spec {Q T : ℝ} (hQ : 1 < Q) (hT : 1 ≤ T) :
    Q ^ ⌊Real.logb Q T⌋₊ ≤ T ∧ T < Q ^ (⌊Real.logb Q T⌋₊ + 1) := by
  have hT0 : 0 < T := by linarith
  have hl : 0 ≤ Real.logb Q T := Real.logb_nonneg hQ hT
  have hTe : Q ^ Real.logb Q T = T := Real.rpow_logb (by linarith) hQ.ne' hT0
  constructor
  · rw [← Real.rpow_natCast]
    calc Q ^ (⌊Real.logb Q T⌋₊ : ℝ) ≤ Q ^ Real.logb Q T :=
          Real.rpow_le_rpow_of_exponent_le hQ.le (Nat.floor_le hl)
      _ = T := hTe
  · rw [← Real.rpow_natCast]
    calc T = Q ^ Real.logb Q T := hTe.symm
      _ < Q ^ ((⌊Real.logb Q T⌋₊ + 1 : ℕ) : ℝ) := by
          apply Real.rpow_lt_rpow_of_exponent_lt hQ
          push_cast; exact Nat.lt_floor_add_one _

/-- `Q^a ≤ Q^b → a ≤ b` for `Q > 1`. -/
theorem mixedQ_pow_le_pow_iff {Q : ℝ} (hQ : 1 < Q) {a b : ℕ} (h : Q ^ a ≤ Q ^ b) : a ≤ b :=
  (pow_le_pow_iff_right₀ hQ).mp h

/-- Adding the summands of `J \ J₀` to a representation on `J₀ ⊆ J` costs `#(J \ J₀)/Y`. -/
theorem mixedQ_rep_add {sh : MixedQShape} {ε N : ℝ} {k : ℕ} {α Y : ℝ} {G : ℕ → ℂ}
    {J₀ J : Finset ℕ} {e : ℝ} (h : MixedCharLocalRepQ sh ε N k α Y G J₀ e) (hY : 0 < Y)
    (hG : ∀ n, ‖G n‖ ≤ 1) (hsub : J₀ ⊆ J) :
    MixedCharLocalRepQ sh ε N k α Y G J (e + ((J \ J₀).card : ℝ) / Y) := by
  obtain ⟨fr, hfr, data, hHyp, tw, htw, f, hf, Gz, hGz, term, hterm, hrep⟩ := h
  refine ⟨fr, hfr, data, hHyp, tw, htw, f, hf, Gz, hGz, term, hterm, ?_⟩
  set M := ∑ ι, (data.mass ι : ℂ) * term ι *
    cupOriginalMean ⌊N ^ 2⌋₊ (mixedQT sh.q ε N) (data.datum ι).step (tw ι)
      (data.datum ι).P fr.grp fr.v (f ι) (mixedQLower sh ε N α Gz) with hM
  have hsplit : ∑ y ∈ J, G y = ∑ y ∈ J₀, G y + ∑ y ∈ J \ J₀, G y := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
  have e1 : (Y : ℂ)⁻¹ * ∑ y ∈ J, G y - M =
      ((Y : ℂ)⁻¹ * ∑ y ∈ J₀, G y - M) + (Y : ℂ)⁻¹ * ∑ y ∈ J \ J₀, G y := by
    rw [hsplit]; ring
  rw [e1]
  refine (norm_add_le _ _).trans (add_le_add hrep ?_)
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hY.le, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ‖∑ y ∈ J \ J₀, G y‖ ≤ ∑ y ∈ J \ J₀, ‖G y‖ := norm_sum_le _ _
    _ ≤ ∑ _y ∈ J \ J₀, (1 : ℝ) := Finset.sum_le_sum fun y _ => hG y
    _ = ((J \ J₀).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]

/-- The quotient of the high-word count at `L_p = h_J`: `(D + q_{L_p}) / q_{L_p − 1} ≤
2D/Q^J + 4`. -/
theorem mixedQ_tc_quot {q : ℕ} {ε N : ℝ} (hQ : (1 : ℝ) < mixedQRadix q ε N) {J : ℕ}
    (hJ : 1 ≤ J) (D : ℕ) :
    ((((D + COst.q mixedZeckA (mixedQZh q ε N J)) /
        COst.q mixedZeckA (mixedQZh q ε N J - 1) : ℕ)) : ℝ) ≤
      2 * D / (mixedQRadix q ε N : ℝ) ^ J + 4 := by
  set Q : ℝ := (mixedQRadix q ε N : ℝ)
  set Lp := mixedQZh q ε N J with hLp
  have hLp1 : 1 ≤ Lp := mixedQZh_pos hQ hJ
  obtain ⟨hq1, hq2⟩ := mixedQZh_bounds hQ hJ
  have hsucc : (COst.q mixedZeckA Lp : ℝ) ≤ 2 * COst.q mixedZeckA (Lp - 1) := by
    have := cost_q_succ_le mixedZeckA_bounded (Lp - 1)
    rw [Nat.sub_add_cancel hLp1] at this
    exact_mod_cast this
  have hQJ : 0 < Q ^ J := pow_pos (by linarith) J
  have hq0 : Q ^ J / 2 ≤ (COst.q mixedZeckA (Lp - 1) : ℝ) := by linarith
  have hq0p : 0 < (COst.q mixedZeckA (Lp - 1) : ℝ) := lt_of_lt_of_le (by positivity) hq0
  have h1 : ((((D + COst.q mixedZeckA Lp) / COst.q mixedZeckA (Lp - 1) : ℕ)) : ℝ) ≤
      ((D : ℝ) + COst.q mixedZeckA Lp) / COst.q mixedZeckA (Lp - 1) := by
    have := Nat.cast_div_le (α := ℝ) (m := D + COst.q mixedZeckA Lp)
      (n := COst.q mixedZeckA (Lp - 1))
    push_cast at this; exact this
  refine h1.trans ?_
  rw [div_le_iff₀ hq0p]
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have h2 : 2 * (D : ℝ) / Q ^ J * (COst.q mixedZeckA (Lp - 1) : ℝ) ≥ D := by
    rw [div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ hQJ]
    nlinarith
  nlinarith

end GelfondSarnak.LocalLaws
