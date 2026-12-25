import GelfondSarnak.PisotNumeration.COstMChar
import GelfondSarnak.PisotNumeration.COstMFejer

/-!
# Ostrowski local estimate (assembly): arc bounds for the offsets of the vertices

Paper, c:ostrowski-local (proof): "The original offsets are test 4, and its nonzero-copy
Fourier estimates through `Q^6` give arc errors `O(Q^{-3})` by Fejér approximation."

* At a vertex `σ ≠ 0` (`costm_offset_vertex`): the draw characters (`costm_vertex_char`) give
  `|∑ mass · e(k y)| ≤ (∑ mass) C Q^{-20}` for `0 < |k| ≤ ⌈Q^3⌉`, and Fejér approximation
  (`costm_fejer_arc`) gives the arc bound `(32 M + 1)(ℓ + Q^{-3})`.
* At the vertex `σ = 0` the offset is a function of `X'`, whose law is that of `x` up to
  `C Q^{-5}`; test 4 applies (`costm_offset_zero`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset

/-- The numerics of the Fejér arc bound. -/
lemma costm_arc_num {Q M MB CU ℓ K1 : ℝ} (hQ : 2 ≤ Q) (hM0 : 0 ≤ M) (hMB : M ≤ MB)
    (hCU : 0 ≤ CU) (hMCU : MB * CU ≤ Q) (hK1 : Q ^ 3 ≤ K1) (hK2 : K1 ≤ 2 * Q ^ 3)
    (hℓ : 0 ≤ ℓ) :
    (32 * ℓ + 8 / K1) * (M + K1 * (M * (CU * Q ^ (-20 : ℝ)))) ≤
      (32 * MB + 1) * (ℓ + Q ^ (-3 : ℝ)) := by
  have hQ0 : 0 < Q := by linarith
  have hu : 0 < Q ^ 3 := by positivity
  have hK0 : 0 < K1 := lt_of_lt_of_le hu hK1
  rw [Real.rpow_neg hQ0.le, Real.rpow_neg hQ0.le]
  have e20 : Q ^ (20 : ℝ) = Q ^ 3 * Q * Q ^ 16 := by
    rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  have e3 : Q ^ (3 : ℝ) = Q ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [e20, e3]
  have hQ16 : 64 ≤ Q ^ 16 := by
    have : (2 : ℝ) ^ 16 ≤ Q ^ 16 := pow_le_pow_left₀ (by norm_num) hQ 16
    norm_num at this; linarith
  have hMC : M * CU ≤ Q := le_trans (mul_le_mul_of_nonneg_right hMB hCU) hMCU
  have h1 : K1 * (M * (CU * (Q ^ 3 * Q * Q ^ 16)⁻¹)) ≤ 1 / 32 := by
    have h16 : 0 < Q ^ 16 := by positivity
    rw [show K1 * (M * (CU * (Q ^ 3 * Q * Q ^ 16)⁻¹)) =
      (K1 / Q ^ 3) * (M * CU / Q) * (Q ^ 16)⁻¹ by field_simp]
    have ha : K1 / Q ^ 3 ≤ 2 := by rw [div_le_iff₀ hu]; linarith
    have hb : M * CU / Q ≤ 1 := by rw [div_le_iff₀ hQ0]; linarith
    have hc : (Q ^ 16)⁻¹ ≤ 1 / 64 := by
      rw [inv_le_comm₀ h16 (by norm_num)]; norm_num; linarith
    have ha0 : 0 ≤ K1 / Q ^ 3 := by positivity
    have hb0 : 0 ≤ M * CU / Q := by positivity
    calc K1 / Q ^ 3 * (M * CU / Q) * (Q ^ 16)⁻¹ ≤ 2 * 1 * (1 / 64) := by
          refine mul_le_mul (mul_le_mul ha hb hb0 (by norm_num)) hc (by positivity) (by norm_num)
      _ ≤ 1 / 32 := by norm_num
  have h2 : 8 / K1 ≤ 8 * (Q ^ 3)⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ hK0 hu).2 hK1) (by norm_num)
  have hA0 : 0 ≤ 32 * ℓ + 8 / K1 := by positivity
  have hB : M + K1 * (M * (CU * (Q ^ 3 * Q * Q ^ 16)⁻¹)) ≤ MB + 1 / 32 := by linarith
  have hv0 : 0 ≤ (Q ^ 3)⁻¹ := by positivity
  calc (32 * ℓ + 8 / K1) * (M + K1 * (M * (CU * (Q ^ 3 * Q * Q ^ 16)⁻¹)))
      ≤ (32 * (ℓ + (Q ^ 3)⁻¹)) * (MB + 1 / 32) := by
        refine mul_le_mul (by linarith) hB ?_ (by positivity)
        have : 0 ≤ K1 * (M * (CU * (Q ^ 3 * Q * Q ^ 16)⁻¹)) := by positivity
        linarith
    _ = (32 * MB + 1) * (ℓ + (Q ^ 3)⁻¹) := by ring

section Off

variable (a : ℕ → ℕ) (sh : COstLShape) (ε N : ℝ) (data : COstLData sh) {A : ℕ}
  (B : Fin data.count → ℕ) (hist : ∀ ι, CUpHistory A (B ι)) (p : Fin data.count → Prop)
  [DecidablePred p]

/-- Paper, c:ostrowski-local (proof): arc bounds for the offset of a copy `(σ, g, j)` with
`σ ≠ 0`, from the conditional draw characters and Fejér approximation. -/
theorem costm_offset_vertex {CU : ℝ} (hCU : 0 ≤ CU) {Q : ℝ} (hQ2 : 2 ≤ Q)
    (hmass : ∑ ω, costmMass data B hist p ω ≤ max sh.massBound 0)
    (hMQ : max sh.massBound 0 * CU ≤ Q)
    (h6 : ∀ ι, p ι → ∀ b, (hist ι).base.weight b ≠ 0 → ∀ k : Fin A,
      ∀ pre : List (Fin (B ι) × Fin (B ι)),
      pre.length = k.val → ∀ a' : Fin 1 → ℤ, a' ≠ 0 → (∀ m, |(a' m : ℝ)| ≤ Q ^ 6) →
      ∀ H : Polynomial ℝ, H.natDegree ≤ sh.s →
        H.coeff sh.s = cupRow a' (fun _ : Fin 1 => (data.datum ι).lead sh.g₀ * alpha a) *
          ((hist ι).D b k : ℝ) ^ sh.s →
        ‖((hist ι).law b pre).complex (fun p => GelfondSarnak.e (H.eval (p.val : ℝ)))‖ ≤
          CU * Q ^ (-20 : ℝ))
    (σ : Fin A → Bool) (hσ : ∃ k, σ k = true) (j : Fin sh.nS) (bo ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    ∑ ω, costmMass data B hist p ω * (if Int.fract (alpha a *
        (costmArg data B hist ω (σ, sh.g₀, j) 0 - costmArg data B hist ω (costmκ₀ A sh) 0) - bo) < ℓ
        then 1 else 0) ≤ (32 * max sh.massBound 0 + 1) * (ℓ + Q ^ (-3 : ℝ)) := by
  classical
  have hQ0 : 0 < Q := by linarith
  set K : ℕ := ⌈Q ^ 3⌉₊ with hK
  have hK1 : Q ^ 3 ≤ (K : ℝ) + 1 := by
    have := Nat.le_ceil (Q ^ 3); rw [← hK] at this; linarith
  have hK2 : (K : ℝ) + 1 ≤ 2 * Q ^ 3 := by
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ Q ^ 3)
    rw [← hK] at this
    have : (8 : ℝ) ≤ Q ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hQ2 3; norm_num at this; linarith
    linarith
  have hKQ : (K : ℝ) ≤ Q ^ 6 := by
    have h8 : (8 : ℝ) ≤ Q ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hQ2 3; norm_num at this; linarith
    have e6 : Q ^ 6 = Q ^ 3 * Q ^ 3 := by ring
    nlinarith
  set y : costmΩ data B hist → ℝ := fun ω => alpha a *
    (costmArg data B hist ω (σ, sh.g₀, j) 0 - costmArg data B hist ω (costmκ₀ A sh) 0) with hy
  set M := ∑ ω, costmMass data B hist p ω with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun ω _ => costm_mass_nonneg data B hist p ω
  have hchar : ∀ k : ℤ, k ≠ 0 → |k| ≤ K →
      ‖∑ ω, (costmMass data B hist p ω : ℂ) * Pisot.ePhase (k * y ω)‖ ≤
        M * (CU * Q ^ (-20 : ℝ)) := by
    intro k hk hkK
    have hkQ : |(k : ℝ)| ≤ Q ^ 6 := by
      have : |(k : ℝ)| ≤ K := by exact_mod_cast hkK
      linarith
    rw [Fintype.sum_sigma]
    have hι : ∀ ι : Fin data.count, ‖∑ x : (hist ι).Base × (Fin A → Fin (B ι) × Fin (B ι)),
        (costmMass data B hist p ⟨ι, x⟩ : ℂ) * Pisot.ePhase (k * y ⟨ι, x⟩)‖ ≤
        (if p ι then data.mass ι else 0) * (CU * Q ^ (-20 : ℝ)) := by
      intro ι
      rw [Fintype.sum_prod_type]
      have e : ∀ (b : (hist ι).Base) (sq : Fin A → Fin (B ι) × Fin (B ι)),
          (costmMass data B hist p ⟨ι, (b, sq)⟩ : ℂ) * Pisot.ePhase (k * y ⟨ι, (b, sq)⟩) =
          (((if p ι then data.mass ι else 0) * (hist ι).base.weight b : ℝ) : ℂ) *
            ((clocSeqW A ((hist ι).law b) sq : ℂ) * GelfondSarnak.e ((k : ℝ) * (alpha a *
              (((data.datum ι).P sh.g₀ j).eval ((hist ι).point b (List.ofFn sq) σ : ℝ) -
                ((data.datum ι).P sh.g₀ sh.jstar).eval ((hist ι).X b : ℝ))))) := by
        intro b sq
        simp only [costmMass, hy, costmArg, costmκ₀, CUpHistory.cloc_point_zero, Int.cast_zero,
          mul_zero, add_zero, costm_ePhase_eq_e]
        push_cast
        ring
      simp_rw [e, ← Finset.mul_sum]
      refine (norm_sum_le _ _).trans ?_
      have hb : ∀ b : (hist ι).Base, ‖(((if p ι then data.mass ι else 0) *
          (hist ι).base.weight b : ℝ) : ℂ) * ∑ sq, (clocSeqW A ((hist ι).law b) sq : ℂ) *
            GelfondSarnak.e ((k : ℝ) * (alpha a *
              (((data.datum ι).P sh.g₀ j).eval ((hist ι).point b (List.ofFn sq) σ : ℝ) -
                ((data.datum ι).P sh.g₀ sh.jstar).eval ((hist ι).X b : ℝ))))‖ ≤
          (if p ι then data.mass ι else 0) * (hist ι).base.weight b * (CU * Q ^ (-20 : ℝ)) := by
        intro b
        have hnn : 0 ≤ (if p ι then data.mass ι else 0) * (hist ι).base.weight b := by
          refine mul_nonneg ?_ ((hist ι).base.nonneg _)
          split_ifs
          · exact data.mass_nonneg _
          · exact le_rfl
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
        by_cases hpι : p ι
        · by_cases hwb : (hist ι).base.weight b = 0
          · simp [hwb]
          · refine mul_le_mul_of_nonneg_left ?_ hnn
            exact costm_vertex_char sh.s_pos (hist ι) Q CU _ (h6 ι hpι) (alpha a) _ _
              ((data.datum ι).degree_eq _ _) (by rw [(data.datum ι).lead_eq]) b hwb σ hσ k hk
              hkQ
        · simp [hpι]
      refine (Finset.sum_le_sum fun b _ => hb b).trans (le_of_eq ?_)
      rw [← Finset.sum_mul, ← Finset.mul_sum, (hist ι).base.total, mul_one]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun ι _ => hι ι).trans ?_)
    rw [← Finset.sum_mul, ← costm_mass_sum data B hist p]
  have hE0 : 0 ≤ M * (CU * Q ^ (-20 : ℝ)) := by
    have := Real.rpow_nonneg hQ0.le (-20 : ℝ); positivity
  have harc := costm_fejer_arc (costmMass data B hist p) (costm_mass_nonneg data B hist p) y K
    hE0 hchar bo ℓ hℓ
  refine harc.trans ?_
  exact costm_arc_num hQ2 hM0 hmass hCU hMQ hK1 hK2 hℓ

/-- Paper, c:ostrowski-local (proof): arc bounds for the offset of a copy `(0, g, j)`,
`j ≠ j_*`: the law of `X'` is that of `x` up to `C Q^{-5}`, and test 4. -/
theorem costm_offset_zero (hyp : OstrowskiLocalHypotheses a sh ε N data) {CU : ℝ}
    (hCU : 0 ≤ CU) (hQ2 : 2 ≤ costlQ ε N) (hMQ : max sh.massBound 0 * CU ≤ costlQ ε N)
    (h2 : ∀ ι, p ι → ∀ E : Set ℤ, |(hist ι).base.real (fun b => E.indicator 1 ((hist ι).X b)) -
        cupRealMean ⌊N ^ 2⌋₊ (E.indicator 1)| ≤ CU * costlQ ε N ^ (-5 : ℝ))
    (j : Fin sh.nS) (hj : j ≠ sh.jstar) (bo ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) :
    ∑ ω, costmMass data B hist p ω * (if Int.fract (alpha a *
        (costmArg data B hist ω ((fun _ => false), sh.g₀, j) 0 -
          costmArg data B hist ω (costmκ₀ A sh) 0) - bo) < ℓ then 1 else 0) ≤
      (|sh.C₁| + 1) * (ℓ + costlQ ε N ^ (-3 : ℝ)) := by
  classical
  set Q := costlQ ε N with hQdef
  have hQ0 : 0 < Q := by linarith
  have hQ5' : 0 ≤ Q ^ (-5 : ℝ) := Real.rpow_nonneg hQ0.le _
  have hQ3' : 0 ≤ Q ^ (-3 : ℝ) := Real.rpow_nonneg hQ0.le _
  set φ : Fin data.count → ℤ → ℝ := fun ι x => if Int.fract (alpha a *
    (((data.datum ι).P sh.g₀ j).eval (x : ℝ) - ((data.datum ι).P sh.g₀ sh.jstar).eval (x : ℝ)) -
      bo) < ℓ then 1 else 0 with hφ
  have hφ01' : ∀ ι x, φ ι x = 0 ∨ φ ι x = 1 := fun ι x => by
    simp only [hφ]; split_ifs <;> simp
  have hφ01 : ∀ ι x, 0 ≤ φ ι x := fun ι x => by
    rcases hφ01' ι x with h | h <;> rw [h]
    norm_num
  have e1 : ∑ ω, costmMass data B hist p ω * (if Int.fract (alpha a *
        (costmArg data B hist ω ((fun _ => false), sh.g₀, j) 0 -
          costmArg data B hist ω (costmκ₀ A sh) 0) - bo) < ℓ then 1 else 0) =
      ∑ ι, (if p ι then data.mass ι else 0) *
        (hist ι).base.real (fun b => φ ι ((hist ι).X b)) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun ι _ => ?_
    rw [← CUpHistory.cloc_mean_base, ← costm_mass_sum_inner]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [costmArg, costmκ₀, CUpHistory.cloc_point_zero, Int.cast_zero, mul_zero,
      add_zero, hφ]
  rw [e1]
  have hφ' : ∀ ι, φ ι = {x : ℤ | φ ι x = 1}.indicator 1 := by
    intro ι; funext x
    rcases hφ01' ι x with h | h
    · rw [h, Set.indicator_of_notMem (by simp [h])]
    · rw [h, Set.indicator_of_mem (by simp [h])]; rfl
  have hstep : ∀ ι, (if p ι then data.mass ι else 0) *
      (hist ι).base.real (fun b => φ ι ((hist ι).X b)) ≤
      data.mass ι * cupRealMean ⌊N ^ 2⌋₊ (φ ι) + data.mass ι * (CU * Q ^ (-5 : ℝ)) := by
    intro ι
    have hmean0 : 0 ≤ cupRealMean ⌊N ^ 2⌋₊ (φ ι) := by
      unfold cupRealMean
      exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun x _ => hφ01 ι x)
    by_cases hpι : p ι
    · rw [if_pos hpι, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (data.mass_nonneg _)
      have := h2 ι hpι {x : ℤ | φ ι x = 1}
      rw [← hφ' ι] at this
      have e2 : (hist ι).base.real (fun b => φ ι ((hist ι).X b)) =
          (hist ι).base.real (fun b => {x : ℤ | φ ι x = 1}.indicator 1 ((hist ι).X b)) :=
        congrArg _ (funext fun b => congrFun (hφ' ι) _)
      rw [e2]
      linarith [(abs_le.1 this).2]
    · rw [if_neg hpι, zero_mul]
      exact add_nonneg (mul_nonneg (data.mass_nonneg _) hmean0)
        (mul_nonneg (data.mass_nonneg _) (mul_nonneg hCU hQ5'))
  refine (Finset.sum_le_sum fun ι _ => hstep ι).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  have hoff := hyp.offset j hj bo ℓ hℓ0 hℓ1
  have hoffeq : ∑ ι, data.mass ι * cupRealMean ⌊N ^ 2⌋₊ (φ ι) =
      costlOffsetMass a sh N data j bo ℓ := rfl
  rw [hoffeq]
  have hm2 : (∑ ι, data.mass ι) * (CU * Q ^ (-5 : ℝ)) ≤ Q ^ (-3 : ℝ) := by
    have hm : ∑ ι, data.mass ι ≤ max sh.massBound 0 := hyp.mass_le.trans (le_max_left _ _)
    have hm0 : 0 ≤ ∑ ι, data.mass ι := Finset.sum_nonneg fun ι _ => data.mass_nonneg ι
    have h1 : (∑ ι, data.mass ι) * (CU * Q ^ (-5 : ℝ)) ≤ Q * Q ^ (-5 : ℝ) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hm hCU).trans hMQ) hQ5'
    have h2' : Q * Q ^ (-5 : ℝ) ≤ Q ^ (-3 : ℝ) := by
      rw [show Q * Q ^ (-5 : ℝ) = Q ^ (-4 : ℝ) by
        rw [show (-4 : ℝ) = 1 + (-5) by norm_num, Real.rpow_add hQ0, Real.rpow_one]]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    linarith
  have h3 : sh.C₁ * (ℓ + Q ^ (-3 : ℝ)) ≤ |sh.C₁| * (ℓ + Q ^ (-3 : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  nlinarith

end Off

end GelfondSarnak.PisotNumeration.COst
