import GelfondSarnak.PisotNumeration.COstMHyp

/-!
# Ostrowski local estimate (assembly): the scale and the parameters of the upper tree

Paper, c:ostrowski-local (proof): "For upper factors apply Lemma c:upper-tree with torus
dimension two, target `α_* = α`, and `q_b = P_h`."

The instantiation: labels `(i, k)`, `r = H + 1 + k ∈ (H, m]`, heights `ε r ≤ L_b`,
`L_b = n_g L_* + n_g`, at most `4 L_b/ε + 40` labels (`costm_card`); `T = ⌈Q^{10000}⌉ ≤ Q^{10001}`
(`costm_T_le`); `Q = N^ε` is large for large `N` (`costm_scale`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset

/-- `Q = N^ε ≥ X₀` for large `N`. -/
lemma costm_scale {ε : ℝ} (hε : 0 < ε) (X₀ : ℝ) (hX₀ : 1 ≤ X₀) :
    ∃ Ns : ℝ, ∀ N, Ns ≤ N → 1 ≤ N ∧ X₀ ≤ costlQ ε N := by
  refine ⟨X₀ ^ (1 / ε), fun N hN => ?_⟩
  have h1 : 1 ≤ X₀ ^ (1 / ε) := Real.one_le_rpow hX₀ (by positivity)
  refine ⟨h1.trans hN, ?_⟩
  unfold costlQ
  calc X₀ = (X₀ ^ (1 / ε)) ^ ε := by
        rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hε.ne', Real.rpow_one]
    _ ≤ N ^ ε := Real.rpow_le_rpow (by linarith) hN hε.le

/-- `T = ⌈Q^{10000}⌉ ≤ Q^{10001}` for `Q ≥ 2`. -/
lemma costm_T_le {ε N : ℝ} (hQ : 2 ≤ costlQ ε N) :
    1 ≤ costlT ε N ∧ (costlT ε N : ℝ) ≤ costlQ ε N ^ (10001 : ℝ) := by
  set Q := costlQ ε N with hQdef
  have hQ0 : 0 < Q := by linarith
  have hx : 1 ≤ Q ^ (10000 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  unfold costlT costcT
  rw [← hQdef]
  refine ⟨Nat.one_le_iff_ne_zero.2 fun h => ?_, ?_⟩
  · have := Nat.le_ceil (Q ^ (10000 : ℝ)); rw [h, Nat.cast_zero] at this; linarith
  · have h1 := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ Q ^ (10000 : ℝ))
    rw [show (10001 : ℝ) = 10000 + 1 by norm_num, Real.rpow_add hQ0, Real.rpow_one]
    nlinarith

/-- `H < m` for `0 < ε ≤ 1`, `L_* > 2`. -/
lemma costm_H_lt_M {ε L : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hL : 2 < L) :
    costlH ε < costlM L ε := by
  unfold costlH costlM
  have h1 : (⌈1 / ε⌉₊ : ℝ) < 1 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
  have h2 : L / ε ≤ ⌈L / ε⌉₊ := Nat.le_ceil _
  have h3 : 1 / ε + 1 ≤ L / ε := by
    have h4 : 1 ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
    have : L / ε = L * (1 / ε) := by ring
    nlinarith
  exact_mod_cast (lt_of_lt_of_le h1 (h3.trans h2))

/-- `m − H ≤ L_*/ε + 1`. -/
lemma costm_count_le {ε : ℝ} (hε : 0 < ε) (sh : COstLShape) :
    (costlUpperCount sh ε : ℝ) ≤ sh.Lstar / ε + 1 := by
  unfold costlUpperCount costlM
  have hL0 : 0 ≤ sh.Lstar / ε := div_nonneg (by linarith [sh.Lstar_gt]) hε.le
  have := Nat.ceil_lt_add_one hL0
  calc ((⌈sh.Lstar / ε⌉₊ - costlH ε : ℕ) : ℝ) ≤ ⌈sh.Lstar / ε⌉₊ := by
        exact_mod_cast Nat.sub_le _ _
    _ ≤ sh.Lstar / ε + 1 := this.le

/-- The number of upper labels is at most `4 L_b/ε + 40`. -/
lemma costm_card {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (sh : COstLShape) :
    (Fintype.card (Fin sh.ng × Fin (costlUpperCount sh ε)) : ℝ) ≤
      4 * (sh.ng * sh.Lstar + sh.ng) / ε + 40 := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  push_cast
  have hc := costm_count_le hε sh
  have hng0 : (0 : ℝ) ≤ sh.ng := Nat.cast_nonneg _
  have hL0 : 0 ≤ sh.Lstar := by linarith [sh.Lstar_gt]
  have h4 : (sh.ng : ℝ) ≤ sh.ng / ε := by rw [le_div_iff₀ hε]; nlinarith
  have h5 : (sh.ng : ℝ) * sh.Lstar / ε ≥ 0 := by positivity
  have e1 : 4 * ((sh.ng : ℝ) * sh.Lstar + sh.ng) / ε =
      4 * ((sh.ng : ℝ) * sh.Lstar / ε) + 4 * ((sh.ng : ℝ) / ε) := by ring
  calc (sh.ng : ℝ) * (costlUpperCount sh ε) ≤ sh.ng * (sh.Lstar / ε + 1) :=
        mul_le_mul_of_nonneg_left hc hng0
    _ = (sh.ng : ℝ) * sh.Lstar / ε + sh.ng := by ring
    _ ≤ 4 * ((sh.ng * sh.Lstar + sh.ng)) / ε + 40 := by
        rw [e1]
        have : (0 : ℝ) ≤ sh.ng / ε := by positivity
        linarith

/-- The heights `ε (H + 1 + k)` are at most `L_b = n_g L_* + n_g`. -/
lemma costm_heights {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (sh : COstLShape) (hng : 1 ≤ sh.ng)
    (k : Fin (costlUpperCount sh ε)) :
    ε * ((costlH ε + 1 + k : ℕ) : ℝ) ≤ sh.ng * sh.Lstar + sh.ng := by
  have hk := k.2
  have hm : costlH ε + 1 + k ≤ costlM sh.Lstar ε := by
    unfold costlUpperCount at hk; omega
  have hm' : ((costlH ε + 1 + k : ℕ) : ℝ) ≤ sh.Lstar / ε + 1 := by
    have h1 : ((costlH ε + 1 + k : ℕ) : ℝ) ≤ costlM sh.Lstar ε := by exact_mod_cast hm
    have h2 := Nat.ceil_lt_add_one (div_nonneg (by linarith [sh.Lstar_gt] : (0 : ℝ) ≤ sh.Lstar)
      hε.le)
    unfold costlM at h1
    linarith
  have hng' : (1 : ℝ) ≤ sh.ng := by exact_mod_cast hng
  have hL0 : 0 ≤ sh.Lstar := by linarith [sh.Lstar_gt]
  calc ε * ((costlH ε + 1 + k : ℕ) : ℝ) ≤ ε * (sh.Lstar / ε + 1) :=
        mul_le_mul_of_nonneg_left hm' hε.le
    _ = sh.Lstar + ε := by field_simp
    _ ≤ sh.ng * sh.Lstar + sh.ng := by nlinarith

/-- The lower values of bounded factors have modulus at most one. -/
lemma costm_lowerValue_norm_le (a : ℕ → ℕ) {ng : ℕ} (g₀ : Fin ng) (ε N : ℝ) (i : Fin ng)
    {F : COstLFactors} (hF : F.Bounded) (v : ℝ) : ‖costlLowerValue a g₀ ε N i F v‖ ≤ 1 := by
  unfold costlLowerValue
  rw [norm_mul]
  have h1 : ‖∏ r ∈ costlDisc g₀ ε i, F.disc r (costlWin a ε N r (alpha a * v))‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun r _ => hF _ _)
  have h2 : ‖(if i = g₀ then eR (F.θ * (costcZ a (costlh a ε N 1) (alpha a * v) : ℝ))
      else 1)‖ ≤ 1 := by
    split_ifs
    · unfold eR
      rw [Complex.norm_exp]
      simp
    · simp
  exact mul_le_one₀ h1 (norm_nonneg _) h2

end GelfondSarnak.PisotNumeration.COst
