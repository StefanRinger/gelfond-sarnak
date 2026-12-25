import GelfondSarnak.PisotNumeration.COstKForce

/-!
# Marked Ostrowski cube: the bound for a good offset

Paper, Appendix `pisot.tex`, proof of Lemma `c:ostrowski-cube` (cube order two): "At a good
center the forward domain contains the forcing events of `y_0` and `z`, which have conditional
probability at least `ρ`. Hence
`𝒜(c) ≤ ∫_z ∫_y γ^{#forced} ≤ (1 - (1-γ) ρ²)^{n}`, with `γ = exp(-2‖a_* θ_0‖²)`."

* `costkA1`: `𝒜(c) = ∫_z |∫_y B_c(y) 𝒞 B_c(y+z)|`;
* `costk_core_point`: the bound at a good offset.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset MeasureTheory

variable {a : ℕ → ℕ} {A : ℕ}

/-- The cube norm of order two for offsets indexed by `ι`. -/
def costkA1 {ι : Type*} [Fintype ι] (a : ℕ → ℕ) (h : ℕ) (θ c : ι → ℝ) : ℝ :=
  ∫ z in Set.Ico (0 : ℝ) 1, ‖∫ y in Set.Ico (0 : ℝ) 1, costkG a h θ c z y‖

lemma costk_q_pow_le (hb : Bounded a A) (j : ℕ) : ∀ d, q a (j + d) ≤ (A + 1) ^ d * q a j
  | 0 => by simp
  | d + 1 => by
    rw [← add_assoc, pow_succ]
    calc q a (j + d + 1) ≤ (A + 1) * q a (j + d) := cost_q_succ_le hb _
      _ ≤ (A + 1) * ((A + 1) ^ d * q a j) := Nat.mul_le_mul_left _ (costk_q_pow_le hb j d)
      _ = (A + 1) ^ d * (A + 1) * q a j := by ring

/-- The conditional probability bound `ρ = 1 / (4 (A+1)^{2B+1})` of a forcing block. -/
def costkRho (A B : ℕ) : ℝ := 1 / (4 * ((A : ℝ) + 1) ^ (2 * B + 1))

lemma costk_rho_pos (A B : ℕ) : 0 < costkRho A B := by unfold costkRho; positivity

lemma costk_rho_le (hb : Bounded a A) {k B : ℕ} (hk : B + 1 ≤ k) :
    costkRho A B ≤ q a (k - B - 1) / (4 * q a (k + B)) := by
  have h := costk_q_pow_le hb (k - B - 1) (2 * B + 1)
  rw [show k - B - 1 + (2 * B + 1) = k + B by omega] at h
  have h' : (q a (k + B) : ℝ) ≤ ((A : ℝ) + 1) ^ (2 * B + 1) * q a (k - B - 1) := by
    exact_mod_cast h
  have h1 := cost_q_pos_real hb (k - B - 1)
  have h2 := cost_q_pos_real hb (k + B)
  unfold costkRho
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

open Classical in
lemma costk_card_measurable {T : Finset ℕ} {S : ℕ → Set ℝ} (hS : ∀ k, MeasurableSet (S k))
    (γ : ℝ) : Measurable fun y : ℝ => γ ^ (T.filter fun k => y ∈ S k).card := by
  have : (fun y : ℝ => (T.filter fun k => y ∈ S k).card) =
      fun y => ∑ k ∈ T, if y ∈ S k then 1 else 0 := by
    funext y; rw [card_filter]
  have hm : Measurable fun y : ℝ => (T.filter fun k => y ∈ S k).card := by
    rw [this]
    exact Finset.measurable_sum _ fun k _ => Measurable.ite (hS k) measurable_const measurable_const
  exact measurable_from_top.comp hm

open Classical in
lemma costk_card_integrable {T : Finset ℕ} {S : ℕ → Set ℝ} (hS : ∀ k, MeasurableSet (S k))
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    IntegrableOn (fun y : ℝ => γ ^ (T.filter fun k => y ∈ S k).card) (Set.Ico (0 : ℝ) 1) := by
  refine Measure.integrableOn_of_bounded (M := 1)
    (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
    (costk_card_measurable hS γ).aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hγ0 _)]
  exact pow_le_one₀ hγ0 hγ1

open Classical in
/-- Paper: c:ostrowski-cube. The bound for a good offset: if `c_{i₀} = 0` and every external
point `c_i + α m_k` is regular at the centers `k ∈ T_g`, then
`𝒜(c) ≤ (1 - (1-γ) ρ²)^{#T_g}`. -/
theorem costk_core_point {ι : Type*} [Fintype ι] [DecidableEq ι] (hb : Bounded a A)
    {h s U D B : ℕ} (hU : 3 ≤ U) (hUB : U ≤ B) (hD1 : 1 ≤ D) (hD : D % 2 = 1)
    (hDB : D + 1 ≤ B) (hB : 10 ≤ B) (hs1 : 1 ≤ s) (Tg : Finset ℕ)
    (hT : ∀ k ∈ Tg, a (k + 1) = s ∧ B + 2 ≤ k ∧ k + B < h)
    (hsep : ∀ k ∈ Tg, ∀ k' ∈ Tg, k < k' → k + 2 * B + 1 ≤ k') (i₀ : ι) (θ c : ι → ℝ)
    (hc0 : c i₀ = 0)
    (hgood : ∀ k ∈ Tg, ∀ i, i ≠ i₀ → costkReg a k U (q a (k - D) + 2 * q a (k - B))
      (2 / q a (k + B)) (c i + alpha a * costkM a k D s)) :
    costkA1 a h θ c ≤ (1 - (1 - Real.exp (-2 * distZ (s * θ i₀) ^ 2)) * costkRho A B ^ 2) ^
      Tg.card := by
  set γ := Real.exp (-2 * distZ (s * θ i₀) ^ 2)
  set ρ := costkRho A B
  have hγ0 : 0 ≤ γ := (Real.exp_pos _).le
  have hγ1 : γ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (distZ (s * θ i₀))])
  have hρ0 : 0 ≤ ρ := (costk_rho_pos A B).le
  have hρ1 : ρ ≤ 1 := by
    unfold ρ costkRho
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ ((A : ℝ) + 1) ^ (2 * B + 1) := one_le_pow₀ (by linarith [(Nat.cast_nonneg A : (0:ℝ) ≤ A)])
    linarith
  set Fy : ℕ → Set ℝ := fun k => {y | costkBlk a (k - B - 1) (k + B) (costkWy a k D s) y}
  set Fz : ℕ → Set ℝ := fun k => {z | costkBlk a (k - B - 1) (k + B) (costkSingle (k - D) 1) z}
  have hFy : ∀ k, MeasurableSet (Fy k) := fun k => costk_blk_measurable hb _ _ _
  have hFz : ∀ k, MeasurableSet (Fz k) := fun k => costk_blk_measurable hb _ _ _
  -- the centers as a `Fin`-family
  set N := Tg.card
  let κ : Fin N → ℕ := fun v => (Tg.equivFin.symm v : ℕ)
  have hκT : ∀ v, κ v ∈ Tg := fun v => (Tg.equivFin.symm v).2
  have hκinj : ∀ v w, κ v = κ w → v = w := fun v w hvw =>
    Tg.equivFin.symm.injective (Subtype.ext hvw)
  -- step 1: the orbit bound, then the forcing events
  have hstep1 : ∀ z, ‖∫ y in Set.Ico (0 : ℝ) 1, costkG a h θ c z y‖ ≤
      ∫ y in Set.Ico (0 : ℝ) 1, γ ^ ((Tg.filter fun k => z ∈ Fz k).filter
        fun k => y ∈ Fy k).card := by
    intro z
    have hin := costk_inner_bound (ι := ι) (h := h) hb κ hU hs1
      (fun v => ⟨by have := (hT _ (hκT v)).2.1; omega, by have := (hT _ (hκT v)).2.2; omega,
        (hT _ (hκT v)).1⟩)
      (fun v w hvw => by
        have hne : κ v ≠ κ w := fun he => hvw (hκinj v w he)
        rcases lt_or_gt_of_ne hne with hl | hl
        · left; have := hsep _ (hκT v) _ (hκT w) hl; omega
        · right; have := hsep _ (hκT w) _ (hκT v) hl; omega) i₀ θ c z
    refine hin.trans (integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun y => pow_nonneg hγ0 _)
      (costk_card_integrable hFy hγ0 hγ1) (Filter.Eventually.of_forall fun y => ?_))
    refine pow_le_pow_of_le_one hγ0 hγ1 ?_
    -- forced centers give forward domains
    have hcard : ((Tg.filter fun k => z ∈ Fz k).filter fun k => y ∈ Fy k).card =
        (univ.filter fun v : Fin N => z ∈ Fz (κ v) ∧ y ∈ Fy (κ v)).card := by
      symm
      refine card_bij (fun v _ => κ v) (fun v hv => ?_) (fun v _ w _ he => hκinj v w he) ?_
      · simp only [mem_filter, mem_univ, true_and] at hv ⊢
        exact ⟨⟨hκT v, hv.1⟩, hv.2⟩
      · intro k hk
        simp only [mem_filter] at hk
        refine ⟨Tg.equivFin ⟨k, hk.1.1⟩, ?_, ?_⟩
        · simp only [mem_filter, mem_univ, true_and, κ, Equiv.symm_apply_apply]
          exact ⟨hk.1.2, hk.2⟩
        · simp [κ]
    rw [hcard]
    refine card_le_card fun v hv => ?_
    simp only [mem_filter, mem_univ, true_and] at hv ⊢
    left
    obtain ⟨hs, hBk, hkh⟩ := hT _ (hκT v)
    exact costk_force_fw hb (show 1 ≤ U by omega) (by omega) hD1 hD hDB hB hBk hs hs1 hc0 hv.2 hv.1
      (hgood _ (hκT v))
  -- step 2: the one-dimensional bound in `y`, then in `z`
  have hlo : ∀ k ∈ Tg, ∀ k' ∈ Tg, k < k' → k + B ≤ k' - B - 1 := fun k hk k' hk' hl => by
    have := hsep k hk k' hk' hl; omega
  have hstep2 : ∀ z, ∫ y in Set.Ico (0 : ℝ) 1, γ ^ ((Tg.filter fun k => z ∈ Fz k).filter
      fun k => y ∈ Fy k).card ≤ (1 - (1 - γ) * ρ) ^ (Tg.filter fun k => z ∈ Fz k).card := by
    intro z
    refine costk_oneD hb (fun k => k - B - 1) (fun k => k + B) (fun k => costkWy a k D s) hρ0 hγ0
      hγ1 _ (fun k hk => ?_) (fun k hk k' hk' hl => hlo k (mem_filter.mp hk).1 k'
        (mem_filter.mp hk').1 hl)
    obtain ⟨hs, hBk, _⟩ := hT k (mem_filter.mp hk).1
    exact ⟨costk_wy_blk hb hs hs1 hD1 hDB hBk, costk_rho_le hb (by omega)⟩
  set γ' := 1 - (1 - γ) * ρ
  have hγ'0 : 0 ≤ γ' := by unfold γ'; nlinarith
  have hγ'1 : γ' ≤ 1 := by unfold γ'; nlinarith
  have hstep3 : ∫ z in Set.Ico (0 : ℝ) 1, γ' ^ (Tg.filter fun k => z ∈ Fz k).card ≤
      (1 - (1 - γ') * ρ) ^ Tg.card :=
    costk_oneD hb (fun k => k - B - 1) (fun k => k + B) (fun k => costkSingle (k - D) 1) hρ0
      hγ'0 hγ'1 Tg (fun k hk => ⟨costk_wz_blk hb hDB (hT k hk).2.1,
        costk_rho_le hb (by have := (hT k hk).2.1; omega)⟩) hlo
  have e : 1 - (1 - γ') * ρ = 1 - (1 - γ) * ρ ^ 2 := by unfold γ'; ring
  rw [← e]
  refine le_trans ?_ hstep3
  unfold costkA1
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => norm_nonneg _)
    (costk_card_integrable hFz hγ'0 hγ'1)
    (Filter.Eventually.of_forall fun z => (hstep1 z).trans (hstep2 z))

end GelfondSarnak.PisotNumeration.COst
