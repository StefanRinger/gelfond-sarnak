import GelfondSarnak.PisotNumeration.COstLBound
import GelfondSarnak.PisotNumeration.COstKRed

/-!
# Ostrowski local estimate: the lower elimination

Paper, c:ostrowski-local (proof, last paragraph): "Hölder over the data, the data-law form of
c:ostrowski-lower-bound, and c:ostrowski-cube give for some `c₂ > 0`
`𝓛^{2^J} ≪ σ + σ^{-2J} Q^{-c₂‖d_α θ_g‖²}`. Choose `σ = max(Q^{-1/10}, Q^{-c₂‖d_α θ_g‖²/(2J+1)})`."

`costl_lowerElim : COstLowerElimStatement` (with `ε₀ = 1`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset MeasureTheory GelfondSarnak

/-- An enumeration of the copies of the distinguished group starting with `κ₀`. -/
lemma costl_enum {ng : ℕ} {g₀ : Fin ng} {Cp : Type} [Fintype Cp] [DecidableEq Cp]
    {grp : Cp → Fin ng} {κ₀ : Cp} (hκ₀ : grp κ₀ = g₀) :
    ∃ (r : ℕ) (hr : 1 ≤ r) (e : Fin r → Cp), Function.Injective e ∧ (∀ j, grp (e j) = g₀) ∧
      (∀ κ, grp κ = g₀ → ∃ j, e j = κ) ∧ e ⟨0, hr⟩ = κ₀ := by
  classical
  set G := {κ // grp κ = g₀}
  have hr : 1 ≤ Fintype.card G := Fintype.card_pos_iff.2 ⟨⟨κ₀, hκ₀⟩⟩
  set eq0 := Fintype.equivFin G
  set eq1 := eq0.trans (Equiv.swap (eq0 ⟨κ₀, hκ₀⟩) ⟨0, hr⟩)
  refine ⟨Fintype.card G, hr, fun j => (eq1.symm j).1, fun j j' h => ?_, fun j => (eq1.symm j).2,
    fun κ h => ⟨eq1 ⟨κ, h⟩, by simp⟩, ?_⟩
  · exact eq1.symm.injective (Subtype.ext h)
  · show (eq1.symm ⟨0, hr⟩).1 = κ₀
    simp [eq1, Equiv.symm_trans_apply, Equiv.swap_apply_right]

/-- The offset measure `μ = ∑_ω mass(ω) δ_{c(ω)}`. -/
lemma costl_offset_apply {Ω : Type} [Fintype Ω] {r : ℕ} (mass : Ω → ℝ) (c : Ω → Fin r → ℝ)
    (S : Set (Fin r → ℝ)) :
    (∑ ω, ENNReal.ofReal (mass ω) • Measure.dirac (c ω)) S =
      ∑ ω, ENNReal.ofReal (mass ω) * S.indicator 1 (c ω) := by
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  refine sum_congr rfl fun ω _ => ?_
  rw [Measure.smul_apply, Measure.dirac_apply, smul_eq_mul]

lemma costl_offset_real {Ω : Type} [Fintype Ω] {r : ℕ} {mass : Ω → ℝ} (hm : ∀ ω, 0 ≤ mass ω)
    (c : Ω → Fin r → ℝ) (S : Set (Fin r → ℝ)) [DecidablePred (· ∈ S)] :
    (∑ ω, ENNReal.ofReal (mass ω) • Measure.dirac (c ω)) S =
      ENNReal.ofReal (∑ ω, mass ω * (if c ω ∈ S then 1 else 0)) := by
  rw [costl_offset_apply, ENNReal.ofReal_sum_of_nonneg fun ω _ => by
    split_ifs <;> simp [hm ω]]
  refine sum_congr rfl fun ω _ => ?_
  by_cases h : c ω ∈ S
  · rw [Set.indicator_of_mem h, if_pos h]; simp
  · rw [Set.indicator_of_notMem h, if_neg h]; simp

lemma costl_offset_integral {Ω : Type} [Fintype Ω] {r : ℕ} {mass : Ω → ℝ}
    (hm : ∀ ω, 0 ≤ mass ω) (c : Ω → Fin r → ℝ) (f : (Fin r → ℝ) → ℝ) :
    ∫ x, f x ∂(∑ ω, ENNReal.ofReal (mass ω) • Measure.dirac (c ω)) =
      ∑ ω, mass ω * f (c ω) := by
  rw [integral_finsetSum_measure fun ω _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine sum_congr rfl fun ω _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hm ω), smul_eq_mul]

/-- The offset law of the data (c:ostrowski-cube). -/
lemma costl_elim_law {Ω : Type} [Fintype Ω] {r : ℕ} (hr : 1 ≤ r) {mass : Ω → ℝ}
    (hm : ∀ ω, 0 ≤ mass ω) {massBound C₁ Q : ℝ} (hmb : ∑ ω, mass ω ≤ massBound)
    (c : Ω → Fin r → ℝ) (hc0 : ∀ ω, c ω ⟨0, hr⟩ = 0)
    (hoff : ∀ j : Fin r, j.val ≠ 0 → ∀ b ℓ : ℝ, 0 ≤ ℓ → ℓ ≤ 1 →
      ∑ ω, mass ω * (if Int.fract (c ω j - b) < ℓ then 1 else 0) ≤ C₁ * (ℓ + Q ^ (-3 : ℝ))) :
    CubeOffsetLaw r Q (max massBound 0) C₁
      (∑ ω, ENNReal.ofReal (mass ω) • Measure.dirac (c ω)) := by
  classical
  have huniv : (∑ ω, ENNReal.ofReal (mass ω) • Measure.dirac (c ω)) Set.univ =
      ENNReal.ofReal (∑ ω, mass ω) := by
    rw [costl_offset_real hm]; simp
  refine ⟨⟨by rw [huniv]; exact ENNReal.ofReal_lt_top⟩, ?_, ?_, ?_⟩
  · rw [huniv]; exact ENNReal.ofReal_le_ofReal (le_trans hmb (le_max_left _ _))
  · rw [ae_iff, costl_offset_real hm, ENNReal.ofReal_eq_zero]
    refine le_of_eq (sum_eq_zero fun ω _ => ?_)
    rw [if_neg, mul_zero]
    simp only [Set.mem_ofPred_eq, not_forall]
    push Not
    intro j hj
    have : j = ⟨0, hr⟩ := Fin.ext hj
    rw [this, hc0]
  · intro j hj b ℓ h0 h1
    have e : {x : Fin r → ℝ | Int.fract (x j - b) < ℓ} = {x | Int.fract (x j - b) < ℓ} := rfl
    rw [costl_offset_real hm]
    exact ENNReal.ofReal_le_ofReal (hoff j hj b ℓ h0 h1)

section

variable {Q κc δ : ℝ} {J : ℕ}

lemma costl_elim_sigma (hQ1 : 1 ≤ Q) (hκc : 0 < κc) :
    Q ^ (-(1 / 10) : ℝ) ≤ Q ^ (-(min (1 / 10) (κc * δ ^ 2 / (2 * J + 1)))) ∧
      Q ^ (-(min (1 / 10) (κc * δ ^ 2 / (2 * J + 1)))) ≤ 1 := by
  have hs0 : 0 ≤ min (1 / 10 : ℝ) (κc * δ ^ 2 / (2 * J + 1)) := le_min (by norm_num) (by positivity)
  exact ⟨Real.rpow_le_rpow_of_exponent_le hQ1
    (by linarith [min_le_left (1 / 10 : ℝ) (κc * δ ^ 2 / (2 * J + 1))]),
    Real.rpow_le_one_of_one_le_of_nonpos hQ1 (by linarith)⟩

lemma costl_elim_balance (hQ1 : 1 ≤ Q) :
    (Q ^ (-(min (1 / 10) (κc * δ ^ 2 / (2 * J + 1))))) ^ (-(2 * (J : ℤ))) * Q ^ (-(κc * δ ^ 2)) ≤
      Q ^ (-(min (1 / 10) (κc * δ ^ 2 / (2 * J + 1)))) := by
  set s := min (1 / 10 : ℝ) (κc * δ ^ 2 / (2 * J + 1))
  have hQ0 : 0 < Q := by linarith
  have e1 : (Q ^ (-s)) ^ (-(2 * (J : ℤ))) = Q ^ (2 * J * s) := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul hQ0.le]
    congr 1; push_cast; ring
  rw [e1, ← Real.rpow_add hQ0]
  refine Real.rpow_le_rpow_of_exponent_le hQ1 ?_
  have : s * (2 * J + 1) ≤ κc * δ ^ 2 := by
    have h := min_le_right (1 / 10 : ℝ) (κc * δ ^ 2 / (2 * J + 1))
    rw [le_div_iff₀ (by positivity)] at h
    exact h
  linarith

lemma costl_elim_root (hQ1 : 1 ≤ Q) (hκc : 0 < κc) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) {n : ℝ}
    (hn0 : 0 < n) :
    (Q ^ (-(min (1 / 10) (κc * δ ^ 2 / (2 * J + 1))))) ^ (1 / n) ≤
      Q ^ (-(min (2 / 5) (κc / (2 * J + 1)) / n * δ ^ 2)) := by
  set s := min (1 / 10 : ℝ) (κc * δ ^ 2 / (2 * J + 1))
  set c₂ := min (2 / 5 : ℝ) (κc / (2 * J + 1))
  have hQ0 : 0 < Q := by linarith
  rw [← Real.rpow_mul hQ0.le]
  refine Real.rpow_le_rpow_of_exponent_le hQ1 ?_
  have hd2 : δ ^ 2 ≤ 1 / 4 := by
    have := pow_le_pow_left₀ hδ0 hδ1 2
    norm_num at this ⊢; linarith
  have hd0 : 0 ≤ δ ^ 2 := sq_nonneg δ
  have hcs : c₂ * δ ^ 2 ≤ s := by
    refine le_min ?_ ?_
    · have h1 : c₂ ≤ 2 / 5 := min_le_left _ _
      have hc0 : 0 ≤ c₂ := le_min (by norm_num) (by positivity)
      calc c₂ * δ ^ 2 ≤ 2 / 5 * (1 / 4) := mul_le_mul h1 hd2 hd0 (by norm_num)
        _ ≤ 1 / 10 := by norm_num
    · have h1 : c₂ ≤ κc / (2 * J + 1) := min_le_right _ _
      calc c₂ * δ ^ 2 ≤ κc / (2 * J + 1) * δ ^ 2 := mul_le_mul_of_nonneg_right h1 hd0
        _ = κc * δ ^ 2 / (2 * J + 1) := by ring
  have e1 : -s * (1 / n) = -(s / n) := by ring
  have e2 : c₂ / n * δ ^ 2 = (c₂ * δ ^ 2) / n := by ring
  rw [e1, e2, neg_le_neg_iff]
  exact div_le_div_of_nonneg_right hcs hn0.le

end

/-- Paper, c:ostrowski-local (proof): the lower elimination. -/
theorem costl_lowerElim : COstLowerElimStatement := by
  intro a A hb hd
  refine ⟨1, one_pos, fun ε hε0 hε1 ng g₀ Cp _ _ grp κ₀ hκ₀ massBound C₁ => ?_⟩
  classical
  obtain ⟨r, hr, e, he, hg, hs, he0⟩ := costl_enum (grp := grp) hκ₀
  set J := costlJ g₀ ε with hJdef
  have hJ := costl_J_pos g₀ hε0 hε1
  obtain ⟨κc, hκc, hcube⟩ := costk_cube a A hb hd J r hr hJ
  set M := max massBound 0 with hM
  obtain ⟨Cc, hCc⟩ := hcube M C₁
  obtain ⟨Clb, N₀lb, hlb⟩ := costl_lowerBound a A hb ε hε0 hε1 ng g₀ Cp grp κ₀
  set n : ℕ := 2 ^ J with hn
  set c₂ : ℝ := min (2 / 5) (κc / (2 * J + 1)) with hc₂
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have hc₂0 : 0 < c₂ := lt_min (by norm_num) (by positivity)
  have hn0 : (0 : ℝ) < n := by positivity
  set K : ℝ := M ^ (n - 1) * max Clb 0 * (M + max Cc 0) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K ^ (1 / (n : ℝ)), c₂ / n, max N₀lb 1, by positivity, ?_⟩
  intro N hN Ω _ mass vel arg hyp F hF
  set Q := costlQ ε N with hQdef
  have hQ1 : 1 ≤ Q := Real.one_le_rpow (le_trans (le_max_right _ _) hN) hε0.le
  have hQ0 : 0 < Q := by linarith
  set δ := distZ ((dAlpha a A : ℝ) * (F κ₀).θ) with hδ
  have hδ0 : 0 ≤ δ := abs_nonneg _
  have hδ1 : δ ≤ 1 / 2 := costk_distZ_le_half _
  set s := min (1 / 10) (κc * δ ^ 2 / (2 * J + 1)) with hsdef
  have hs0 : 0 ≤ s := le_min (by norm_num) (by positivity)
  set σ := Q ^ (-s) with hσdef
  have hσ0 : 0 < σ := Real.rpow_pos_of_pos hQ0 _
  obtain ⟨hσ1, hσ2⟩ := costl_elim_sigma (δ := δ) (J := J) hQ1 hκc
  -- the offsets and the per-configuration bounds
  set θ : Fin r → ℝ := fun j => (F (e j)).θ with hθ
  set c : Ω → Fin r → ℝ := fun ω j => alpha a * (arg ω (e j) 0 - arg ω κ₀ 0) with hc
  set Y : Ω → ℝ := fun ω => ‖cupMean (costlT ε N) fun t =>
    ∏ κ, costlLowerValue a g₀ ε N (grp κ) (F κ) (arg ω κ t)‖ with hY
  set Aω : Ω → ℝ := fun ω => costcCubeA a (costcFirst a Q) θ (c ω) J with hAω
  set X : Ω → ℝ := fun ω => if 0 < mass ω then Clb * (σ + σ ^ (-(2 * (J : ℤ))) * Aω ω)
    else Y ω ^ (2 ^ J) with hX
  have hYX : ∀ ω, Y ω ^ (2 ^ J) ≤ X ω := by
    intro ω
    by_cases hm : 0 < mass ω
    · simp only [hX, if_pos hm, hAω, hθ, hc]
      have := hlb N (le_trans (le_max_left _ _) hN) (vel ω) (arg ω) (hyp.dir ω hm)
        (hyp.affine ω hm) F hF r hr e he hg hs he0 σ hσ1 hσ2
      rw [costl_h_one] at this
      exact this
    · simp only [hX, if_neg hm]; exact le_rfl
  have hshell := clow_shell mass hyp.mass_nonneg Y X (fun ω => norm_nonneg _) J hYX
  -- the offset law
  set μ : Measure (Fin r → ℝ) := ∑ ω, ENNReal.ofReal (mass ω) • Measure.dirac (c ω) with hμ
  have hmsum : ∑ ω, mass ω ≤ M := le_trans hyp.mass_le (le_max_left _ _)
  have hmsum0 : 0 ≤ ∑ ω, mass ω := sum_nonneg fun ω _ => hyp.mass_nonneg ω
  have hlaw : CubeOffsetLaw r Q M C₁ μ := by
    refine costl_elim_law hr hyp.mass_nonneg hyp.mass_le c
      (fun ω => by simp only [hc, he0, sub_self, mul_zero]) fun j hj b ℓ h0 h1 => ?_
    have hne : e j ≠ κ₀ := by
      intro h
      rw [← he0] at h
      exact hj (congrArg Fin.val (he h))
    exact hyp.offset (e j) (hg j) hne b ℓ h0 h1
  have hint : ∫ x, costcCubeA a (costcFirst a Q) θ x J ∂μ = ∑ ω, mass ω * Aω ω :=
    costl_offset_integral hyp.mass_nonneg c _
  have hcubeb := hCc Q hQ1 θ μ hlaw
  rw [hint] at hcubeb
  have hθ0 : θ ⟨0, hr⟩ = (F κ₀).θ := by simp only [hθ, he0]
  rw [hθ0] at hcubeb
  -- the numerics
  have hAω0 : ∀ ω, 0 ≤ Aω ω := fun ω => costl_cubeA_nonneg _ _ _ _
  have hzp : 0 ≤ σ ^ (-(2 * (J : ℤ))) := zpow_nonneg hσ0.le _
  have hσJ : σ ^ (-(2 * (J : ℤ))) * Q ^ (-(κc * δ ^ 2)) ≤ σ := costl_elim_balance hQ1
  have hXsum : ∑ ω, mass ω * X ω ≤ max Clb 0 * (M + max Cc 0) * σ := by
    have h1 : ∀ ω, mass ω * X ω ≤ mass ω * (max Clb 0 * (σ + σ ^ (-(2 * (J : ℤ))) * Aω ω)) := by
      intro ω
      by_cases hm : 0 < mass ω
      · simp only [hX, if_pos hm]
        refine mul_le_mul_of_nonneg_left ?_ hm.le
        exact mul_le_mul_of_nonneg_right (le_max_left _ _)
          (add_nonneg hσ0.le (mul_nonneg hzp (hAω0 ω)))
      · have : mass ω = 0 := le_antisymm (not_lt.1 hm) (hyp.mass_nonneg ω)
        simp [this]
    have h2 : ∑ ω, mass ω * (max Clb 0 * (σ + σ ^ (-(2 * (J : ℤ))) * Aω ω)) =
        max Clb 0 * (σ * ∑ ω, mass ω + σ ^ (-(2 * (J : ℤ))) * ∑ ω, mass ω * Aω ω) := by
      have : max Clb 0 * (σ * ∑ ω, mass ω + σ ^ (-(2 * (J : ℤ))) * ∑ ω, mass ω * Aω ω) =
          ∑ ω, (max Clb 0 * σ * mass ω + max Clb 0 * σ ^ (-(2 * (J : ℤ))) * (mass ω * Aω ω)) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]; ring
      rw [this]
      exact sum_congr rfl fun ω _ => by ring
    have h3 : σ ^ (-(2 * (J : ℤ))) * ∑ ω, mass ω * Aω ω ≤ max Cc 0 * σ := by
      have h4 : ∑ ω, mass ω * Aω ω ≤ max Cc 0 * Q ^ (-(κc * δ ^ 2)) :=
        hcubeb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      calc σ ^ (-(2 * (J : ℤ))) * ∑ ω, mass ω * Aω ω ≤
          σ ^ (-(2 * (J : ℤ))) * (max Cc 0 * Q ^ (-(κc * δ ^ 2))) :=
            mul_le_mul_of_nonneg_left h4 hzp
        _ = max Cc 0 * (σ ^ (-(2 * (J : ℤ))) * Q ^ (-(κc * δ ^ 2))) := by ring
        _ ≤ max Cc 0 * σ := mul_le_mul_of_nonneg_left hσJ (le_max_right _ _)
    have h5 : σ * ∑ ω, mass ω ≤ σ * M := mul_le_mul_of_nonneg_left hmsum hσ0.le
    calc ∑ ω, mass ω * X ω ≤ ∑ ω, mass ω * (max Clb 0 * (σ + σ ^ (-(2 * (J : ℤ))) * Aω ω)) :=
          sum_le_sum fun ω _ => h1 ω
      _ = _ := h2
      _ ≤ max Clb 0 * (σ * M + max Cc 0 * σ) := by
          refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
          linarith
      _ = max Clb 0 * (M + max Cc 0) * σ := by ring
  have hinner : (∑ ω, mass ω) ^ (2 ^ J - 1) * ∑ ω, mass ω * X ω ≤ K * σ := by
    have hpow : (∑ ω, mass ω) ^ (2 ^ J - 1) ≤ M ^ (n - 1) :=
      pow_le_pow_left₀ hmsum0 hmsum _
    have hXs0 : 0 ≤ ∑ ω, mass ω * X ω := sum_nonneg fun ω _ =>
      mul_nonneg (hyp.mass_nonneg ω) (le_trans (pow_nonneg (norm_nonneg _) _) (hYX ω))
    calc (∑ ω, mass ω) ^ (2 ^ J - 1) * ∑ ω, mass ω * X ω ≤
        M ^ (n - 1) * (max Clb 0 * (M + max Cc 0) * σ) :=
          mul_le_mul hpow hXsum hXs0 (by positivity)
      _ = K * σ := by rw [hK]; ring
  have hinner0 : 0 ≤ (∑ ω, mass ω) ^ (2 ^ J - 1) * ∑ ω, mass ω * X ω := by
    refine mul_nonneg (pow_nonneg hmsum0 _) (sum_nonneg fun ω _ => ?_)
    exact mul_nonneg (hyp.mass_nonneg ω) (le_trans (pow_nonneg (norm_nonneg _) _) (hYX ω))
  show ∑ ω, mass ω * Y ω ≤ _
  refine hshell.trans ?_
  have hn' : ((2 ^ J : ℕ) : ℝ) = n := by rw [hn]
  rw [hn']
  calc ((∑ ω, mass ω) ^ (2 ^ J - 1) * ∑ ω, mass ω * X ω) ^ (1 / (n : ℝ)) ≤
      (K * σ) ^ (1 / (n : ℝ)) := Real.rpow_le_rpow hinner0 hinner (by positivity)
    _ = K ^ (1 / (n : ℝ)) * σ ^ (1 / (n : ℝ)) := Real.mul_rpow hK0 hσ0.le
    _ ≤ K ^ (1 / (n : ℝ)) * Q ^ (-(c₂ / n * δ ^ 2)) :=
        mul_le_mul_of_nonneg_left (costl_elim_root hQ1 hκc hδ0 hδ1 hn0) (by positivity)

end GelfondSarnak.PisotNumeration.COst
