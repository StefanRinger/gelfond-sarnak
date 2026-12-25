import GelfondSarnak.LocalLaws.BlockRetLBound
import GelfondSarnak.PisotNumeration.COstLElim

/-!
# Retained first-window functions: the lower elimination

Paper, c:ostrowski-local (proof, last paragraph), with the retained factor kept as a bounded
function of the first window and the final cube as a hypothesis (Section `cllt:block-transfer`:
"The lower selection and last active draw in that theorem, with Lemma `cllt:blockcube` at the
final step, give a local bound"): Hölder over the data, c:ostrowski-lower-bound
(`brl_lowerBound`) and the integrated retained cube bound
`∫ 𝒜(c) dμ ≤ K Q^{-κ Θ}` (`BrlRetCube`, in place of c:ostrowski-cube and c:ostrowski-density)
give `𝓛^{2^J} ≪ σ + σ^{-2J} Q^{-κΘ}`; choose `σ = Q^{-min(1/10, κΘ/(2J+1))}`.

For `0 ≤ Θ ≤ Θ₀` the result is `O(Q^{-c₁ Θ})` (`brl_lowerElim`).

Adapted from `PisotNumeration/COstLElim.lean` (`costl_lowerElim`); the frequency `‖d_α θ‖ ≤ 1/2` of the
template is replaced by the parameter `Θ ∈ [0, Θ₀]`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst

/-- The integrated absolute lower mean `∑_ω mass(ω) |𝔼_{t ∈ [T]} ∏_κ F_κ(v_κ(t))|` for
retained first-window functions (as `costlLowerMean`). -/
def brlLowerMean (a : ℕ → ℕ) {ng : ℕ} (g₀ : Fin ng) (ε N : ℝ) {Cp : Type} [Fintype Cp]
    (grp : Cp → Fin ng) (F : Cp → COstRFactors) {Ω : Type} [Fintype Ω] (mass : Ω → ℝ)
    (arg : Ω → Cp → ℤ → ℝ) : ℝ :=
  ∑ ω, mass ω * ‖cupMean (costlT ε N) fun t =>
    ∏ κ, costrLowerValue a g₀ ε N (grp κ) (F κ) (arg ω κ t)‖

/-- The final cube as a hypothesis: for every enumeration `e` of the copies of the distinguished
group starting with `κ₀` and every offset law of mass `≤ M` with arc constant `C₁`, the integrated
retained cube of the streams `ret_{e j}` in dimension `J = J(ε)` is at most `K Q^{-κ Θ}`. -/
def BrlRetCube (a : ℕ → ℕ) {ng : ℕ} (g₀ : Fin ng) (ε N : ℝ) {Cp : Type} (grp : Cp → Fin ng)
    (κ₀ : Cp) (F : Cp → COstRFactors) (M C₁ K κ Θ : ℝ) : Prop :=
  ∀ (r : ℕ) (hr : 1 ≤ r) (e : Fin r → Cp), Function.Injective e → (∀ j, grp (e j) = g₀) →
    (∀ κ', grp κ' = g₀ → ∃ j, e j = κ') → e ⟨0, hr⟩ = κ₀ →
    ∀ μ : Measure (Fin r → ℝ), CubeOffsetLaw r (costlQ ε N) M C₁ μ →
      ∫ c, brlCubeA a (costlh a ε N 1) (fun j => (F (e j)).ret) c (costlJ g₀ ε) ∂μ ≤
        K * costlQ ε N ^ (-(κ * Θ))

lemma brl_elim_root {Q κc Θ Θ₀ : ℝ} {J : ℕ} (hQ1 : 1 ≤ Q) (hκc : 0 < κc) (hΘ0 : 0 ≤ Θ)
    (hΘ : Θ ≤ Θ₀) (hΘ₀ : 0 < Θ₀) {n : ℝ} (hn0 : 0 < n) :
    (Q ^ (-(min (1 / 10) (κc * Θ / (2 * J + 1))))) ^ (1 / n) ≤
      Q ^ (-(min (1 / (10 * Θ₀)) (κc / (2 * J + 1)) / n * Θ)) := by
  set s := min (1 / 10 : ℝ) (κc * Θ / (2 * J + 1))
  set c₂ := min (1 / (10 * Θ₀) : ℝ) (κc / (2 * J + 1))
  have hQ0 : 0 < Q := by linarith
  rw [← Real.rpow_mul hQ0.le]
  refine Real.rpow_le_rpow_of_exponent_le hQ1 ?_
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have hcs : c₂ * Θ ≤ s := by
    refine le_min ?_ ?_
    · have h1 : c₂ ≤ 1 / (10 * Θ₀) := min_le_left _ _
      have hc0 : 0 ≤ c₂ := le_min (by positivity) (by positivity)
      calc c₂ * Θ ≤ 1 / (10 * Θ₀) * Θ₀ := mul_le_mul h1 hΘ hΘ0 (by positivity)
        _ = 1 / 10 := by field_simp
    · have h1 : c₂ ≤ κc / (2 * J + 1) := min_le_right _ _
      calc c₂ * Θ ≤ κc / (2 * J + 1) * Θ := mul_le_mul_of_nonneg_right h1 hΘ0
        _ = κc * Θ / (2 * J + 1) := by ring
  have e1 : -s * (1 / n) = -(s / n) := by ring
  have e2 : c₂ / n * Θ = (c₂ * Θ) / n := by ring
  rw [e1, e2, neg_le_neg_iff]
  exact div_le_div_of_nonneg_right hcs hn0.le

/-- Paper, c:ostrowski-local (proof): the lower elimination with retained first-window
functions and the final cube as a hypothesis. -/
theorem brl_lowerElim (a : ℕ → ℕ) (A : ℕ) (hb : Bounded a A) (ε : ℝ) (hε0 : 0 < ε)
    (hε1 : ε < 1) (ng : ℕ) (g₀ : Fin ng) (Cp : Type) [Fintype Cp] [DecidableEq Cp]
    (grp : Cp → Fin ng) (κ₀ : Cp) (hκ₀ : grp κ₀ = g₀) (massBound C₁ κc Kc Θ₀ : ℝ)
    (hκc : 0 < κc) (hΘ₀ : 0 < Θ₀) :
    ∃ (C c₁ N₀ : ℝ), 0 < c₁ ∧ ∀ N : ℝ, N₀ ≤ N →
      ∀ (Ω : Type) [Fintype Ω] (mass : Ω → ℝ) (vel : Ω → Fin ng → ℝ) (arg : Ω → Cp → ℤ → ℝ),
        COstLLowerHyp a g₀ grp κ₀ massBound C₁ ε N mass vel arg →
        ∀ F : Cp → COstRFactors, (∀ κ, (F κ).Bounded) →
        ∀ Θ : ℝ, 0 ≤ Θ → Θ ≤ Θ₀ →
          BrlRetCube a g₀ ε N grp κ₀ F (max massBound 0) C₁ Kc κc Θ →
          brlLowerMean a g₀ ε N grp F mass arg ≤ C * costlQ ε N ^ (-(c₁ * Θ)) := by
  classical
  obtain ⟨r, hr, e, he, hg, hs, he0⟩ := costl_enum (grp := grp) hκ₀
  set J := costlJ g₀ ε with hJdef
  set M := max massBound 0 with hM
  obtain ⟨Clb, N₀lb, hlb⟩ := brl_lowerBound a A hb ε hε0 hε1 ng g₀ Cp grp κ₀
  set n : ℕ := 2 ^ J with hn
  set c₂ : ℝ := min (1 / (10 * Θ₀)) (κc / (2 * J + 1)) with hc₂
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have hc₂0 : 0 < c₂ := lt_min (by positivity) (by positivity)
  have hn0 : (0 : ℝ) < n := by positivity
  set K : ℝ := M ^ (n - 1) * max Clb 0 * (M + max Kc 0) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K ^ (1 / (n : ℝ)), c₂ / n, max N₀lb 1, by positivity, ?_⟩
  intro N hN Ω _ mass vel arg hyp F hF Θ hΘ0 hΘ hcube
  set Q := costlQ ε N with hQdef
  have hQ1 : 1 ≤ Q := Real.one_le_rpow (le_trans (le_max_right _ _) hN) hε0.le
  have hQ0 : 0 < Q := by linarith
  set δ := Real.sqrt Θ with hδ
  have hδ2 : δ ^ 2 = Θ := Real.sq_sqrt hΘ0
  set s := min (1 / 10) (κc * δ ^ 2 / (2 * J + 1)) with hsdef
  have hs0 : 0 ≤ s := le_min (by norm_num) (by positivity)
  set σ := Q ^ (-s) with hσdef
  have hσ0 : 0 < σ := Real.rpow_pos_of_pos hQ0 _
  obtain ⟨hσ1, hσ2⟩ := costl_elim_sigma (δ := δ) (J := J) hQ1 hκc
  -- the offsets and the per-configuration bounds
  set G : Fin r → List ℕ → ℂ := fun j => (F (e j)).ret with hG
  set c : Ω → Fin r → ℝ := fun ω j => alpha a * (arg ω (e j) 0 - arg ω κ₀ 0) with hc
  set Y : Ω → ℝ := fun ω => ‖cupMean (costlT ε N) fun t =>
    ∏ κ, costrLowerValue a g₀ ε N (grp κ) (F κ) (arg ω κ t)‖ with hY
  set Aω : Ω → ℝ := fun ω => brlCubeA a (costlh a ε N 1) G (c ω) J with hAω
  set X : Ω → ℝ := fun ω => if 0 < mass ω then Clb * (σ + σ ^ (-(2 * (J : ℤ))) * Aω ω)
    else Y ω ^ (2 ^ J) with hX
  have hYX : ∀ ω, Y ω ^ (2 ^ J) ≤ X ω := by
    intro ω
    by_cases hm : 0 < mass ω
    · simp only [hX, if_pos hm, hAω, hG, hc]
      exact hlb N (le_trans (le_max_left _ _) hN) (vel ω) (arg ω) (hyp.dir ω hm)
        (hyp.affine ω hm) F hF r hr e he hg hs he0 σ hσ1 hσ2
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
  have hint : ∫ x, brlCubeA a (costlh a ε N 1) G x J ∂μ = ∑ ω, mass ω * Aω ω :=
    costl_offset_integral hyp.mass_nonneg c _
  have hcubeb := hcube r hr e he hg hs he0 μ hlaw
  rw [hint] at hcubeb
  -- the numerics
  have hAω0 : ∀ ω, 0 ≤ Aω ω := fun ω => brl_cubeA_nonneg _ _ _ _
  have hzp : 0 ≤ σ ^ (-(2 * (J : ℤ))) := zpow_nonneg hσ0.le _
  have hσJ : σ ^ (-(2 * (J : ℤ))) * Q ^ (-(κc * δ ^ 2)) ≤ σ := costl_elim_balance hQ1
  rw [hδ2] at hσJ
  have hXsum : ∑ ω, mass ω * X ω ≤ max Clb 0 * (M + max Kc 0) * σ := by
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
    have h3 : σ ^ (-(2 * (J : ℤ))) * ∑ ω, mass ω * Aω ω ≤ max Kc 0 * σ := by
      have h4 : ∑ ω, mass ω * Aω ω ≤ max Kc 0 * Q ^ (-(κc * Θ)) :=
        hcubeb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      calc σ ^ (-(2 * (J : ℤ))) * ∑ ω, mass ω * Aω ω ≤
          σ ^ (-(2 * (J : ℤ))) * (max Kc 0 * Q ^ (-(κc * Θ))) :=
            mul_le_mul_of_nonneg_left h4 hzp
        _ = max Kc 0 * (σ ^ (-(2 * (J : ℤ))) * Q ^ (-(κc * Θ))) := by ring
        _ ≤ max Kc 0 * σ := mul_le_mul_of_nonneg_left hσJ (le_max_right _ _)
    have h5 : σ * ∑ ω, mass ω ≤ σ * M := mul_le_mul_of_nonneg_left hmsum hσ0.le
    calc ∑ ω, mass ω * X ω ≤ ∑ ω, mass ω * (max Clb 0 * (σ + σ ^ (-(2 * (J : ℤ))) * Aω ω)) :=
          sum_le_sum fun ω _ => h1 ω
      _ = _ := h2
      _ ≤ max Clb 0 * (σ * M + max Kc 0 * σ) := by
          refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
          linarith
      _ = max Clb 0 * (M + max Kc 0) * σ := by ring
  have hinner : (∑ ω, mass ω) ^ (2 ^ J - 1) * ∑ ω, mass ω * X ω ≤ K * σ := by
    have hpow : (∑ ω, mass ω) ^ (2 ^ J - 1) ≤ M ^ (n - 1) :=
      pow_le_pow_left₀ hmsum0 hmsum _
    have hXs0 : 0 ≤ ∑ ω, mass ω * X ω := sum_nonneg fun ω _ =>
      mul_nonneg (hyp.mass_nonneg ω) (le_trans (pow_nonneg (norm_nonneg _) _) (hYX ω))
    calc (∑ ω, mass ω) ^ (2 ^ J - 1) * ∑ ω, mass ω * X ω ≤
        M ^ (n - 1) * (max Clb 0 * (M + max Kc 0) * σ) :=
          mul_le_mul hpow hXsum hXs0 (by positivity)
      _ = K * σ := by rw [hK]; ring
  have hinner0 : 0 ≤ (∑ ω, mass ω) ^ (2 ^ J - 1) * ∑ ω, mass ω * X ω := by
    refine mul_nonneg (pow_nonneg hmsum0 _) (sum_nonneg fun ω _ => ?_)
    exact mul_nonneg (hyp.mass_nonneg ω) (le_trans (pow_nonneg (norm_nonneg _) _) (hYX ω))
  show ∑ ω, mass ω * Y ω ≤ _
  refine hshell.trans ?_
  have hn' : ((2 ^ J : ℕ) : ℝ) = n := by rw [hn]
  rw [hn']
  have hroot := brl_elim_root (J := J) hQ1 hκc hΘ0 hΘ hΘ₀ hn0
  have hσ' : σ = Q ^ (-(min (1 / 10) (κc * Θ / (2 * J + 1)))) := by
    rw [hσdef, hsdef, hδ2]
  calc ((∑ ω, mass ω) ^ (2 ^ J - 1) * ∑ ω, mass ω * X ω) ^ (1 / (n : ℝ)) ≤
      (K * σ) ^ (1 / (n : ℝ)) := Real.rpow_le_rpow hinner0 hinner (by positivity)
    _ = K ^ (1 / (n : ℝ)) * σ ^ (1 / (n : ℝ)) := Real.mul_rpow hK0 hσ0.le
    _ ≤ K ^ (1 / (n : ℝ)) * Q ^ (-(c₂ / n * Θ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [hσ']
        exact hroot

end GelfondSarnak.LocalLaws
