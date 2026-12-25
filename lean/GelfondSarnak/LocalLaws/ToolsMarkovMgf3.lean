import GelfondSarnak.LocalLaws.ToolsMarkovMgf2

/-!
# Lemma `a:markov-moments`, (a:markov-mgf) assembled

Paper, Lemma `a:markov-moments`, (a:markov-mgf): with
`F(z) = log λ(z)` and `c_ν(z) = ν Π(z) 1`,
`|F(z) − vz²/2| ≤ K|z|³`, `|c_ν(z) − 1| ≤ K|z|` and
`|E_ν exp(zZ_n) − c_ν(z)exp(nF(z))| ≤ K|z|ρ^n` for `|z| ≤ δ`, uniformly in `ν` and `n`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Matrix Filter Topology
open scoped BigOperators

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

namespace MarkovGraph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : MarkovGraph V E)
variable (g : E → ℝ) (μ : ℝ)

set_option maxHeartbeats 4000000 in
/-- Paper: Lemma `a:markov-moments`, (a:markov-mgf). -/
theorem markov_mgf [Nonempty V] (hprim : G.Primitive) {π h : V → ℝ} {v : ℝ}
    (hd : G.IsPoissonData g π h μ v) :
    ∃ ρ δ K : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 ≤ K ∧ ∃ F : ℂ → ℂ,
      (∀ z : ℂ, ‖z‖ ≤ δ → ‖F z - (v : ℂ) * z ^ 2 / 2‖ ≤ K * ‖z‖ ^ 3) ∧
      ∀ ν : V → ℝ, (∀ i, 0 ≤ ν i) → ∑ i, ν i = 1 →
        ∃ cν : ℂ → ℂ, (∀ z : ℂ, ‖z‖ ≤ δ → ‖cν z - 1‖ ≤ K * ‖z‖) ∧
          ∀ (n : ℕ) (z : ℂ), ‖z‖ ≤ δ →
            ‖G.pathExpectC ν n (fun w => Complex.exp (z * (markovCentredSum g μ w : ℂ))) -
                cν z * Complex.exp ((n : ℂ) * F z)‖ ≤ K * ‖z‖ * ρ ^ n := by
  have hd' := hd
  obtain ⟨hπ0, hπ1, hπP, -, -, -, -⟩ := hd'
  obtain ⟨S, C₀, ρ₀, hρ₀0, hρ₀1, hS1, hS2, hgap⟩ := G.exists_fundamental_inverse hprim hd
  set D : ℝ := rewardBound g μ with hDdef
  have hD : 1 ≤ D := one_le_rewardBound g μ
  set Ez : ℂ → Matrix V V ℂ := fun z => G.twistMat g μ z - G.matC with hEz
  obtain ⟨δ₁, hδ₁, K₁, hK₁, ρ, hρ0, hρ1, u, Pr, hmain⟩ :=
    spectral_expansion G.matC S (cvec π) G.matC_mulVec_one (G.cvec_vecMul_matC π hπP)
      (cvec_dot_one π hπ1) hS1 hS2 hρ₀0 hρ₀1 hgap Ez (δ₀ := 1 / D) (c₁ := 2 * D)
      (by positivity) (by positivity) fun z hz => G.twist_sub_le g μ hz
  obtain ⟨K₃, hK₃, hexp⟩ := G.lambda_expansion g μ hd S hS1 hK₁
  set kL : ℝ := |v| / 2 + K₃ with hkL
  have hkL0 : 0 ≤ kL := by positivity
  set δ : ℝ := min δ₁ (min (1 / D) (min 1 (1 / (2 * (kL + 1))))) with hδdef
  have hδpos : 0 < δ := by
    simp only [hδdef, lt_min_iff]; exact ⟨hδ₁, by positivity, one_pos, by positivity⟩
  have hδ1 : δ ≤ δ₁ := min_le_left _ _
  have hδ2 : δ ≤ 1 / D := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ4 : δ ≤ 1 / (2 * (kL + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set lamf : ℂ → ℂ := fun z => 1 + cvec π ⬝ᵥ (Ez z *ᵥ (1 + u z)) with hlamf
  set F : ℂ → ℂ := fun z => Complex.log (lamf z) with hF
  set K : ℝ := K₁ + K₃ + kL ^ 2 with hKdef
  have hK0 : 0 ≤ K := by positivity
  refine ⟨ρ, δ, K, hρ0, hρ1, hδpos, hδ3, hK0, F, ?_, ?_⟩
  · intro z hz
    set t := ‖z‖ with ht
    have ht0 : 0 ≤ t := norm_nonneg _
    have ht1 : t ≤ 1 := hz.trans hδ3
    obtain ⟨-, hu2, -, -⟩ := hmain z (hz.trans hδ1)
    have hl := hexp z (hz.trans hδ2) ht1 (u z) hu2
    have hl1 : ‖lamf z - 1‖ ≤ kL * t ^ 2 := by
      have hv2 : ‖(v : ℂ) * z ^ 2 / 2‖ = |v| / 2 * t ^ 2 := by
        rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_two]
        ring
      have ht3 : t ^ 3 ≤ t ^ 2 := pow_le_pow_of_le_one ht0 ht1 (by norm_num)
      calc ‖lamf z - 1‖ = ‖(lamf z - 1 - (v : ℂ) * z ^ 2 / 2) + (v : ℂ) * z ^ 2 / 2‖ := by
            rw [sub_add_cancel]
        _ ≤ K₃ * t ^ 3 + |v| / 2 * t ^ 2 := by
            rw [← hv2]; exact norm_add_le_of_le hl le_rfl
        _ ≤ K₃ * t ^ 2 + |v| / 2 * t ^ 2 := by gcongr
        _ = kL * t ^ 2 := by rw [hkL]; ring
    have hhalf : ‖lamf z - 1‖ ≤ 1 / 2 := by
      have h1 : kL * t ≤ 1 / 2 := by
        have h := hz.trans hδ4
        rw [le_div_iff₀ (by positivity)] at h; nlinarith
      have h2 : t ^ 2 ≤ t := by nlinarith
      calc ‖lamf z - 1‖ ≤ kL * t ^ 2 := hl1
        _ ≤ kL * t := mul_le_mul_of_nonneg_left h2 hkL0
        _ ≤ 1 / 2 := h1
    have hlog : ‖F z - (lamf z - 1)‖ ≤ ‖lamf z - 1‖ ^ 2 := by
      have h := Complex.norm_log_one_add_sub_self_le (z := lamf z - 1) (by linarith)
      rw [add_sub_cancel] at h
      calc ‖F z - (lamf z - 1)‖ ≤ ‖lamf z - 1‖ ^ 2 * (1 - ‖lamf z - 1‖)⁻¹ / 2 := h
        _ ≤ ‖lamf z - 1‖ ^ 2 * 2 / 2 := by
            gcongr
            calc (1 - ‖lamf z - 1‖)⁻¹ ≤ (1 / 2)⁻¹ := by
                  apply inv_anti₀ (by norm_num); linarith
              _ = 2 := by norm_num
        _ = ‖lamf z - 1‖ ^ 2 := by ring
    have ht4 : t ^ 4 ≤ t ^ 3 := pow_le_pow_of_le_one ht0 ht1 (by norm_num)
    calc ‖F z - (v : ℂ) * z ^ 2 / 2‖ = ‖(F z - (lamf z - 1)) + (lamf z - 1 - (v : ℂ) * z ^ 2 / 2)‖ := by
          ring_nf
      _ ≤ ‖lamf z - 1‖ ^ 2 + K₃ * t ^ 3 := norm_add_le_of_le hlog hl
      _ ≤ (kL * t ^ 2) ^ 2 + K₃ * t ^ 3 := by gcongr
      _ = kL ^ 2 * t ^ 4 + K₃ * t ^ 3 := by ring
      _ ≤ kL ^ 2 * t ^ 3 + K₃ * t ^ 3 := by gcongr
      _ ≤ K * t ^ 3 := by rw [hKdef]; nlinarith [pow_nonneg ht0 3]
  · intro ν hν0 hν1
    have hνm : ∑ i, ‖cvec ν i‖ ≤ 1 := by
      simp only [cvec, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hν0 _)]
      rw [hν1]
    have hνd : cvec ν ⬝ᵥ 1 = 1 := cvec_dot_one ν hν1
    refine ⟨fun z => cvec ν ⬝ᵥ (Pr z *ᵥ 1), fun z hz => ?_, fun n z hz => ?_⟩
    · obtain ⟨-, -, -, hν⟩ := hmain z (hz.trans hδ1)
      exact (hν (cvec ν) hνm hνd).1.trans
        (mul_le_mul_of_nonneg_right (by rw [hKdef]; nlinarith) (norm_nonneg _))
    · obtain ⟨-, -, hlam0, hν⟩ := hmain z (hz.trans hδ1)
      have hn := (hν (cvec ν) hνm hνd).2 n
      have hpe : G.pathExpectC ν n (fun w => Complex.exp (z * (markovCentredSum g μ w : ℂ))) =
          cvec ν ⬝ᵥ ((G.matC + Ez z) ^ n *ᵥ 1) := by
        rw [G.pathExpectC_exp g μ z n ν]
        simp only [hEz, add_sub_cancel]
        rfl
      have hexpn : Complex.exp ((n : ℂ) * F z) = lamf z ^ n := by
        rw [Complex.exp_nat_mul, hF]
        simp only
        rw [Complex.exp_log hlam0]
      rw [hpe, hexpn]
      calc _ ≤ K₁ * ‖z‖ * ρ ^ n := hn
        _ ≤ K * ‖z‖ * ρ ^ n := by
            apply mul_le_mul_of_nonneg_right _ (pow_nonneg hρ0.le _)
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
            rw [hKdef]; nlinarith

end MarkovGraph

end GelfondSarnak.LocalLaws
