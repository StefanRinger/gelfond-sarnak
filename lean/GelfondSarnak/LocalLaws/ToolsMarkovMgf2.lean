import GelfondSarnak.LocalLaws.ToolsMarkovMgf

/-!
# Lemma `a:markov-moments`, (a:markov-mgf)

Paper, Lemma `a:markov-moments`, formula (a:markov-mgf):
`E exp(zZ_n) = (1 + O(|z|))exp(n(vz²/2 + O(|z|³))) + O(|z|ρ^n)` uniformly over initial
probability rows, in the form of `MarkovMomentsNonemptyStatement` (`F = log λ`).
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
/-- The second order expansion `λ(z) = 1 + vz²/2 + O(|z|³)`. -/
theorem lambda_expansion [Nonempty V] {π h : V → ℝ} {v : ℝ} (hd : G.IsPoissonData g π h μ v)
    (S : Matrix V V ℂ) (hS1 : S * (1 - G.matC + vecMulVec 1 (cvec π)) = 1) {K₁ : ℝ}
    (hK₁ : 0 ≤ K₁) :
    ∃ K₃ ≥ 0, ∀ z : ℂ, ‖z‖ ≤ 1 / rewardBound g μ → ‖z‖ ≤ 1 → ∀ u : V → ℂ,
      ‖u - S *ᵥ ((G.twistMat g μ z - G.matC) *ᵥ 1 -
        (cvec π ⬝ᵥ ((G.twistMat g μ z - G.matC) *ᵥ 1)) • 1)‖ ≤ K₁ * ‖z‖ ^ 2 →
      ‖(1 + cvec π ⬝ᵥ ((G.twistMat g μ z - G.matC) *ᵥ (1 + u))) - 1 - (v : ℂ) * z ^ 2 / 2‖ ≤
        K₃ * ‖z‖ ^ 3 := by
  have hd' := hd
  obtain ⟨hπ0, hπ1, hπP, hμ, hpois, hπh, hv⟩ := hd'
  set D : ℝ := rewardBound g μ with hDdef
  have hD : 1 ≤ D := one_le_rewardBound g μ
  set πc : V → ℂ := cvec π with hπc
  set hc : V → ℂ := cvec h with hhc
  set Λ : ℝ := ∑ i, ‖πc i‖ with hΛdef
  have hΛ : 0 ≤ Λ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set σ : ℝ := ‖S‖ with hσdef
  have hσ : 0 ≤ σ := norm_nonneg _
  set m₂ : ℝ := ∑ i, π i * ∑ e ∈ Finset.univ.filter (fun e => G.src e = i),
    G.prob e * (g e - μ) ^ 2 with hm₂
  set q : ℝ := ∑ i, π i * ∑ e ∈ Finset.univ.filter (fun e => G.src e = i),
    G.prob e * (g e - μ) * h (G.tgt e) with hq
  have hvar : m₂ + 2 * q = v := G.variance_identity g μ hd
  set A₁ := G.driftMat g μ with hA₁
  set A₂ := G.driftMat2 g μ with hA₂
  set X : Matrix V V ℂ := 1 - G.matC + vecMulVec 1 πc with hX
  -- the vector facts
  have hXh : X *ᵥ hc = A₁ *ᵥ 1 := by
    rw [hX, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, vecMulVec_mulVec',
      hπc, hhc, cvec_dot_cvec, matC_mulVec_cvec, hA₁, driftMat_mulVec_one]
    have : π ⬝ᵥ h = 0 := hπh
    rw [this]
    funext i
    simp only [cvec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Complex.ofReal_zero, zero_smul,
      Pi.zero_apply, add_zero]
    rw [← hpois i]
    push_cast
    simp [Matrix.mulVec, dotProduct]
  have hSA : S *ᵥ (A₁ *ᵥ 1) = hc := by
    rw [← hXh, Matrix.mulVec_mulVec, hS1, Matrix.one_mulVec]
  have hX1 : X *ᵥ 1 = 1 := by
    rw [hX, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, vecMulVec_mulVec',
      G.matC_mulVec_one, hπc, cvec_dot_one π hπ1, one_smul, sub_self, zero_add]
  have hS1v : S *ᵥ 1 = 1 := by
    rw [← hX1, Matrix.mulVec_mulVec, hS1, Matrix.one_mulVec, hX1]
  have hb1 : πc ⬝ᵥ (A₁ *ᵥ 1) = 0 := by
    rw [hA₁, driftMat_mulVec_one, hπc, cvec_dot_cvec]
    have : π ⬝ᵥ (fun i => G.rowMean g i - μ) = 0 := by
      simp only [dotProduct, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ1, one_mul]
      rw [hμ]; ring
    rw [this, Complex.ofReal_zero]
  have hb2 : πc ⬝ᵥ (A₂ *ᵥ 1) = (m₂ : ℂ) := by
    rw [hA₂, driftMat2_mulVec_one, hπc, cvec_dot_cvec]; rfl
  have hbq : πc ⬝ᵥ (A₁ *ᵥ hc) = (q : ℂ) := by
    rw [hA₁, hhc, driftMat_mulVec_cvec, hπc, cvec_dot_cvec]; rfl
  have hhcn : ‖hc‖ ≤ ‖h‖ := norm_cvec_le h
  set K₃ : ℝ := Λ * D ^ 3 + 2 * Λ * D * K₁ + Λ * D ^ 2 * ‖h‖ + 2 * Λ * σ * D ^ 3 +
    (|m₂| / 2 + Λ * D ^ 3) ^ 2 with hK₃
  refine ⟨K₃, by positivity, fun z hz hz1 u hu2 => ?_⟩
  set t : ℝ := ‖z‖ with ht
  have ht0 : 0 ≤ t := norm_nonneg _
  set Ez : Matrix V V ℂ := G.twistMat g μ z - G.matC with hEz
  set E₂ : Matrix V V ℂ := G.twistMat g μ z - G.matC - z • A₁ with hE₂
  set E₃ : Matrix V V ℂ := G.twistMat g μ z - G.matC - z • A₁ - (z ^ 2 / 2) • A₂ with hE₃
  have hEn : ‖Ez‖ ≤ 2 * D * t := G.twist_sub_le g μ hz
  have hE₂n : ‖E₂‖ ≤ (D * t) ^ 2 := G.twist_sub_drift_le g μ hz
  have hE₃n : ‖E₃‖ ≤ (D * t) ^ 3 := G.twist_sub_drift2_le g μ hz
  have hdecomp3 : Ez = z • A₁ + (z ^ 2 / 2) • A₂ + E₃ := by rw [hE₃, hEz]; abel
  have hdecomp2 : Ez = z • A₁ + E₂ := by rw [hE₂, hEz]; abel
  set a : ℂ := πc ⬝ᵥ (Ez *ᵥ 1) with ha
  set e3 : ℂ := πc ⬝ᵥ (E₃ *ᵥ 1) with he3
  have hEa : a = z * 0 + z ^ 2 / 2 * (m₂ : ℂ) + e3 := by
    rw [ha, hdecomp3, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
      hb1, hb2, smul_eq_mul, smul_eq_mul]
  set u₁ : V → ℂ := S *ᵥ (Ez *ᵥ 1 - a • 1) with hu₁
  have hu₁eq : u₁ = z • hc + S *ᵥ (E₂ *ᵥ 1) - a • 1 := by
    rw [hu₁, Matrix.mulVec_sub, Matrix.mulVec_smul, hS1v, hdecomp2, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, hSA]
  set y1 : ℂ := πc ⬝ᵥ (E₂ *ᵥ hc) with hy1
  set y2 : ℂ := πc ⬝ᵥ (Ez *ᵥ (S *ᵥ (E₂ *ᵥ 1))) with hy2
  have hEu₁ : πc ⬝ᵥ (Ez *ᵥ u₁) = z * (z * q + y1) + y2 - a * a := by
    have hEh : Ez *ᵥ hc = z • (A₁ *ᵥ hc) + E₂ *ᵥ hc := by
      rw [hdecomp2, Matrix.add_mulVec, Matrix.smul_mulVec]
    rw [hu₁eq, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      hEh, dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_add,
      dotProduct_smul, hbq, smul_eq_mul, smul_eq_mul, smul_eq_mul, ← ha]
  set w2 : ℂ := πc ⬝ᵥ (Ez *ᵥ (u - u₁)) with hw2
  have hlam : πc ⬝ᵥ (Ez *ᵥ (1 + u)) = a + w2 + πc ⬝ᵥ (Ez *ᵥ u₁) := by
    have : (1 : V → ℂ) + u = 1 + (u - u₁) + u₁ := by abel
    rw [this, Matrix.mulVec_add, Matrix.mulVec_add, dotProduct_add, dotProduct_add]
  have hkey : (1 + πc ⬝ᵥ (Ez *ᵥ (1 + u))) - 1 - (v : ℂ) * z ^ 2 / 2 =
      e3 + w2 + z * y1 + y2 - a * a := by
    rw [hlam, hEu₁, hEa, ← hvar]
    push_cast
    ring
  -- the bounds
  have hnormdot : ∀ x : V → ℂ, ‖πc ⬝ᵥ x‖ ≤ Λ * ‖x‖ := fun x => norm_dotProduct_le' _ _
  have h1 : ‖(1 : V → ℂ)‖ = 1 := norm_one_vec
  have he3n : ‖e3‖ ≤ Λ * D ^ 3 * t ^ 3 := by
    calc ‖e3‖ ≤ Λ * ‖E₃ *ᵥ 1‖ := hnormdot _
      _ ≤ Λ * (‖E₃‖ * ‖(1 : V → ℂ)‖) :=
          mul_le_mul_of_nonneg_left (Matrix.linfty_opNorm_mulVec _ _) hΛ
      _ ≤ Λ * ((D * t) ^ 3 * 1) := by rw [h1]; gcongr
      _ = Λ * D ^ 3 * t ^ 3 := by ring
  have hw2n : ‖w2‖ ≤ 2 * Λ * D * K₁ * t ^ 3 := by
    have hu' : ‖u - u₁‖ ≤ K₁ * t ^ 2 := by
      have : u₁ = S *ᵥ ((G.twistMat g μ z - G.matC) *ᵥ 1 -
          (cvec π ⬝ᵥ ((G.twistMat g μ z - G.matC) *ᵥ 1)) • 1) := rfl
      rw [this]; exact hu2
    calc ‖w2‖ ≤ Λ * ‖Ez *ᵥ (u - u₁)‖ := hnormdot _
      _ ≤ Λ * (‖Ez‖ * ‖u - u₁‖) :=
          mul_le_mul_of_nonneg_left (Matrix.linfty_opNorm_mulVec _ _) hΛ
      _ ≤ Λ * ((2 * D * t) * (K₁ * t ^ 2)) := by gcongr
      _ = 2 * Λ * D * K₁ * t ^ 3 := by ring
  have hy1n : ‖z * y1‖ ≤ Λ * D ^ 2 * ‖h‖ * t ^ 3 := by
    rw [norm_mul]
    calc t * ‖y1‖ ≤ t * (Λ * (‖E₂‖ * ‖hc‖)) := by
          gcongr
          exact (hnormdot _).trans (mul_le_mul_of_nonneg_left (Matrix.linfty_opNorm_mulVec _ _) hΛ)
      _ ≤ t * (Λ * ((D * t) ^ 2 * ‖h‖)) := by gcongr
      _ = Λ * D ^ 2 * ‖h‖ * t ^ 3 := by ring
  have hy2n : ‖y2‖ ≤ 2 * Λ * σ * D ^ 3 * t ^ 3 := by
    have hv1 : ‖S *ᵥ (E₂ *ᵥ 1)‖ ≤ σ * ((D * t) ^ 2) := by
      calc ‖S *ᵥ (E₂ *ᵥ 1)‖ ≤ σ * ‖E₂ *ᵥ 1‖ := Matrix.linfty_opNorm_mulVec _ _
        _ ≤ σ * (‖E₂‖ * ‖(1 : V → ℂ)‖) :=
            mul_le_mul_of_nonneg_left (Matrix.linfty_opNorm_mulVec _ _) hσ
        _ ≤ σ * ((D * t) ^ 2) := by rw [h1, mul_one]; gcongr
    calc ‖y2‖ ≤ Λ * ‖Ez *ᵥ (S *ᵥ (E₂ *ᵥ 1))‖ := hnormdot _
      _ ≤ Λ * (‖Ez‖ * ‖S *ᵥ (E₂ *ᵥ 1)‖) :=
          mul_le_mul_of_nonneg_left (Matrix.linfty_opNorm_mulVec _ _) hΛ
      _ ≤ Λ * ((2 * D * t) * (σ * ((D * t) ^ 2))) := by gcongr
      _ = 2 * Λ * σ * D ^ 3 * t ^ 3 := by ring
  have hann : ‖a‖ ≤ (|m₂| / 2 + Λ * D ^ 3) * t ^ 2 := by
    rw [hEa]
    have ht3 : t ^ 3 ≤ t ^ 2 := by
      have := pow_le_pow_of_le_one ht0 hz1 (show 2 ≤ 3 by norm_num); exact this
    calc ‖z * 0 + z ^ 2 / 2 * (m₂ : ℂ) + e3‖ ≤ ‖z ^ 2 / 2 * (m₂ : ℂ)‖ + ‖e3‖ := by
          rw [mul_zero, zero_add]; exact norm_add_le _ _
      _ ≤ t ^ 2 / 2 * |m₂| + Λ * D ^ 3 * t ^ 2 := by
          apply add_le_add
          · rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
              Complex.norm_two]
          · exact he3n.trans (mul_le_mul_of_nonneg_left ht3 (by positivity))
      _ = (|m₂| / 2 + Λ * D ^ 3) * t ^ 2 := by ring
  have haa : ‖a * a‖ ≤ (|m₂| / 2 + Λ * D ^ 3) ^ 2 * t ^ 3 := by
    rw [norm_mul]
    have ht4 : t ^ 4 ≤ t ^ 3 := pow_le_pow_of_le_one ht0 hz1 (by norm_num)
    calc ‖a‖ * ‖a‖ ≤ ((|m₂| / 2 + Λ * D ^ 3) * t ^ 2) * ((|m₂| / 2 + Λ * D ^ 3) * t ^ 2) :=
          mul_le_mul hann hann (norm_nonneg _) (by positivity)
      _ = (|m₂| / 2 + Λ * D ^ 3) ^ 2 * t ^ 4 := by ring
      _ ≤ (|m₂| / 2 + Λ * D ^ 3) ^ 2 * t ^ 3 := mul_le_mul_of_nonneg_left ht4 (by positivity)
  rw [hkey]
  calc ‖e3 + w2 + z * y1 + y2 - a * a‖ ≤ ‖e3‖ + ‖w2‖ + ‖z * y1‖ + ‖y2‖ + ‖a * a‖ := by
        refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
        refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
        refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
        exact norm_add_le _ _
    _ ≤ Λ * D ^ 3 * t ^ 3 + 2 * Λ * D * K₁ * t ^ 3 + Λ * D ^ 2 * ‖h‖ * t ^ 3 +
          2 * Λ * σ * D ^ 3 * t ^ 3 + (|m₂| / 2 + Λ * D ^ 3) ^ 2 * t ^ 3 := by
        gcongr
    _ = K₃ * t ^ 3 := by rw [hK₃]; ring

end MarkovGraph

end GelfondSarnak.LocalLaws
