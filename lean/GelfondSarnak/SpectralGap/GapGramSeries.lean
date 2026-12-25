import GelfondSarnak.SpectralGap.GapGramBinom
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Series manipulations for the complementary Gram factors

Paper: e:gram. Two Banach-space series identities behind the Gram factors:

* rearrangement of `∑_b (λ X + μ) ^ b γ_b` into a power series `∑_e X ^ e A_e` in `X`, with
  absolutely summable coefficients `A_e`, uniformly on the closed unit polydisc;
* expansion of the inner product of two such series into an absolutely convergent double series.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators ComplexConjugate InnerProductSpace

variable {κ : Type} [Fintype κ]

section Rearrange

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The `X`-power-series coefficients of `∑_b (λ X + μ) ^ b γ_b`. -/
def gapGramA (lam mu : κ → ℂ) (γ : (κ → ℕ) → E) (e : κ → ℕ) : E :=
  ∑' b, gapGramCoef lam mu b e • γ b

omit [NormedSpace ℂ E] [CompleteSpace E] in
private theorem gapGram_summable_F (lam mu : κ → ℂ) (γ : (κ → ℕ) → E)
    (hγ : Summable fun b => gapMono (fun α => ‖lam α‖ + ‖mu α‖) b * ‖γ b‖) :
    Summable fun p : (κ → ℕ) × (κ → ℕ) => ‖gapGramCoef lam mu p.1 p.2‖ * ‖γ p.1‖ := by
  have hc : ∀ b, HasSum (fun e => ‖gapGramCoef lam mu b e‖ * ‖γ b‖)
      (gapMono (fun α => ‖lam α‖ + ‖mu α‖) b * ‖γ b‖) := fun b => by
    have := (gapGram_hasSum_coef_real (fun α => ‖lam α‖) (fun α => ‖mu α‖) b).mul_right ‖γ b‖
    simpa only [norm_gapGramCoef] using this
  refine (summable_prod_of_nonneg (fun _ => by positivity)).2 ⟨fun b => (hc b).summable, ?_⟩
  exact hγ.congr fun b => (hc b).tsum_eq.symm

omit [CompleteSpace E] in
theorem gapGram_summable_norm_A (lam mu : κ → ℂ) (γ : (κ → ℕ) → E)
    (hγ : Summable fun b => gapMono (fun α => ‖lam α‖ + ‖mu α‖) b * ‖γ b‖) :
    Summable fun e => ‖gapGramA lam mu γ e‖ := by
  have hF := (gapGram_summable_F lam mu γ hγ).prod_symm
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun e => ?_) hF.prod
  have hs : Summable fun b => ‖gapGramCoef lam mu b e • γ b‖ := by
    have := hF.prod_factor e
    simpa only [norm_smul, Prod.swap_prod_mk] using this
  refine (norm_tsum_le_tsum_norm hs).trans (le_of_eq ?_)
  simp only [norm_smul, Prod.swap_prod_mk]

/-- Paper: e:gram. Rearrangement of the shifted monomial series into a power series in `X`. -/
theorem gapGram_tsum_A (lam mu : κ → ℂ) (γ : (κ → ℕ) → E)
    (hγ : Summable fun b => gapMono (fun α => ‖lam α‖ + ‖mu α‖) b * ‖γ b‖)
    (X : κ → ℂ) (hX : ∀ α, ‖X α‖ ≤ 1) :
    ∑' e, gapMono X e • gapGramA lam mu γ e =
      ∑' b, gapMono (fun α => lam α * X α + mu α) b • γ b := by
  have hF := (gapGram_summable_F lam mu γ hγ).prod_symm
  have hXe : ∀ e, ‖gapMono X e‖ ≤ 1 := fun e => by
    rw [norm_gapMono]
    have := gapMono_le (fun α => ‖X α‖) (fun _ => 1) (fun _ => norm_nonneg _) hX e
    simpa [gapMono_const] using this
  set G : (κ → ℕ) → (κ → ℕ) → E := fun e b => (gapMono X e * gapGramCoef lam mu b e) • γ b
  have hG : Summable (Function.uncurry G) := by
    refine Summable.of_norm_bounded hF fun p => ?_
    simp only [Function.uncurry, G, norm_smul, norm_mul, Prod.fst_swap, Prod.snd_swap]
    have := hXe p.1
    have h0 := norm_nonneg (gapGramCoef lam mu p.2 p.1)
    have h1 := norm_nonneg (γ p.2)
    calc ‖gapMono X p.1‖ * ‖gapGramCoef lam mu p.2 p.1‖ * ‖γ p.2‖
        ≤ 1 * ‖gapGramCoef lam mu p.2 p.1‖ * ‖γ p.2‖ := by gcongr
      _ = _ := by ring
  have step1 : ∀ e, gapMono X e • gapGramA lam mu γ e = ∑' b, G e b := fun e => by
    simp only [gapGramA, G, ← tsum_const_smul'', smul_smul]
  have step2 : ∀ b, ∑' e, G e b = gapMono (fun α => lam α * X α + mu α) b • γ b := fun b => by
    have hc := gapGram_hasSum_coef lam mu X b
    have hc' : HasSum (fun e => gapMono X e * gapGramCoef lam mu b e)
        (gapMono (fun α => lam α * X α + mu α) b) := hc.congr_fun fun e => mul_comm _ _
    simp only [G]
    rw [hc'.summable.tsum_smul_const, hc'.tsum_eq]
  simp only [step1]
  rw [← hG.tsum_comm]
  simp only [step2]

end Rearrange

section InnerSeries

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Paper: e:gram. The inner product of two absolutely convergent series. -/
theorem gapGram_inner_tsum {β : Type*} (z w : β → ℂ) (u v : β → E)
    (hu : Summable fun b => ‖z b‖ * ‖u b‖) (hv : Summable fun c => ‖w c‖ * ‖v c‖) :
    ⟪∑' c, w c • v c, ∑' b, z b • u b⟫_ℂ =
      ∑' p : β × β, z p.1 * conj (w p.2) * ⟪v p.2, u p.1⟫_ℂ := by
  set V := ∑' c, w c • v c
  have hu' : Summable fun b => z b • u b := Summable.of_norm (by simpa only [norm_smul] using hu)
  have hv' : Summable fun c => w c • v c := Summable.of_norm (by simpa only [norm_smul] using hv)
  have hP : Summable fun p : β × β => z p.1 * conj (w p.2) * ⟪v p.2, u p.1⟫_ℂ := by
    refine Summable.of_norm_bounded
      (hu.mul_of_nonneg hv (fun _ => by positivity) (fun _ => by positivity)) fun p => ?_
    simp only [norm_mul, Complex.norm_conj]
    have := norm_inner_le_norm (𝕜 := ℂ) (v p.2) (u p.1)
    calc ‖z p.1‖ * ‖w p.2‖ * ‖⟪v p.2, u p.1⟫_ℂ‖ ≤ ‖z p.1‖ * ‖w p.2‖ * (‖v p.2‖ * ‖u p.1‖) := by
          gcongr
      _ = _ := by ring
  have h1 : ⟪V, ∑' b, z b • u b⟫_ℂ = ∑' b, z b * ⟪V, u b⟫_ℂ := by
    have := (innerSL ℂ V).map_tsum hu'
    simp only [innerSL_apply_apply, inner_smul_right] at this
    exact this
  have h2 : ∀ b, ⟪V, u b⟫_ℂ = ∑' c, conj (w c) * ⟪v c, u b⟫_ℂ := fun b => by
    have := (innerSL ℂ (u b)).map_tsum hv'
    simp only [innerSL_apply_apply, inner_smul_right] at this
    rw [← inner_conj_symm, this, Complex.conj_tsum]
    congr 1; ext c
    rw [map_mul, inner_conj_symm]
  rw [h1, hP.tsum_prod]
  congr 1; ext b
  rw [h2, ← tsum_mul_left]
  congr 1; ext c
  ring

end InnerSeries

end GelfondSarnak.Spectral
