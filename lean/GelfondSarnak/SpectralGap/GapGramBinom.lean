import GelfondSarnak.SpectralGap.GapMulti

/-!
# Multinomial binomial expansion of shifted monomials

Paper: e:gram. For `ζ = λ X + μ` the monomial `ζ ^ b` is a finite combination of the
monomials `X ^ e`, `e ≤ b`, with coefficients `∏ (b choose e) λ ^ e μ ^ (b - e)`. The absolute
values of the coefficients sum to `(|λ| + |μ|) ^ b`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators

variable {κ : Type} [Fintype κ]

/-- The coefficient of `X ^ e` in `(λ X + μ) ^ b`. -/
def gapGramCoef {𝕜 : Type*} [CommSemiring 𝕜] (lam mu : κ → 𝕜) (b e : κ → ℕ) : 𝕜 :=
  ∏ α, ((b α).choose (e α) : 𝕜) * lam α ^ e α * mu α ^ (b α - e α)

theorem norm_gapGramCoef (lam mu : κ → ℂ) (b e : κ → ℕ) :
    ‖gapGramCoef lam mu b e‖ = gapGramCoef (fun α => ‖lam α‖) (fun α => ‖mu α‖) b e := by
  simp [gapGramCoef, norm_prod, norm_pow]

theorem gapGramCoef_nonneg (lam mu : κ → ℝ) (hl : ∀ α, 0 ≤ lam α) (hm : ∀ α, 0 ≤ mu α)
    (b e : κ → ℕ) : 0 ≤ gapGramCoef lam mu b e :=
  Finset.prod_nonneg fun α _ => by have := hl α; have := hm α; positivity

/-- Paper: e:gram. The binomial expansion `(λ X + μ) ^ b = ∑ₑ c(b, e) X ^ e`. -/
theorem gapGram_hasSum_coef {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (lam mu X : κ → 𝕜) (b : κ → ℕ) :
    HasSum (fun e => gapGramCoef lam mu b e * gapMono X e)
      (gapMono (fun α => lam α * X α + mu α) b) := by
  set f : κ → ℕ → 𝕜 := fun α n =>
    ((b α).choose n : 𝕜) * (lam α * X α) ^ n * mu α ^ (b α - n) with hf
  have hz : ∀ α n, n ∉ Finset.range (b α + 1) → f α n = 0 := by
    intro α n hn
    simp only [Finset.mem_range, not_lt] at hn
    simp [hf, Nat.choose_eq_zero_of_lt (by omega : b α < n)]
  have hsum : ∀ α, Summable fun n => ‖f α n‖ := fun α =>
    summable_of_ne_finset_zero (s := Finset.range (b α + 1)) fun n hn => by simp [hz α n hn]
  have h := (gap_pi_prod f hsum).2
  have hval : ∀ α, ∑' n, f α n = (lam α * X α + mu α) ^ b α := by
    intro α
    rw [tsum_eq_sum (s := Finset.range (b α + 1)) (fun n hn => hz α n hn), add_pow]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [hf]; ring
  simp only [hval] at h
  refine h.congr_fun fun e => ?_
  simp only [hf, gapGramCoef, gapMono, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun α _ => ?_
  ring

/-- The absolute coefficient sums. -/
theorem gapGram_hasSum_coef_real (lam mu : κ → ℝ) (b : κ → ℕ) :
    HasSum (fun e => gapGramCoef lam mu b e) (gapMono (fun α => lam α + mu α) b) := by
  have := gapGram_hasSum_coef lam mu (fun _ => (1 : ℝ)) b
  simpa [gapMono] using this

/-- The radius bound `(|λ| + |μ|) ^ b ≤ M ^ |b|`. -/
theorem gapGram_mono_le_pow (l : κ → ℝ) (hl : ∀ α, 0 ≤ l α) (b : κ → ℕ) :
    gapMono l b ≤ (1 + ∑ α, l α) ^ gapDeg b := by
  rw [← gapMono_const]
  apply gapMono_le _ _ hl
  intro α
  have := Finset.single_le_sum (fun β _ => hl β) (Finset.mem_univ α)
  linarith

end GelfondSarnak.Spectral
