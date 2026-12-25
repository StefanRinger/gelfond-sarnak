import GelfondSarnak.SpectralGap.GapGramVec
import GelfondSarnak.SpectralGap.GapGramSeries

/-!
# Complementary Gram factors

Paper: e:gram. A positive semidefinite matrix-valued kernel `h b c` on multi-indices whose
diagonal traces are summable against every exponential weight `ρ ^ |b|` admits Gram vectors
`γ_{(b,i)} ∈ ℓ²` with `⟪γ_{(c,i')}, γ_{(b,i)}⟫ = h b c i i'`. Expanding
`(λ X + μ) ^ b` binomially and rearranging gives vector coefficients `A e i` with absolutely
summable norms such that, on the closed unit polydisc, the Gram matrix of the power series
`∑ₑ X ^ e A e i` is the double series `∑_{b,c} ζ ^ b conj (ζ ^ c) h b c` with `ζ = λ X + μ`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators ComplexConjugate InnerProductSpace

/-- Paper: e:gram. Complementary Gram factors of a positive matrix kernel. -/
theorem gap_gram {κ : Type} [Fintype κ] [DecidableEq κ] {d : ℕ}
    (h : (κ → ℕ) → (κ → ℕ) → Matrix (Fin d) (Fin d) ℂ)
    (hP : GapPSD (fun p q : (κ → ℕ) × Fin d => h p.1 q.1 p.2 q.2))
    (hD : ∀ ρ : ℕ, Summable fun b => (ρ : ℝ) ^ gapDeg b * (Matrix.trace (h b b)).re)
    (lam mu : κ → ℂ) :
    ∃ A : (κ → ℕ) → Fin d → GapL2 ((κ → ℕ) × Fin d),
      Summable (fun e => ∑ i, ‖A e i‖) ∧
      ∀ X : κ → ℂ, (∀ α, ‖X α‖ ≤ 1) → ∀ i i' : Fin d,
        HasSum (fun ι => (∑' e, gapMono X e • A e i) ι * conj ((∑' e, gapMono X e • A e i') ι))
          (∑' p : (κ → ℕ) × (κ → ℕ), gapMono (fun α => lam α * X α + mu α) p.1 *
            conj (gapMono (fun α => lam α * X α + mu α) p.2) * h p.1 p.2 i i') := by
  set T : (κ → ℕ) → ℝ := fun b => (Matrix.trace (h b b)).re with hTdef
  have hdiag : ∀ b i, 0 ≤ (h b b i i).re := fun b i => hP.diag_re_nonneg (b, i)
  have hTle : ∀ b i, (h b b i i).re ≤ T b := by
    intro b i
    simp only [hTdef, Matrix.trace, Matrix.diag, Complex.re_sum]
    exact Finset.single_le_sum (fun j _ => hdiag b j) (Finset.mem_univ i)
  have hT0 : ∀ b, 0 ≤ T b := fun b => by
    simp only [hTdef, Matrix.trace, Matrix.diag, Complex.re_sum]
    exact Finset.sum_nonneg fun j _ => hdiag b j
  have hpow := gapGram_summable_pow_sqrt T hT0 hD
  -- square-root summability of the diagonal of the scalar kernel
  have hs : Summable fun p : (κ → ℕ) × Fin d => Real.sqrt (h p.1 p.1 p.2 p.2).re := by
    have h1 : Summable fun p : (κ → ℕ) × Fin d => Real.sqrt (T p.1) * (fun _ : Fin d => (1 : ℝ)) p.2 :=
      Summable.mul_of_nonneg (f := fun b => Real.sqrt (T b)) (g := fun _ : Fin d => (1 : ℝ))
        ((hpow 1 zero_le_one).congr fun b => by simp) Summable.of_finite
        (fun _ => Real.sqrt_nonneg _) (fun _ => zero_le_one)
    refine Summable.of_nonneg_of_le (fun _ => Real.sqrt_nonneg _) (fun p => ?_) h1
    simp only [mul_one]
    exact Real.sqrt_le_sqrt (hTle p.1 p.2)
  obtain ⟨γ, hγ, hγn⟩ := gapGram_vectors hP hs
  set l : κ → ℝ := fun α => ‖lam α‖ + ‖mu α‖ with hldef
  have hl : ∀ α, 0 ≤ l α := fun α => by positivity
  set M : ℝ := 1 + ∑ α, l α with hMdef
  have hM : 0 ≤ M := by have := Finset.sum_nonneg fun α (_ : α ∈ Finset.univ) => hl α; linarith
  have hγs : ∀ i, Summable fun b => M ^ gapDeg b * ‖γ (b, i)‖ := fun i => by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun b => ?_) (hpow M hM)
    rw [hγn]
    gcongr
    exact hTle b i
  have hw : ∀ i, Summable fun b => gapMono l b * ‖γ (b, i)‖ := fun i => by
    refine Summable.of_nonneg_of_le
      (fun b => mul_nonneg (gapMono_nonneg l hl b) (norm_nonneg _)) (fun b => ?_) (hγs i)
    gcongr
    exact gapGram_mono_le_pow l hl b
  refine ⟨fun e i => gapGramA lam mu (fun b => γ (b, i)) e, ?_, ?_⟩
  · exact summable_sum fun i _ => gapGram_summable_norm_A lam mu _ (hw i)
  intro X hX i i'
  simp only [gapGram_tsum_A lam mu _ (hw i) X hX, gapGram_tsum_A lam mu _ (hw i') X hX]
  set ζ : κ → ℂ := fun α => lam α * X α + mu α with hζdef
  have hz : ∀ b, ‖gapMono ζ b‖ ≤ M ^ gapDeg b := fun b => by
    rw [norm_gapMono]
    refine (gapMono_le _ l (fun _ => norm_nonneg _) (fun α => ?_) b).trans
      (gapGram_mono_le_pow l hl b)
    calc ‖lam α * X α + mu α‖ ≤ ‖lam α‖ * ‖X α‖ + ‖mu α‖ := by
          rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ ‖lam α‖ * 1 + ‖mu α‖ := by gcongr; exact hX α
      _ = l α := by rw [mul_one]
  have hzs : ∀ i, Summable fun b => ‖gapMono ζ b‖ * ‖γ (b, i)‖ := fun i =>
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun b => mul_le_mul_of_nonneg_right (hz b) (norm_nonneg _)) (hγs i)
  have hval := gapGram_inner_tsum (gapMono ζ) (gapMono ζ) (fun b => γ (b, i))
    (fun c => γ (c, i')) (hzs i) (hzs i')
  simp only [hγ] at hval
  rw [← hval]
  refine (lp.hasSum_inner _ _).congr_fun fun ι => ?_
  rw [RCLike.inner_apply]

end GelfondSarnak.Spectral
