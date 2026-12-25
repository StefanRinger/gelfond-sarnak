import GelfondSarnak.SpectralGap.GapFreq
import GelfondSarnak.SpectralGap.GapKerLim

/-!
# Common estimates for the Taylor kernel families

Paper: e:parseval, e:gram. Uniform and integrated bounds for the Taylor coefficient matrices,
the total length bound `Σ_i |σ^n(i)| ≤ C θ^n`, Gram kernels and the elementary concavity facts
used for the kernel families of `H` and `K`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory Filter Topology Matrix
open scoped BigOperators ComplexConjugate ComplexOrder

variable {d : ℕ}

/-- The total length of the level-`n` words. -/
def gapLen (σ : Substitution (Fin d)) (n : ℕ) : ℝ :=
  ∑ i, ((iterateSubstitution σ n i).length : ℝ)

theorem gapLen_nonneg (σ : Substitution (Fin d)) (n : ℕ) : 0 ≤ gapLen σ n := by
  unfold gapLen; positivity

theorem gap_len_le (σ : Substitution (Fin d)) {θ : ℝ} (hθ : IsPositivePerronValue σ θ) :
    ∃ C, 0 < C ∧ ∀ n, gapLen σ n ≤ C * θ ^ n := by
  obtain ⟨hθ1, v, hv, hev⟩ := hθ
  refine ⟨(∑ j, (v j)⁻¹) * (∑ i, v i) + 1, by
    have : 0 ≤ (∑ j, (v j)⁻¹) * (∑ i, v i) :=
      mul_nonneg (Finset.sum_nonneg fun j _ => (inv_pos.2 (hv j)).le)
        (Finset.sum_nonneg fun j _ => (hv j).le)
    linarith, fun n => ?_⟩
  have h := total_iterateWordLength_le_perron σ θ v hv hev n
  have hθ0 : 0 ≤ θ ^ n := pow_nonneg (by linarith) n
  calc gapLen σ n ≤ _ := h
    _ ≤ _ := by nlinarith

theorem gapF2_eq_trace (X : Matrix (Fin d) (Fin d) ℂ) :
    (Matrix.trace (X * Xᴴ)).re = gapF2 X := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    gapF2, Complex.re_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact Complex.ofReal_re _

theorem gapF2_eq_trace' (X : Matrix (Fin d) (Fin d) ℂ) :
    (Matrix.trace (Xᴴ * X)).re = gapF2 X := by
  rw [Matrix.trace_mul_comm, gapF2_eq_trace]

theorem frobeniusNorm_sq' (X : Matrix (Fin d) (Fin d) ℂ) : frobeniusNorm X ^ 2 = gapF2 X := by
  rw [frobeniusNorm_eq_sqrt_gapF2, Real.sq_sqrt (gapF2_nonneg X)]

/-- Gram kernels are positive. -/
theorem gapPSD_gram {ι κ' : Type*} [Fintype κ'] (g : ι → κ' → ℂ) :
    GapPSD (fun p q => ∑ k, g p k * conj (g q k)) := by
  intro s c
  have : ∑ i ∈ s, ∑ j ∈ s, conj (c i) * (∑ k, g i k * conj (g j k)) * c j =
      ∑ k, (∑ i ∈ s, conj (c i) * g i k) * (∑ j ∈ s, c j * conj (g j k)) := by
    calc ∑ i ∈ s, ∑ j ∈ s, conj (c i) * (∑ k, g i k * conj (g j k)) * c j
        = ∑ i ∈ s, ∑ j ∈ s, ∑ k, conj (c i) * g i k * (c j * conj (g j k)) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ i ∈ s, ∑ k, ∑ j ∈ s, conj (c i) * g i k * (c j * conj (g j k)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k, ∑ i ∈ s, ∑ j ∈ s, conj (c i) * g i k * (c j * conj (g j k)) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul_sum]
  rw [this]
  refine Finset.sum_nonneg fun k _ => ?_
  have e : (∑ i ∈ s, conj (c i) * g i k) = conj (∑ j ∈ s, c j * conj (g j k)) := by
    simp [map_sum]
  rw [e, mul_comm, Complex.mul_conj]
  exact_mod_cast Complex.normSq_nonneg _

theorem gapPSD_sum {ι T : Type*} (s : Finset T) {k : T → ι → ι → ℂ} (h : ∀ t ∈ s, GapPSD (k t)) :
    GapPSD (fun p q => ∑ t ∈ s, k t p q) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro s' c; simp
  | insert a s ha ih =>
      have h1 := h a (Finset.mem_insert_self a s)
      have h2 := ih fun t ht => h t (Finset.mem_insert_of_mem ht)
      have := h1.add h2
      convert this using 1
      funext p q; rw [Finset.sum_insert ha]; rfl

theorem gapPSD_smul' {ι : Type*} {k : ι → ι → ℂ} (h : GapPSD k) {a : ℝ} (ha : 0 ≤ a) :
    GapPSD (fun p q => a • k p q) := by
  have := h.smul ha
  convert this using 1

/-- Products of two absolutely convergent expansions. -/
theorem gap_hasSum_mul_pair {ι κ' : Type*} {f : ι → ℂ} {g : κ' → ℂ} {a b : ℂ}
    (hf : HasSum f a) (hg : HasSum g b) (hfn : Summable fun i => ‖f i‖)
    (hgn : Summable fun i => ‖g i‖) : HasSum (fun p : ι × κ' => f p.1 * g p.2) (a * b) :=
  HasSum.mul hf hg (summable_mul_of_summable_norm (f := f) (g := g) hfn hgn)

section Tay

variable (σ : Substitution (Fin d)) (n : ℕ) {ι : Type} [Fintype ι]

theorem continuous_gapTay (vel : Fin d → ℕ → ι → ℂ) (b : ι → ℕ) (i j : Fin d) :
    Continuous fun z => gapTay σ n vel b z i j := by
  simp only [gapTay]
  exact continuous_finset_sum _ fun r _ => by
    split_ifs
    · exact (continuous_gapChar _).mul continuous_const
    · exact continuous_const

theorem continuous_gapF2_gapTay (vel : Fin d → ℕ → ι → ℂ) (b : ι → ℕ) :
    Continuous fun z => gapF2 (gapTay σ n vel b z) := by
  unfold gapF2
  exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
    ((continuous_gapTay σ n vel b i j).norm).pow 2

variable {σ n}

theorem gapTay_entry_le (vel : Fin d → ℕ → ι → ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hvel : ∀ i r α, r < (iterateSubstitution σ n i).length →
      ‖2 * Real.pi * Complex.I * vel i r α‖ ≤ R) (b : ι → ℕ) (z : GapT d) (i j : Fin d) :
    ‖gapTay σ n vel b z i j‖ ≤ gapLen σ n * gapWt R b := by
  simp only [gapTay]
  calc ‖∑ r ∈ Finset.range (gapW σ n i).length, (if (gapW σ n i)[r]? = some j then
        gapChar (gapPre (gapW σ n i) r) z *
          gapExpCoef (fun α => 2 * Real.pi * Complex.I * vel i r α) b else 0)‖
      ≤ ∑ r ∈ Finset.range (gapW σ n i).length, gapWt R b := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => ?_)
        split_ifs
        · rw [norm_mul, norm_gapChar, one_mul]
          exact norm_gapExpCoef_le _ (fun α => hvel i r α (Finset.mem_range.1 hr)) b
        · simpa using gapWt_nonneg hR b
    _ = ((iterateSubstitution σ n i).length : ℝ) * gapWt R b := by simp
    _ ≤ gapLen σ n * gapWt R b := by
        apply mul_le_mul_of_nonneg_right _ (gapWt_nonneg hR b)
        exact Finset.single_le_sum (f := fun i => ((iterateSubstitution σ n i).length : ℝ))
          (fun _ _ => by positivity) (Finset.mem_univ i)

theorem gapF2_gapTay_le (vel : Fin d → ℕ → ι → ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hvel : ∀ i r α, r < (iterateSubstitution σ n i).length →
      ‖2 * Real.pi * Complex.I * vel i r α‖ ≤ R) (b : ι → ℕ) (z : GapT d) :
    gapF2 (gapTay σ n vel b z) ≤ (d : ℝ) ^ 2 * (gapLen σ n * gapWt R b) ^ 2 := by
  unfold gapF2
  calc ∑ i, ∑ j, ‖gapTay σ n vel b z i j‖ ^ 2 ≤ ∑ _i : Fin d, ∑ _j : Fin d,
        (gapLen σ n * gapWt R b) ^ 2 := by
        gcongr with i _ j _
        exact gapTay_entry_le vel hR hvel b z i j
    _ = _ := by simp; ring

theorem integral_gapF2_gapTay_le (vel : Fin d → ℕ → ι → ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hvel : ∀ i r α, r < (iterateSubstitution σ n i).length →
      ‖2 * Real.pi * Complex.I * vel i r α‖ ≤ R) (b : ι → ℕ) :
    ∫ z, gapF2 (gapTay σ n vel b z) ∂letterTorusHaar d ≤ gapLen σ n * gapWt R b ^ 2 := by
  rw [gap_integral_gapF2_gapTay]
  calc ∑ i, ∑ r ∈ Finset.range (gapW σ n i).length,
        ‖gapExpCoef (fun α => 2 * Real.pi * Complex.I * vel i r α) b‖ ^ 2
      ≤ ∑ i, ∑ _r ∈ Finset.range (gapW σ n i).length, gapWt R b ^ 2 := by
        gcongr with i _ r hr
        exact norm_gapExpCoef_le _ (fun α => hvel i r α (Finset.mem_range.1 hr)) b
    _ = gapLen σ n * gapWt R b ^ 2 := by
        simp [gapLen, Finset.sum_mul]

/-- The coefficient of the zero multi-index is the Fourier product itself. -/
theorem gapTay_zero (vel : Fin d → ℕ → ι → ℂ) (z : GapT d) :
    gapTay σ n vel 0 z = additiveFourierProduct σ n z := by
  ext i j
  simp only [gapTay, gapExpCoef_zero, mul_one, additiveFourierProduct, fourierMatrix,
    gap_wordFourier_eq]

end Tay

/-- Concavity of the square root along a segment. -/
theorem gap_sqrt_concave {a b s t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t = 1) : s * Real.sqrt a + t * Real.sqrt b ≤ Real.sqrt (s * a + t * b) := by
  apply Real.le_sqrt_of_sq_le
  have h1 := Real.sq_sqrt ha; have h2 := Real.sq_sqrt hb
  have h3 := Real.sqrt_nonneg a; have h4 := Real.sqrt_nonneg b
  have : t = 1 - s := by linarith
  subst this
  nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b), mul_nonneg hs ht]

/-- Jensen's inequality for the square root on a finite average. -/
theorem gap_sqrt_avg {T : Type*} (s : Finset T) (hs : s.Nonempty) (f : T → ℝ)
    (hf : ∀ t ∈ s, 0 ≤ f t) :
    (s.card : ℝ)⁻¹ * ∑ t ∈ s, Real.sqrt (f t) ≤ Real.sqrt ((s.card : ℝ)⁻¹ * ∑ t ∈ s, f t) := by
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  apply Real.le_sqrt_of_sq_le
  -- Cauchy–Schwarz: (Σ √f)² ≤ |s| Σ f
  have hcs : (∑ t ∈ s, Real.sqrt (f t)) ^ 2 ≤ s.card * ∑ t ∈ s, f t := by
    have := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun t => Real.sqrt (f t))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at this
    calc (∑ t ∈ s, Real.sqrt (f t)) ^ 2 ≤ s.card * ∑ t ∈ s, Real.sqrt (f t) ^ 2 := this
      _ = s.card * ∑ t ∈ s, f t := by
          congr 1; exact Finset.sum_congr rfl fun t ht => Real.sq_sqrt (hf t ht)
  rw [mul_pow, inv_pow]
  calc ((s.card : ℝ) ^ 2)⁻¹ * (∑ t ∈ s, Real.sqrt (f t)) ^ 2
      ≤ ((s.card : ℝ) ^ 2)⁻¹ * (s.card * ∑ t ∈ s, f t) := by gcongr
    _ = (s.card : ℝ)⁻¹ * ∑ t ∈ s, f t := by field_simp

end GelfondSarnak.Spectral
