import GelfondSarnak.SpectralGap.GapFamH

/-!
# Bounds, invariance and overlap for the family of `H_n`

Paper: e:parseval, e:invariant, e:overlap-lemma. The coordinates of the kernel family of `H_n`
are bounded in `L¹` uniformly in `n` (Parseval and `|σ^n| ≤ C θ^n`); one more level is the
transfer `θ⁻¹ P(B H_n B^*)`; and `∫ √tr(H_n K_l) ≥ θ^{-(n+l)/2} ∫ ‖B_{n+l}‖_F` by Jensen on the
inverse fibres.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory Filter Topology Matrix
open scoped BigOperators ComplexConjugate ComplexOrder

variable {d : ℕ} (σ : Substitution (Fin d)) (hirr : IrreducibleIncidence σ) (hd : 2 ≤ d)

theorem gap_integrable_of_le {f : GapT d → ℝ} (hf : AEStronglyMeasurable f (letterTorusHaar d))
    {c : ℝ} (hc : ∀ z, |f z| ≤ c) : Integrable f (letterTorusHaar d) :=
  Integrable.mono' (integrable_const c) hf (Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs]; exact hc z)

theorem gap_integrable_cont {f : GapT d → ℝ} (hf : Continuous f) :
    Integrable f (letterTorusHaar d) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Fibre averages commute with dominated series. -/
theorem gapFib_tsum {A : Matrix (Fin d) (Fin d) ℤ} {hA : A.det ≠ 0} {I : Type*}
    (F : I → GapT d → ℝ) (u : I → ℝ) (hu : Summable u) (hF : ∀ i x, |F i x| ≤ u i) (w : GapT d) :
    gapFib A hA (fun x => ∑' i, F i x) w = ∑' i, gapFib A hA (F i) w := by
  have hs : ∀ x, Summable fun i => F i x := fun x =>
    Summable.of_norm_bounded hu fun i => by rw [Real.norm_eq_abs]; exact hF i x
  simp only [gapFib, smul_eq_mul]
  rw [tsum_mul_left, Summable.tsum_finsetSum (fun k _ => hs _)]

/-- The entries of the coefficient kernels. -/
theorem gapCH_entry (θ : ℝ) (n : ℕ) (b b' : GapU σ → ℕ) (i j : Fin d) (z : GapT d) :
    gapCH σ hirr hd θ n b b' z i j = ((θ ^ n)⁻¹ : ℝ) •
      gapPn σ hirr hd n (fun u => (gapXH σ n b u * (gapXH σ n b' u)ᴴ) i j) z := by
  let ℓ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun M => M i j
      map_add' := fun M N => rfl
      map_smul' := fun c M => rfl }
  rw [gapCH, Matrix.smul_apply, gapPn, gapPn]
  congr 1
  exact gapFib_linear (gapM σ ^ n) (gap_det_pow_ne_zero σ hirr hd n) ℓ
    (fun u => gapXH σ n b u * (gapXH σ n b' u)ᴴ) z

theorem continuous_gapXH_entry (n : ℕ) (b b' : GapU σ → ℕ) (i j : Fin d) :
    Continuous fun u => (gapXH σ n b u * (gapXH σ n b' u)ᴴ) i j := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def]
  exact continuous_finset_sum _ fun l _ => (continuous_gapTay σ n _ b i l).mul
    (Complex.continuous_conj.comp (continuous_gapTay σ n _ b' j l))

theorem stronglyMeasurable_gapCH_entry (θ : ℝ) (n : ℕ) (b b' : GapU σ → ℕ) (i j : Fin d) :
    StronglyMeasurable fun z => gapCH σ hirr hd θ n b b' z i j := by
  simp_rw [gapCH_entry]
  exact (stronglyMeasurable_gapFib _ _
    (continuous_gapXH_entry σ n b b' i j).stronglyMeasurable).const_smul ((θ ^ n)⁻¹ : ℝ)

theorem gapCH_entry_le (θ : ℝ) (hθ : 0 < θ) (n : ℕ) (b b' : GapU σ → ℕ) (i j : Fin d)
    (z : GapT d) :
    ‖gapCH σ hirr hd θ n b b' z i j‖ ≤ ((Matrix.trace (gapCH σ hirr hd θ n b b z)).re +
      (Matrix.trace (gapCH σ hirr hd θ n b' b' z)).re) / 2 := by
  have h := gap_entry_le (gapCH_psd σ hirr hd θ hθ n) z b b' i j
  refine h.trans ?_
  have h1 := gapCH_trace_nonneg σ hirr hd θ n b z hθ
  have h2 := gapCH_trace_nonneg σ hirr hd θ n b' z hθ
  simp only [gapEH] at h ⊢
  generalize (Matrix.trace (gapCH σ hirr hd θ n b b z)).re = x at h1 ⊢
  generalize (Matrix.trace (gapCH σ hirr hd θ n b' b' z)).re = y at h2 ⊢
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [sq_nonneg (x - y)]

theorem integral_gapCH_trace_le (θ : ℝ) (hθ : 0 < θ) (C : ℝ)
    (hC : ∀ n, gapLen σ n ≤ C * θ ^ n) (n : ℕ) (b : GapU σ → ℕ) :
    ∫ z, (Matrix.trace (gapCH σ hirr hd θ n b b z)).re ∂letterTorusHaar d ≤
      C * gapWt (gapRH σ) b ^ 2 := by
  simp_rw [gapCH_trace]
  rw [integral_const_mul]
  simp only [gapPn, gapXH]
  rw [integral_gapFib _ _
    (continuous_gapF2_gapTay σ n (gapVelH σ n) b).stronglyMeasurable
    (gap_integrable_cont (continuous_gapF2_gapTay σ n (gapVelH σ n) b))]
  have h := integral_gapF2_gapTay_le (σ := σ) (n := n) (gapVelH σ n) (gapRH_nonneg σ)
    (fun i r α hr => gapVelH_le σ n i r α hr) b
  have hθn : 0 < θ ^ n := by positivity
  calc (θ ^ n)⁻¹ * ∫ u, gapF2 (gapXH σ n b u) ∂letterTorusHaar d
      ≤ (θ ^ n)⁻¹ * (gapLen σ n * gapWt (gapRH σ) b ^ 2) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ (θ ^ n)⁻¹ * (C * θ ^ n * gapWt (gapRH σ) b ^ 2) := by
        gcongr; exact hC n
    _ = C * gapWt (gapRH σ) b ^ 2 := by field_simp

theorem stronglyMeasurable_gapCH_trace (θ : ℝ) (n : ℕ) (b : GapU σ → ℕ) :
    StronglyMeasurable fun z => (Matrix.trace (gapCH σ hirr hd θ n b b z)).re := by
  simp_rw [gapCH_trace]
  exact (stronglyMeasurable_gapFib _ _
    (continuous_gapF2_gapTay σ n (gapVelH σ n) b).stronglyMeasurable).const_mul _

theorem integrable_gapCH_trace (θ : ℝ) (hθ : 0 < θ) (n : ℕ) (b : GapU σ → ℕ) :
    Integrable (fun z => (Matrix.trace (gapCH σ hirr hd θ n b b z)).re) (letterTorusHaar d) :=
  gap_integrable_of_le (stronglyMeasurable_gapCH_trace σ hirr hd θ n b).aestronglyMeasurable
    fun z => by
      rw [abs_of_nonneg (gapCH_trace_nonneg σ hirr hd θ n b z hθ)]
      exact gapCH_trace_le σ hirr hd θ hθ n b z

/-- The `L¹` bounds of the coordinates of the family of `H_n`. -/
def gapBndH (C : ℝ) : GapCoordIdx d (GapU σ) → ℝ
  | Sum.inl (b, b', _, _, _) => C * (gapWt (gapRH σ) b ^ 2 + gapWt (gapRH σ) b' ^ 2) / 2
  | Sum.inr ρ => C * ∑' b : GapU σ → ℕ, (ρ : ℝ) ^ gapDeg b * gapWt (gapRH σ) b ^ 2

theorem gapEH_bnd_entry (θ : ℝ) (hθ : 0 < θ) (C : ℝ) (hC : ∀ n, gapLen σ n ≤ C * θ ^ n)
    (n : ℕ) (b b' : GapU σ → ℕ) (i j : Fin d) (f : ℂ → ℝ) (hf : Continuous f)
    (hfle : ∀ x, |f x| ≤ ‖x‖) :
    Integrable (fun z => f (gapCH σ hirr hd θ n b b' z i j)) (letterTorusHaar d) ∧
      ∫ z, |f (gapCH σ hirr hd θ n b b' z i j)| ∂letterTorusHaar d ≤
        C * (gapWt (gapRH σ) b ^ 2 + gapWt (gapRH σ) b' ^ 2) / 2 := by
  have it1 := integrable_gapCH_trace σ hirr hd θ hθ n b
  have it2 := integrable_gapCH_trace σ hirr hd θ hθ n b'
  have hle : ∀ z, |f (gapCH σ hirr hd θ n b b' z i j)| ≤
      ((Matrix.trace (gapCH σ hirr hd θ n b b z)).re +
        (Matrix.trace (gapCH σ hirr hd θ n b' b' z)).re) / 2 := fun z =>
    (hfle _).trans (gapCH_entry_le σ hirr hd θ hθ n b b' i j z)
  have hint : Integrable (fun z => f (gapCH σ hirr hd θ n b b' z i j)) (letterTorusHaar d) :=
    Integrable.mono' ((it1.add it2).div_const 2)
      (hf.comp_stronglyMeasurable (stronglyMeasurable_gapCH_entry σ hirr hd θ n b b' i j)).aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hle z)
  refine ⟨hint, ?_⟩
  calc ∫ z, |f (gapCH σ hirr hd θ n b b' z i j)| ∂letterTorusHaar d
      ≤ ∫ z, ((Matrix.trace (gapCH σ hirr hd θ n b b z)).re +
          (Matrix.trace (gapCH σ hirr hd θ n b' b' z)).re) / 2 ∂letterTorusHaar d :=
        integral_mono hint.abs ((it1.add it2).div_const 2) hle
    _ = ((∫ z, (Matrix.trace (gapCH σ hirr hd θ n b b z)).re ∂letterTorusHaar d) +
          ∫ z, (Matrix.trace (gapCH σ hirr hd θ n b' b' z)).re ∂letterTorusHaar d) / 2 := by
        rw [integral_div, integral_add it1 it2]
    _ ≤ _ := by
        have := integral_gapCH_trace_le σ hirr hd θ hθ C hC n b
        have := integral_gapCH_trace_le σ hirr hd θ hθ C hC n b'
        linarith

theorem gapEH_bnd_delta (θ : ℝ) (hθ : 0 < θ) (C : ℝ) (hC : ∀ n, gapLen σ n ≤ C * θ ^ n)
    (n : ℕ) (ρ : ℕ) :
    Integrable (fun z => (gapEH σ hirr hd θ n).2 ρ z) (letterTorusHaar d) ∧
      ∫ z, |(gapEH σ hirr hd θ n).2 ρ z| ∂letterTorusHaar d ≤
        C * ∑' b : GapU σ → ℕ, (ρ : ℝ) ^ gapDeg b * gapWt (gapRH σ) b ^ 2 := by
  set W := fun b : GapU σ → ℕ => gapWt (gapRH σ) b
  have hsW := summable_gapWt (ι := GapU σ) (gapRH σ) (gapRH_nonneg σ) ρ (by positivity)
  set F : (GapU σ → ℕ) → GapT d → ℝ := fun b u => (ρ : ℝ) ^ gapDeg b * gapF2 (gapXH σ n b u)
  set u : (GapU σ → ℕ) → ℝ := fun b => (ρ : ℝ) ^ gapDeg b * ((d : ℝ) ^ 2 * (gapLen σ n * W b) ^ 2)
  have hu : Summable u := by
    have := hsW.mul_left ((d : ℝ) ^ 2 * gapLen σ n ^ 2)
    exact this.congr fun b => by simp only [u, W]; ring
  have hF : ∀ b x, |F b x| ≤ u b := by
    intro b x
    rw [abs_of_nonneg (mul_nonneg (by positivity) (gapF2_nonneg _))]
    exact mul_le_mul_of_nonneg_left (gapF2_gapTay_le _ (gapRH_nonneg σ)
      (fun i r α hr => gapVelH_le σ n i r α hr) b x) (by positivity)
  have hδ : ∀ z, (gapEH σ hirr hd θ n).2 ρ z =
      (θ ^ n)⁻¹ * gapPn σ hirr hd n (fun x => ∑' b, F b x) z := by
    intro z
    simp only [gapEH, gapCH_trace, gapPn]
    rw [gapFib_tsum F u hu hF, ← tsum_mul_left]
    apply tsum_congr; intro b
    simp only [F]
    rw [show (fun u => (ρ : ℝ) ^ gapDeg b * gapF2 (gapXH σ n b u)) =
      ((ρ : ℝ) ^ gapDeg b) • (fun u => gapF2 (gapXH σ n b u)) from rfl, gapFib_smul, smul_eq_mul]
    ring
  have hcont : Continuous fun x => ∑' b, F b x :=
    continuous_tsum (fun b => continuous_const.mul (continuous_gapF2_gapTay σ n _ b)) hu
      (fun b x => by rw [Real.norm_eq_abs]; exact hF b x)
  have hnn : ∀ z, 0 ≤ (gapEH σ hirr hd θ n).2 ρ z := fun z => by
    rw [hδ]; exact mul_nonneg (by positivity) (gapFib_nonneg _ _ (fun x =>
      tsum_nonneg fun b => mul_nonneg (by positivity) (gapF2_nonneg _)) z)
  have hint : Integrable (fun z => (gapEH σ hirr hd θ n).2 ρ z) (letterTorusHaar d) := by
    simp_rw [hδ]
    refine Integrable.const_mul ?_ _
    refine gap_integrable_of_le (stronglyMeasurable_gapFib _ _
      hcont.stronglyMeasurable).aestronglyMeasurable (c := ∑' b, u b) fun z => ?_
    unfold gapPn
    rw [abs_of_nonneg (gapFib_nonneg _ _ (fun x => tsum_nonneg fun b => mul_nonneg
      (by positivity) (gapF2_nonneg _)) z)]
    exact gapFib_le_sup _ _ (fun x => Summable.tsum_le_tsum (fun b => (le_abs_self _).trans (hF b x))
      (Summable.of_norm_bounded hu fun b => by rw [Real.norm_eq_abs]; exact hF b x) hu) z
  refine ⟨hint, ?_⟩
  simp_rw [abs_of_nonneg (hnn _), hδ]
  rw [integral_const_mul]
  simp only [gapPn]
  rw [integral_gapFib _ _ hcont.stronglyMeasurable (gap_integrable_cont hcont)]
  have hFi : ∀ b, Integrable (F b) (letterTorusHaar d) := fun b =>
    gap_integrable_cont (continuous_const.mul (continuous_gapF2_gapTay σ n _ b))
  have hFb : ∀ b, ∫ x, F b x ∂letterTorusHaar d ≤ (ρ : ℝ) ^ gapDeg b * (gapLen σ n * W b ^ 2) := by
    intro b
    simp only [F]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_gapF2_gapTay_le _ (gapRH_nonneg σ)
      (fun i r α hr => gapVelH_le σ n i r α hr) b) (by positivity)
  have hsum2 : Summable fun b => (ρ : ℝ) ^ gapDeg b * (gapLen σ n * W b ^ 2) :=
    (hsW.mul_left (gapLen σ n)).congr fun b => by simp only [W]; ring
  have hFn : Summable fun b => ∫ x, ‖F b x‖ ∂letterTorusHaar d := by
    refine Summable.of_nonneg_of_le (fun b => integral_nonneg fun _ => norm_nonneg _)
      (fun b => ?_) hsum2
    rw [show (fun x => ‖F b x‖) = F b from funext fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (gapF2_nonneg _))]]
    exact hFb b
  rw [← integral_tsum_of_summable_integral_norm hFi hFn]
  have hθn : 0 < θ ^ n := by positivity
  have hFs : Summable fun b => ∫ x, F b x ∂letterTorusHaar d := hFn.congr fun b => by
    congr 1; funext x; rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
      (gapF2_nonneg _))]
  calc (θ ^ n)⁻¹ * ∑' b, ∫ x, F b x ∂letterTorusHaar d
      ≤ (θ ^ n)⁻¹ * ∑' b, (ρ : ℝ) ^ gapDeg b * (gapLen σ n * W b ^ 2) :=
        mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum hFb hFs hsum2) (by positivity)
    _ = (θ ^ n)⁻¹ * gapLen σ n * ∑' b, (ρ : ℝ) ^ gapDeg b * W b ^ 2 := by
        rw [← tsum_mul_left, ← tsum_mul_left]; exact tsum_congr fun b => by ring
    _ ≤ (θ ^ n)⁻¹ * (C * θ ^ n) * ∑' b, (ρ : ℝ) ^ gapDeg b * W b ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC n) (by positivity))
          (tsum_nonneg fun b => by positivity)
    _ = C * ∑' b, (ρ : ℝ) ^ gapDeg b * W b ^ 2 := by field_simp

theorem gapEH_bnd (θ : ℝ) (hθ : 0 < θ) (C : ℝ) (hC : ∀ n, gapLen σ n ≤ C * θ ^ n) :
    ∀ k n, gapEH σ hirr hd θ n ∈ gapBnd (letterTorusHaar d) (gapCoord k) (gapBndH σ C k) := by
  intro k n
  rcases k with ⟨b, b', i, j, t⟩ | ρ
  · cases t
    · exact gapEH_bnd_entry σ hirr hd θ hθ C hC n b b' i j Complex.im Complex.continuous_im
        Complex.abs_im_le_norm
    · exact gapEH_bnd_entry σ hirr hd θ hθ C hC n b b' i j Complex.re Complex.continuous_re
        Complex.abs_re_le_norm
  · exact gapEH_bnd_delta σ hirr hd θ hθ C hC n ρ

end GelfondSarnak.Spectral
