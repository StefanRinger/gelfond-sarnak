import GelfondSarnak.SpectralGap.GapOvlFib
import GelfondSarnak.SpectralGap.GapErg
import GelfondSarnak.SpectralGap.GapRow

/-!
# The overlap lemma: constant overlap from invariance and ergodicity

Paper: e:overlap-lemma. Let `H, K` be positive matrix fields satisfying the invariance
identities `θ H = P(B H B^*)` and `θ K = B^*(K ∘ M) B` almost everywhere, with
`∫ √tr(HK) ≥ 1`. Then `g = tr(HK)` satisfies `P g = g`, hence (Jensen) `g ∘ M = g`, hence
(ergodicity of `M`) `g = c > 0` almost everywhere. Iterating the second identity gives
`tr(K(M^N z) B_N(z) H(z) B_N(z)^*) = c θ^N` for all `N`, outside one null set.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory Matrix
open scoped BigOperators

variable {d : ℕ}

/-- Paper: e:overlap-lemma. An almost everywhere invariant nonnegative density with
measurable square root of integral at least one is an almost everywhere positive constant,
by ergodicity applied to `g / (1 + g)`. -/
theorem gapOvl_erg_const (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0)
    (hrow : ∀ k : Fin d → ℤ, k ≠ 0 → ∀ p : ℕ, 0 < p → (A.transpose ^ p) *ᵥ k ≠ k)
    (g : GapT d → ℝ) (hg0 : ∀ u, 0 ≤ g u)
    (hfm : AEStronglyMeasurable (fun w => Real.sqrt (g w)) (letterTorusHaar d))
    (hinv : ∀ᵐ u ∂letterTorusHaar d, g (integerTorusHom A u) = g u)
    (hov : 1 ≤ ∫ w, Real.sqrt (g w) ∂letterTorusHaar d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ z ∂letterTorusHaar d, g z = c := by
  set φ : ℝ → ℝ := fun x => x ^ 2 / (1 + x ^ 2) with hφ
  have hφc : Continuous φ :=
    Continuous.div (by fun_prop) (by fun_prop) (fun x => by positivity)
  set F : GapT d → ℝ := fun z => φ (Real.sqrt (g z)) with hF
  have hFeq : ∀ z, F z = g z / (1 + g z) := fun z => by
    simp only [hF, hφ, Real.sq_sqrt (hg0 z)]
  have hFm : AEStronglyMeasurable F (letterTorusHaar d) := hφc.comp_aestronglyMeasurable hfm
  have hb : ∀ z, |F z| ≤ 1 := by
    intro z
    have h0 := hg0 z
    rw [hFeq, abs_of_nonneg (div_nonneg h0 (by linarith)), div_le_one (by linarith)]
    linarith
  have hFinv : ∀ᵐ z ∂letterTorusHaar d, F (integerTorusHom A z) = F z := by
    filter_upwards [hinv] with z hz
    rw [hFeq, hFeq, hz]
  obtain ⟨c', hc'⟩ := gap_ergodic A hA hrow F hFm hb hFinv
  have hgc : ∀ᵐ z ∂letterTorusHaar d, g z = c' / (1 - c') := by
    filter_upwards [hc'] with z hz
    rw [hFeq] at hz
    have h0 := hg0 z
    have h1 : g z = c' * (1 + g z) := by
      rw [← hz]; field_simp
    have h2 : 1 - c' ≠ 0 := by
      intro h; have : c' = 1 := by linarith
      rw [this] at h1; linarith
    rw [eq_div_iff h2]
    linarith
  refine ⟨c' / (1 - c'), ?_, hgc⟩
  by_contra hneg
  replace hneg := not_lt.1 hneg
  have hz : (fun w => Real.sqrt (g w)) =ᵐ[letterTorusHaar d] fun _ => (0 : ℝ) := by
    filter_upwards [hgc] with z hz
    rw [hz]
    exact Real.sqrt_eq_zero'.2 hneg
  rw [integral_congr_ae hz, integral_zero] at hov
  linarith

/-- Iterating the invariance identity of `K` along the cocycle `B_{N+1}(z) = B_N(Mz) B(z)`. -/
theorem gapOvl_K_iter {d : ℕ} (hd : 2 ≤ d) (σ : Substitution (Fin d))
    (hirr : IrreducibleIncidence σ) (θ : ℝ) (K : GapT d → Matrix (Fin d) (Fin d) ℂ)
    (hKinv : ∀ᵐ z ∂letterTorusHaar d, K z = θ⁻¹ • ((additiveFourierProduct σ 1 z)ᴴ *
      K (incidenceTorusAction σ z) * additiveFourierProduct σ 1 z)) (N : ℕ) :
    ∀ᵐ z ∂letterTorusHaar d, K z = (θ ^ N)⁻¹ • ((additiveFourierProduct σ N z)ᴴ *
      K ((incidenceTorusAction σ)^[N] z) * additiveFourierProduct σ N z) := by
  have hT : ∀ z, integerTorusHom (gapM σ ^ 1) z = incidenceTorusAction σ z := fun z =>
    congrFun (integerTorusHom_gapM_pow σ 1) z
  induction N with
  | zero =>
      refine Filter.Eventually.of_forall fun z => ?_
      simp [additiveFourierProduct_zero]
  | succ N ih =>
      have ih' := gap_ae_comp (gapM σ ^ 1) (gap_det_pow_ne_zero σ hirr hd 1) ih
      filter_upwards [hKinv, ih'] with z h1 h2
      rw [hT] at h2
      have hB : additiveFourierProduct σ (N + 1) z =
          additiveFourierProduct σ N (incidenceTorusAction σ z) * additiveFourierProduct σ 1 z := by
        rw [add_comm N 1, additiveFourierProduct_add]
        rfl
      have hit : (incidenceTorusAction σ)^[N + 1] z =
          (incidenceTorusAction σ)^[N] (incidenceTorusAction σ z) :=
        Function.iterate_succ_apply _ _ _
      rw [h1, h2, hB, hit, conjTranspose_mul]
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
      congr 1
      rw [pow_succ, mul_inv, mul_comm]

set_option linter.unusedVariables false in
/-- Paper: e:overlap-lemma. Constant overlap: from the invariance identities, positivity and
`∫ √tr(HK) ≥ 1`, there is `c > 0` with `tr(K(M^N z) B_N(z) H(z) B_N(z)^*) = c θ^N` for all `N`,
outside one null set. The measurability and trace-integrability hypotheses on `H, K` are not
needed by this proof (the square root of the overlap is integrable by assumption). -/
theorem gap_overlap_const {d : ℕ} (hd : 2 ≤ d) (σ : Substitution (Fin d))
    (hirr : IrreducibleIncidence σ) (hhyp : HyperbolicIncidence σ) (θ : ℝ) (hθ : 1 < θ)
    (H K : GapT d → Matrix (Fin d) (Fin d) ℂ)
    (hHp : ∀ w, GapMatPSD (H w)) (hKp : ∀ w, GapMatPSD (K w))
    (hHm : ∀ i j, MeasureTheory.AEStronglyMeasurable (fun w => H w i j) (letterTorusHaar d))
    (hKm : ∀ i j, MeasureTheory.AEStronglyMeasurable (fun w => K w i j) (letterTorusHaar d))
    (hHi : MeasureTheory.Integrable (fun w => (Matrix.trace (H w)).re) (letterTorusHaar d))
    (hKi : MeasureTheory.Integrable (fun w => (Matrix.trace (K w)).re) (letterTorusHaar d))
    (hHinv : ∀ᵐ w ∂letterTorusHaar d, H w = θ⁻¹ • gapPn σ hirr hd 1 (fun u =>
      additiveFourierProduct σ 1 u * H u * (additiveFourierProduct σ 1 u)ᴴ) w)
    (hKinv : ∀ᵐ z ∂letterTorusHaar d, K z = θ⁻¹ • ((additiveFourierProduct σ 1 z)ᴴ *
      K (incidenceTorusAction σ z) * additiveFourierProduct σ 1 z))
    (hovi : MeasureTheory.Integrable (fun w => Real.sqrt (Matrix.trace (H w * K w)).re)
      (letterTorusHaar d))
    (hov : 1 ≤ ∫ w, Real.sqrt (Matrix.trace (H w * K w)).re ∂letterTorusHaar d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ z ∂letterTorusHaar d, ∀ N : ℕ,
      (Matrix.trace (K ((incidenceTorusAction σ)^[N] z) * additiveFourierProduct σ N z * H z *
        (additiveFourierProduct σ N z)ᴴ)).re = c * θ ^ N := by
  have hθ0 : θ ≠ 0 := ne_of_gt (lt_trans one_pos hθ)
  have hA : (gapM σ ^ 1).det ≠ 0 := gap_det_pow_ne_zero σ hirr hd 1
  have hT : ∀ z, incidenceTorusAction σ z = integerTorusHom (gapM σ ^ 1) z := fun z =>
    (congrFun (integerTorusHom_gapM_pow σ 1) z).symm
  have hg0 : ∀ w, 0 ≤ (Matrix.trace (H w * K w)).re := fun w =>
    gap_trace_mul_nonneg (hHp w) (hKp w)
  have hK' : ∀ᵐ z ∂letterTorusHaar d, K z = θ⁻¹ • ((additiveFourierProduct σ 1 z)ᴴ *
      K (integerTorusHom (gapM σ ^ 1) z) * additiveFourierProduct σ 1 z) := by
    filter_upwards [hKinv] with z hz
    rwa [← hT]
  have hPg := gapOvl_fib_trace (gapM σ ^ 1) hA θ (additiveFourierProduct σ 1) H K hHinv hK'
  have hginv := gapOvl_fib_invariant (gapM σ ^ 1) hA (fun w => (Matrix.trace (H w * K w)).re)
    hg0 hPg hovi.aestronglyMeasurable hovi
  have hrow : ∀ k : Fin d → ℤ, k ≠ 0 → ∀ p : ℕ, 0 < p →
      ((gapM σ ^ 1).transpose ^ p) *ᵥ k ≠ k := by
    rw [pow_one]
    exact gap_row_aperiodic σ hirr hhyp
  obtain ⟨c, hc0, hgc⟩ := gapOvl_erg_const (gapM σ ^ 1) hA hrow
    (fun w => (Matrix.trace (H w * K w)).re) hg0 hovi.aestronglyMeasurable hginv hov
  have hKN := gapOvl_K_iter hd σ hirr θ K hKinv
  refine ⟨c, hc0, ?_⟩
  filter_upwards [hgc, ae_all_iff.2 hKN] with z hz hzN
  intro N
  have hX : (additiveFourierProduct σ N z)ᴴ * K ((incidenceTorusAction σ)^[N] z) *
      additiveFourierProduct σ N z = θ ^ N • K z := by
    rw [hzN N, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hθ0), one_smul]
  have e1 : Matrix.trace (K ((incidenceTorusAction σ)^[N] z) * additiveFourierProduct σ N z *
      H z * (additiveFourierProduct σ N z)ᴴ) =
      Matrix.trace ((additiveFourierProduct σ N z)ᴴ * K ((incidenceTorusAction σ)^[N] z) *
        additiveFourierProduct σ N z * H z) := by
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [e1, hX, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_mul_comm (K z), Complex.smul_re,
    smul_eq_mul]
  rw [hz, mul_comm]

end GelfondSarnak.Spectral
