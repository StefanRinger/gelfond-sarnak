import GelfondSarnak.SpectralGap.GapLimit
import GelfondSarnak.SpectralGap.GapKerLim
import GelfondSarnak.SpectralGap.GapMat

/-!
# One Komlós stage: Cesàro means, convex conditions and their limits

Paper: e:overlap-lemma. Generic tools for one limit stage of the overlap lemma: Komlós
convex combinations of Cesàro means of a kernel family, the convex sets expressing a small
invariance error and an overlap lower bound, and the passage of the invariance error to the
almost everywhere limit.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory Filter Topology Set Matrix
open scoped BigOperators ComplexConjugate ComplexOrder

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem gap_cesaro_telescope {W : Type*} [AddCommGroup W] [Module ℝ W] (Λ : V →ₗ[ℝ] W)
    (E : ℕ → V) (e : ℕ → W) (h : ∀ n, Λ (E n) = e n - e (n + 1)) (N : ℕ) :
    Λ (gapCesaro E N) = ((N + 1 : ℝ)⁻¹) • (e 0 - e (N + 1)) := by
  simp only [gapCesaro, map_sum, map_smul, h, ← Finset.smul_sum]
  congr 1
  exact Finset.sum_range_sub' e (N + 1)

theorem gap_mem_hull_of_cesaro {S : Set V} (hS : Convex ℝ S) {E : ℕ → V} {G : ℕ → V}
    (hG : ∀ m, G m ∈ convexHull ℝ (gapCesaro E '' Ici m)) (hE : ∀ n, E n ∈ S) (m : ℕ) :
    G m ∈ S :=
  gap_hull_sub hS (fun N _ => gapCesaro_mem hS fun n _ => hE n) (hG m)

variable {d : ℕ}

/-- Small invariance error. -/
def gapErrSet (μ : Measure Ω) (Λ : V →ₗ[ℝ] (Ω → Matrix (Fin d) (Fin d) ℂ)) (c : ℝ) : Set V :=
  {v | (∀ i j, Integrable (fun w => Λ v w i j) μ) ∧ ∫ w, ∑ i, ∑ j, ‖Λ v w i j‖ ∂μ ≤ c}

theorem gapErrSet_convex (Λ : V →ₗ[ℝ] (Ω → Matrix (Fin d) (Fin d) ℂ)) (c : ℝ) :
    Convex ℝ (gapErrSet μ Λ c) := by
  intro v hv v' hv' s t hs ht hst
  have hΛ : ∀ w i j, Λ (s • v + t • v') w i j = (s : ℂ) * Λ v w i j + (t : ℂ) * Λ v' w i j := by
    intro w i j; simp [Complex.real_smul]
  have hI : ∀ i j, Integrable (fun w => Λ (s • v + t • v') w i j) μ := fun i j => by
    simp_rw [hΛ]; exact ((hv.1 i j).const_mul _).add ((hv'.1 i j).const_mul _)
  refine ⟨hI, ?_⟩
  have hn : ∀ (u : V), (∀ i j, Integrable (fun w => Λ u w i j) μ) →
      Integrable (fun w => ∑ i, ∑ j, ‖Λ u w i j‖) μ := fun u hu =>
    integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => (hu i j).norm
  calc ∫ w, ∑ i, ∑ j, ‖Λ (s • v + t • v') w i j‖ ∂μ
      ≤ ∫ w, (s * ∑ i, ∑ j, ‖Λ v w i j‖ + t * ∑ i, ∑ j, ‖Λ v' w i j‖) ∂μ := by
        refine integral_mono (hn _ hI) (((hn v hv.1).const_mul s).add ((hn v' hv'.1).const_mul t))
          fun w => ?_
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [hΛ]
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hs,
          Real.norm_of_nonneg ht]
    _ = s * ∫ w, ∑ i, ∑ j, ‖Λ v w i j‖ ∂μ + t * ∫ w, ∑ i, ∑ j, ‖Λ v' w i j‖ ∂μ := by
        rw [integral_add ((hn v hv.1).const_mul s) ((hn v' hv'.1).const_mul t),
          integral_const_mul, integral_const_mul]
    _ ≤ s * c + t * c := by gcongr; exacts [hv.2, hv'.2]
    _ = c := by rw [← add_mul, hst, one_mul]

/-- Paper: e:invariant. Invariance errors of size `O(1/m)` vanish in the limit. -/
theorem gap_err_limit (Λ : V →ₗ[ℝ] (Ω → Matrix (Fin d) (Fin d) ℂ)) {F G : ℕ → V}
    (hG : ∀ m, G m ∈ convexHull ℝ (F '' Ici m)) {c : ℝ} (hc : 0 ≤ c)
    (hF : ∀ N : ℕ, F N ∈ gapErrSet μ Λ (c / ((N : ℝ) + 1))) (L : Ω → Matrix (Fin d) (Fin d) ℂ)
    (hlim : ∀ᵐ w ∂μ, ∀ i j, Tendsto (fun m => Λ (G m) w i j) atTop (𝓝 (L w i j))) :
    ∀ᵐ w ∂μ, L w = 0 := by
  have hGm : ∀ m : ℕ, G m ∈ gapErrSet μ Λ (c / ((m : ℝ) + 1)) := fun m =>
    gap_hull_sub (gapErrSet_convex Λ _) (fun N hN => by
      refine ⟨(hF N).1, (hF N).2.trans ?_⟩
      have : (m : ℝ) ≤ N := by exact_mod_cast hN
      gcongr) (hG m)
  set f : ℕ → Ω → ℝ := fun m w => ∑ i, ∑ j, ‖Λ (G m) w i j‖
  have h0 := gap_fatou_zero (μ := μ) (f := f) (g := fun w => ∑ i, ∑ j, ‖L w i j‖)
    (fun m w => by positivity)
    (fun m => integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
      ((hGm m).1 i j).norm)
    (hlim.mono fun w h => tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ =>
      (h i j).norm)
    (c := fun m : ℕ => c / ((m : ℝ) + 1)) (by
      have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul c
      rw [mul_zero] at this
      exact this.congr fun m => by rw [one_div, div_eq_mul_inv])
    (fun m => (hGm m).2)
  filter_upwards [h0] with w hw
  ext i j
  have hnn : ∀ i j, 0 ≤ ‖L w i j‖ := fun _ _ => norm_nonneg _
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    Finset.sum_nonneg fun j _ => hnn i j)).1 hw i (Finset.mem_univ _)
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn i j)).1 this j (Finset.mem_univ _)
  simpa using this

/-- Overlap lower bound. -/
def gapOvSet (μ : Measure Ω) (φ : V →ₗ[ℝ] (Ω → ℝ)) : Set V :=
  {v | (∀ w, 0 ≤ φ v w) ∧ AEStronglyMeasurable (φ v) μ ∧
    Integrable (fun w => Real.sqrt (φ v w)) μ ∧ 1 ≤ ∫ w, Real.sqrt (φ v w) ∂μ}

theorem gap_sqrt_comb {a b s t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t = 1) : s * Real.sqrt a + t * Real.sqrt b ≤ Real.sqrt (s * a + t * b) := by
  have h := gap_sqrt_concave (s := s) (t := t) ha hb hs ht hst
  exact h

theorem gapOvSet_convex (φ : V →ₗ[ℝ] (Ω → ℝ)) : Convex ℝ (gapOvSet μ φ) := by
  intro v hv v' hv' s t hs ht hst
  have hφ : ∀ w, φ (s • v + t • v') w = s * φ v w + t * φ v' w := by intro w; simp
  have h0 : ∀ w, 0 ≤ φ (s • v + t • v') w := fun w => by
    rw [hφ]; exact add_nonneg (mul_nonneg hs (hv.1 w)) (mul_nonneg ht (hv'.1 w))
  have hm : AEStronglyMeasurable (φ (s • v + t • v')) μ := by
    have : φ (s • v + t • v') = fun w => s * φ v w + t * φ v' w := funext hφ
    rw [this]
    exact (hv.2.1.const_mul s).add (hv'.2.1.const_mul t)
  have hi : Integrable (fun w => Real.sqrt (φ (s • v + t • v') w)) μ := by
    refine Integrable.mono' (hv.2.2.1.add hv'.2.2.1) (Real.continuous_sqrt.comp_aestronglyMeasurable hm)
      (Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), hφ]
    have hs1 : s ≤ 1 := by linarith
    have ht1 : t ≤ 1 := by linarith
    calc Real.sqrt (s * φ v w + t * φ v' w) ≤ Real.sqrt (φ v w + φ v' w) := by
          apply Real.sqrt_le_sqrt
          have e1 := mul_le_mul_of_nonneg_right hs1 (hv.1 w)
          have e2 := mul_le_mul_of_nonneg_right ht1 (hv'.1 w)
          rw [one_mul] at e1 e2
          linarith
      _ ≤ Real.sqrt (φ v w) + Real.sqrt (φ v' w) := by
          rw [Real.sqrt_le_left (by positivity)]
          nlinarith [Real.sq_sqrt (hv.1 w), Real.sq_sqrt (hv'.1 w), Real.sqrt_nonneg (φ v w),
            Real.sqrt_nonneg (φ v' w)]
  refine ⟨h0, hm, hi, ?_⟩
  calc (1 : ℝ) = s * 1 + t * 1 := by rw [mul_one, mul_one, hst]
    _ ≤ s * ∫ w, Real.sqrt (φ v w) ∂μ + t * ∫ w, Real.sqrt (φ v' w) ∂μ := by
        gcongr; exacts [hv.2.2.2, hv'.2.2.2]
    _ = ∫ w, (s * Real.sqrt (φ v w) + t * Real.sqrt (φ v' w)) ∂μ := by
        rw [integral_add (hv.2.2.1.const_mul s) (hv'.2.2.1.const_mul t), integral_const_mul,
          integral_const_mul]
    _ ≤ ∫ w, Real.sqrt (φ (s • v + t • v') w) ∂μ :=
        integral_mono ((hv.2.2.1.const_mul s).add (hv'.2.2.1.const_mul t)) hi fun w => by
          rw [hφ]; exact gap_sqrt_comb (hv.1 w) (hv'.1 w) hs ht hst

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Paper: e:overlap-lemma. Komlós combinations of Cesàro means of an `L¹`-bounded kernel
family converge in all coordinates almost everywhere. -/
theorem gap_komlos_cesaro (E : ℕ → GapV Ω d κ) (Bd : GapCoordIdx d κ → ℝ)
    (hB : ∀ k n, E n ∈ gapBnd μ (gapCoord k) (Bd k)) :
    ∃ G : ℕ → GapV Ω d κ, (∀ m, G m ∈ convexHull ℝ (gapCesaro E '' Ici m)) ∧
      ∀ᵐ z ∂μ, GapConv G z := by
  have hF : ∀ k N, gapCesaro E N ∈ gapBnd μ (gapCoord k) (Bd k) := fun k N =>
    gapCesaro_mem (gapBnd_convex _ _) fun n _ => hB k n
  obtain ⟨G, hG, hc⟩ := gap_komlos (μ := μ) gapCoord (gapCesaro E) Bd hF
  exact ⟨G, hG, ae_all_iff.2 hc⟩

theorem gap_delta_zero {v : GapV Ω d κ} (hD : v ∈ gapSetDelta) (z : Ω) :
    v.2 0 z = (Matrix.trace (v.1 0 0 z)).re := by
  have h := hD 0 z
  have h' : HasSum (fun b : κ → ℕ => ((0 : ℕ) : ℝ) ^ gapDeg b * (Matrix.trace (v.1 b b z)).re)
      ((Matrix.trace (v.1 0 0 z)).re) := by
    have hs := hasSum_single (f := fun b : κ → ℕ =>
      ((0 : ℕ) : ℝ) ^ gapDeg b * (Matrix.trace (v.1 b b z)).re) 0 (fun b hb => by
        have : gapDeg b ≠ 0 := by
          intro h0
          apply hb; funext i
          have := (Finset.sum_eq_zero_iff.1 h0) i (Finset.mem_univ _)
          simpa using this
        simp [zero_pow this])
    convert hs using 1
    simp [gapDeg]
  exact h.unique h'

theorem gap_tendsto_limC_mat {G : ℕ → GapV Ω d κ} {z : Ω} (hz : GapConv G z) (b b' : κ → ℕ) :
    Tendsto (fun m => (G m).1 b b' z) atTop (𝓝 (gapLimC G b b' z)) :=
  tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => gap_tendsto_limC hz b b' i j

end GelfondSarnak.Spectral
