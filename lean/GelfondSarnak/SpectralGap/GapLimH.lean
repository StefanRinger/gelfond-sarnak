import GelfondSarnak.SpectralGap.GapStage
import GelfondSarnak.SpectralGap.GapFamH3

/-!
# The limit `H` of the unstable family: preparations

Paper: e:overlap-lemma, e:invariant. The invariance defect `X ↦ X - θ⁻¹ P(B X B^*)` of the
zero block is linear; along the family of `H_n` it telescopes, so the Cesàro means have
defect `O(1/N)` in `L¹`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory Filter Topology Set Matrix
open scoped BigOperators ComplexConjugate ComplexOrder

variable {d : ℕ} (σ : Substitution (Fin d)) (hirr : IrreducibleIncidence σ) (hd : 2 ≤ d)

/-- The transfer of a matrix field by one level. -/
def gapTrH (θ : ℝ) (X : GapT d → Matrix (Fin d) (Fin d) ℂ) (w : GapT d) :
    Matrix (Fin d) (Fin d) ℂ :=
  θ⁻¹ • gapPn σ hirr hd 1 (fun u => additiveFourierProduct σ 1 u * X u *
    (additiveFourierProduct σ 1 u)ᴴ) w

theorem gapTrH_add (θ : ℝ) (X Y : GapT d → Matrix (Fin d) (Fin d) ℂ) (w : GapT d) :
    gapTrH σ hirr hd θ (X + Y) w = gapTrH σ hirr hd θ X w + gapTrH σ hirr hd θ Y w := by
  simp only [gapTrH, gapPn, gapFib, Pi.add_apply, Matrix.mul_add, Matrix.add_mul,
    Finset.sum_add_distrib, smul_add]

theorem gapTrH_smul (θ : ℝ) (c : ℝ) (X : GapT d → Matrix (Fin d) (Fin d) ℂ) (w : GapT d) :
    gapTrH σ hirr hd θ (c • X) w = c • gapTrH σ hirr hd θ X w := by
  simp only [gapTrH, gapPn, gapFib, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul,
    ← Finset.smul_sum]
  rw [smul_comm c, smul_comm c]

/-- The invariance defect of the zero block. -/
def gapLamH (θ : ℝ) : GapV (GapT d) d (GapU σ) →ₗ[ℝ] (GapT d → Matrix (Fin d) (Fin d) ℂ) where
  toFun v w := v.1 0 0 w - gapTrH σ hirr hd θ (v.1 0 0) w
  map_add' v v' := by
    funext w
    simp only [Prod.fst_add, Pi.add_apply]
    rw [gapTrH_add]; abel
  map_smul' c v := by
    funext w
    simp only [Prod.smul_fst, Pi.smul_apply, RingHom.id_apply]
    rw [gapTrH_smul, smul_sub]

theorem gapLamH_gapEH (θ : ℝ) (n : ℕ) :
    gapLamH σ hirr hd θ (gapEH σ hirr hd θ n) =
      (gapEH σ hirr hd θ n).1 0 0 - (gapEH σ hirr hd θ (n + 1)).1 0 0 := by
  funext w
  simp only [gapLamH, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, gapEH]
  rw [gapCH_succ]; rfl

theorem gapCH_entry_integrable (θ : ℝ) (hθ : 0 < θ) (n : ℕ) (i j : Fin d) :
    Integrable (fun w => gapCH σ hirr hd θ n 0 0 w i j) (letterTorusHaar d) :=
  Integrable.mono' (integrable_gapCH_trace σ hirr hd θ hθ n 0)
    (stronglyMeasurable_gapCH_entry σ hirr hd θ n 0 0 i j).aestronglyMeasurable
    (Eventually.of_forall fun w => (gapCH_entry_le σ hirr hd θ hθ n 0 0 i j w).trans
      (le_of_eq (by ring)))

theorem integral_gapCH_entries_le (θ : ℝ) (hθ : 0 < θ) (C : ℝ)
    (hC : ∀ n, gapLen σ n ≤ C * θ ^ n) (n : ℕ) :
    ∫ w, ∑ i, ∑ j, ‖gapCH σ hirr hd θ n 0 0 w i j‖ ∂letterTorusHaar d ≤
      (d : ℝ) ^ 2 * (C * gapWt (gapRH σ) (0 : GapU σ → ℕ) ^ 2) := by
  have hle : ∀ w, ∑ i, ∑ j, ‖gapCH σ hirr hd θ n 0 0 w i j‖ ≤
      (d : ℝ) ^ 2 * (Matrix.trace (gapCH σ hirr hd θ n 0 0 w)).re := by
    intro w
    calc ∑ i, ∑ j, ‖gapCH σ hirr hd θ n 0 0 w i j‖
        ≤ ∑ _i : Fin d, ∑ _j : Fin d, (Matrix.trace (gapCH σ hirr hd θ n 0 0 w)).re :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            (gapCH_entry_le σ hirr hd θ hθ n 0 0 i j w).trans (le_of_eq (by ring))
      _ = _ := by simp [Finset.card_univ]; ring
  have hi : Integrable (fun w => ∑ i, ∑ j, ‖gapCH σ hirr hd θ n 0 0 w i j‖)
      (letterTorusHaar d) := integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
    (gapCH_entry_integrable σ hirr hd θ hθ n i j).norm
  calc ∫ w, ∑ i, ∑ j, ‖gapCH σ hirr hd θ n 0 0 w i j‖ ∂letterTorusHaar d
      ≤ ∫ w, (d : ℝ) ^ 2 * (Matrix.trace (gapCH σ hirr hd θ n 0 0 w)).re ∂letterTorusHaar d :=
        integral_mono hi ((integrable_gapCH_trace σ hirr hd θ hθ n 0).const_mul _) hle
    _ = (d : ℝ) ^ 2 * ∫ w, (Matrix.trace (gapCH σ hirr hd θ n 0 0 w)).re ∂letterTorusHaar d :=
        integral_const_mul _ _
    _ ≤ _ := by gcongr; exact integral_gapCH_trace_le σ hirr hd θ hθ C hC n 0

/-- The Cesàro means have invariance defect `O(1/N)`. -/
theorem gapEH_cesaro_err (θ : ℝ) (hθ : 0 < θ) (C : ℝ) (hC : ∀ n, gapLen σ n ≤ C * θ ^ n)
    (N : ℕ) :
    gapCesaro (gapEH σ hirr hd θ) N ∈ gapErrSet (letterTorusHaar d) (gapLamH σ hirr hd θ)
      (2 * ((d : ℝ) ^ 2 * (C * gapWt (gapRH σ) (0 : GapU σ → ℕ) ^ 2)) / ((N : ℝ) + 1)) := by
  set e : ℕ → GapT d → Matrix (Fin d) (Fin d) ℂ := fun n => (gapEH σ hirr hd θ n).1 0 0
  have ht := gap_cesaro_telescope (gapLamH σ hirr hd θ) (gapEH σ hirr hd θ) e
    (gapLamH_gapEH σ hirr hd θ) N
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hent : ∀ w i j, gapLamH σ hirr hd θ (gapCesaro (gapEH σ hirr hd θ) N) w i j =
      ((((N : ℝ) + 1)⁻¹ : ℝ) : ℂ) * (e 0 w i j - e (N + 1) w i j) := by
    intro w i j; rw [ht]; simp [Complex.real_smul]
  have hei : ∀ n i j, Integrable (fun w => e n w i j) (letterTorusHaar d) := fun n i j =>
    gapCH_entry_integrable σ hirr hd θ hθ n i j
  have hsum : ∀ n, Integrable (fun w => ∑ i, ∑ j, ‖e n w i j‖) (letterTorusHaar d) :=
    fun n => integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
      (hei n i j).norm
  have hLi : ∀ i j, Integrable (fun w =>
      gapLamH σ hirr hd θ (gapCesaro (gapEH σ hirr hd θ) N) w i j) (letterTorusHaar d) := by
    intro i j; simp_rw [hent]; exact ((hei 0 i j).sub (hei (N + 1) i j)).const_mul _
  refine ⟨hLi, ?_⟩
  calc ∫ w, ∑ i, ∑ j, ‖gapLamH σ hirr hd θ (gapCesaro (gapEH σ hirr hd θ) N) w i j‖
        ∂letterTorusHaar d
      ≤ ∫ w, ((N : ℝ) + 1)⁻¹ * (∑ i, ∑ j, ‖e 0 w i j‖ + ∑ i, ∑ j, ‖e (N + 1) w i j‖)
          ∂letterTorusHaar d := by
        refine integral_mono (integrable_finset_sum _ fun i _ => integrable_finset_sum _
          fun j _ => (hLi i j).norm) (((hsum 0).add (hsum (N + 1))).const_mul _) fun w => ?_
        simp only [hent, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hN.le),
          ← Finset.mul_sum, ← Finset.sum_add_distrib]
        gcongr with i _ j _
        exact norm_sub_le _ _
    _ = ((N : ℝ) + 1)⁻¹ * ((∫ w, ∑ i, ∑ j, ‖e 0 w i j‖ ∂letterTorusHaar d) +
          ∫ w, ∑ i, ∑ j, ‖e (N + 1) w i j‖ ∂letterTorusHaar d) := by
        rw [integral_const_mul, integral_add (hsum 0) (hsum (N + 1))]
    _ ≤ ((N : ℝ) + 1)⁻¹ * ((d : ℝ) ^ 2 * (C * gapWt (gapRH σ) (0 : GapU σ → ℕ) ^ 2) +
          (d : ℝ) ^ 2 * (C * gapWt (gapRH σ) (0 : GapU σ → ℕ) ^ 2)) := by
        gcongr
        · exact integral_gapCH_entries_le σ hirr hd θ hθ C hC 0
        · exact integral_gapCH_entries_le σ hirr hd θ hθ C hC (N + 1)
    _ = _ := by field_simp; ring

theorem gapMatPSD_one : GapMatPSD (1 : Matrix (Fin d) (Fin d) ℂ) := by
  refine ⟨isHermitian_one, fun x => ?_⟩
  rw [one_mulVec]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ => by rw [Complex.conj_mul']; norm_cast; positivity

theorem gapMatPSD_gapKl (θ : ℝ) (hθ : 0 < θ) (l : ℕ) (w : GapT d) :
    GapMatPSD (gapKl σ θ l w) := by
  have h := gapMatPSD_conj 1 (additiveFourierProduct σ l w) gapMatPSD_one
  rw [Matrix.mul_one] at h
  exact gapMatPSD_smul h (by positivity)

theorem continuous_gapKl_trace (θ : ℝ) (l : ℕ) :
    Continuous fun w => (Matrix.trace (gapKl σ θ l w)).re := by
  simp only [gapKl, Matrix.trace_smul, Complex.smul_re, gapF2_eq_trace', smul_eq_mul]
  exact continuous_const.mul (continuous_gapF2_product σ l)

end GelfondSarnak.Spectral
