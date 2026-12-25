import GelfondSarnak.SpectralGap.GapLimH2
import GelfondSarnak.SpectralGap.GapFamK2

/-!
# The limit `K` of the stable family: preparations

Paper: e:overlap-lemma, e:invariant. The stable invariance defect
`X ↦ X - θ⁻¹ B^* (X ∘ M) B` telescopes along the family of `K_n`, so the Cesàro means have
defect `O(1/N)` in `L¹`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory Filter Topology Set Matrix
open scoped BigOperators ComplexConjugate ComplexOrder

variable {d : ℕ} (σ : Substitution (Fin d))

/-- The transfer of a matrix field for the stable side. -/
def gapTrK (θ : ℝ) (X : GapT d → Matrix (Fin d) (Fin d) ℂ) (z : GapT d) :
    Matrix (Fin d) (Fin d) ℂ :=
  θ⁻¹ • ((additiveFourierProduct σ 1 z)ᴴ * X (incidenceTorusAction σ z) *
    additiveFourierProduct σ 1 z)

/-- The invariance defect of the stable zero block. -/
def gapLamK (θ : ℝ) : GapV (GapT d) d (GapS σ) →ₗ[ℝ] (GapT d → Matrix (Fin d) (Fin d) ℂ) where
  toFun v z := v.1 0 0 z - gapTrK σ θ (v.1 0 0) z
  map_add' v v' := by
    funext z
    simp only [gapTrK, Prod.fst_add, Pi.add_apply, Matrix.mul_add, Matrix.add_mul, smul_add]
    abel
  map_smul' c v := by
    funext z
    simp only [gapTrK, Prod.smul_fst, Pi.smul_apply, RingHom.id_apply, Matrix.mul_smul,
      Matrix.smul_mul, smul_sub]
    rw [smul_comm c θ⁻¹]

theorem gapLamK_gapEK (θ : ℝ) (n : ℕ) :
    gapLamK σ θ (gapEK σ θ n) = (gapEK σ θ n).1 0 0 - (gapEK σ θ (n + 1)).1 0 0 := by
  funext z
  simp only [gapLamK, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, gapEK]
  rw [gapCK_succ]; rfl

theorem gapCK_entry_le' (θ : ℝ) (hθ : 0 < θ) (n : ℕ) (i j : Fin d) (z : GapT d) :
    ‖gapCK σ θ n 0 0 z i j‖ ≤ (Matrix.trace (gapCK σ θ n 0 0 z)).re := by
  have h := gap_entry_le (v := gapEK σ θ n) (gapCK_psd σ θ hθ n) z 0 0 i j
  refine h.trans (le_of_eq ?_)
  simp only [gapEK]
  exact Real.sqrt_mul_self (gapCK_trace_nonneg σ θ hθ n 0 z)

theorem integral_gapCK_entries_le (θ : ℝ) (hθ : 0 < θ) (C : ℝ)
    (hC : ∀ n, gapLen σ n ≤ C * θ ^ n) (n : ℕ) :
    ∫ w, ∑ i, ∑ j, ‖gapCK σ θ n 0 0 w i j‖ ∂letterTorusHaar d ≤
      (d : ℝ) ^ 2 * (C * gapWt (gapRK σ) (0 : GapS σ → ℕ) ^ 2) := by
  have hle : ∀ w, ∑ i, ∑ j, ‖gapCK σ θ n 0 0 w i j‖ ≤
      (d : ℝ) ^ 2 * (Matrix.trace (gapCK σ θ n 0 0 w)).re := by
    intro w
    calc ∑ i, ∑ j, ‖gapCK σ θ n 0 0 w i j‖
        ≤ ∑ _i : Fin d, ∑ _j : Fin d, (Matrix.trace (gapCK σ θ n 0 0 w)).re :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            gapCK_entry_le' σ θ hθ n i j w
      _ = _ := by simp [Finset.card_univ]; ring
  have hi : Integrable (fun w => ∑ i, ∑ j, ‖gapCK σ θ n 0 0 w i j‖) (letterTorusHaar d) :=
    gap_integrable_cont (continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
      (continuous_gapCK_entry σ θ n 0 0 i j).norm)
  calc ∫ w, ∑ i, ∑ j, ‖gapCK σ θ n 0 0 w i j‖ ∂letterTorusHaar d
      ≤ ∫ w, (d : ℝ) ^ 2 * (Matrix.trace (gapCK σ θ n 0 0 w)).re ∂letterTorusHaar d :=
        integral_mono hi ((gap_integrable_cont (continuous_gapCK_trace σ θ n 0)).const_mul _) hle
    _ = (d : ℝ) ^ 2 * ∫ w, (Matrix.trace (gapCK σ θ n 0 0 w)).re ∂letterTorusHaar d :=
        integral_const_mul _ _
    _ ≤ _ := by gcongr; exact integral_gapCK_trace_le σ θ hθ C hC n 0

/-- The Cesàro means have stable invariance defect `O(1/N)`. -/
theorem gapEK_cesaro_err (θ : ℝ) (hθ : 0 < θ) (C : ℝ) (hC : ∀ n, gapLen σ n ≤ C * θ ^ n)
    (N : ℕ) :
    gapCesaro (gapEK σ θ) N ∈ gapErrSet (letterTorusHaar d) (gapLamK σ θ)
      (2 * ((d : ℝ) ^ 2 * (C * gapWt (gapRK σ) (0 : GapS σ → ℕ) ^ 2)) / ((N : ℝ) + 1)) := by
  set e : ℕ → GapT d → Matrix (Fin d) (Fin d) ℂ := fun n => (gapEK σ θ n).1 0 0
  have ht := gap_cesaro_telescope (gapLamK σ θ) (gapEK σ θ) e (gapLamK_gapEK σ θ) N
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hent : ∀ w i j, gapLamK σ θ (gapCesaro (gapEK σ θ) N) w i j =
      ((((N : ℝ) + 1)⁻¹ : ℝ) : ℂ) * (e 0 w i j - e (N + 1) w i j) := by
    intro w i j; rw [ht]; simp [Complex.real_smul]
  have hei : ∀ n i j, Integrable (fun w => e n w i j) (letterTorusHaar d) := fun n i j =>
    Integrable.mono' (gap_integrable_cont (continuous_gapCK_trace σ θ n 0))
      (continuous_gapCK_entry σ θ n 0 0 i j).aestronglyMeasurable
      (Eventually.of_forall fun w => gapCK_entry_le' σ θ hθ n i j w)
  have hsum : ∀ n, Integrable (fun w => ∑ i, ∑ j, ‖e n w i j‖) (letterTorusHaar d) :=
    fun n => integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
      (hei n i j).norm
  have hLi : ∀ i j, Integrable (fun w =>
      gapLamK σ θ (gapCesaro (gapEK σ θ) N) w i j) (letterTorusHaar d) := by
    intro i j; simp_rw [hent]; exact ((hei 0 i j).sub (hei (N + 1) i j)).const_mul _
  refine ⟨hLi, ?_⟩
  calc ∫ w, ∑ i, ∑ j, ‖gapLamK σ θ (gapCesaro (gapEK σ θ) N) w i j‖ ∂letterTorusHaar d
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
    _ ≤ ((N : ℝ) + 1)⁻¹ * ((d : ℝ) ^ 2 * (C * gapWt (gapRK σ) (0 : GapS σ → ℕ) ^ 2) +
          (d : ℝ) ^ 2 * (C * gapWt (gapRK σ) (0 : GapS σ → ℕ) ^ 2)) := by
        gcongr
        · exact integral_gapCK_entries_le σ θ hθ C hC 0
        · exact integral_gapCK_entries_le σ θ hθ C hC (N + 1)
    _ = _ := by field_simp; ring

/-- The overlap functional against a fixed field `H`. -/
def gapOvK (Hf : GapT d → Matrix (Fin d) (Fin d) ℂ) :
    GapV (GapT d) d (GapS σ) →ₗ[ℝ] (GapT d → ℝ) where
  toFun v w := (Matrix.trace (Hf w * v.1 0 0 w)).re
  map_add' v v' := by funext w; simp [Matrix.mul_add, Matrix.trace_add]
  map_smul' c v := by funext w; simp [Matrix.mul_smul, Matrix.trace_smul]

theorem gap_aesm_trace_mul {μ : Measure (GapT d)} {X Y : GapT d → Matrix (Fin d) (Fin d) ℂ}
    (hX : ∀ i j, AEStronglyMeasurable (fun w => X w i j) μ)
    (hY : ∀ i j, AEStronglyMeasurable (fun w => Y w i j) μ) :
    AEStronglyMeasurable (fun w => (Matrix.trace (X w * Y w)).re) μ := by
  have : (fun w => (Matrix.trace (X w * Y w)).re) =
      fun w => (∑ i, ∑ j, X w i j * Y w j i).re := by
    funext w; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [this]
  refine Complex.continuous_re.comp_aestronglyMeasurable ?_
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    Finset.aestronglyMeasurable_fun_sum _ fun j _ => (hX i j).mul (hY j i)

theorem gapCK_zero_eq_gapKl (θ : ℝ) (l : ℕ) (w : GapT d) :
    gapCK σ θ l 0 0 w = gapKl σ θ l w := by
  simp only [gapCK, gapYK, gapTay_zero, gapKl]

theorem gap_tendsto_trace_mul_left {X : ℕ → Matrix (Fin d) (Fin d) ℂ}
    {Y K : Matrix (Fin d) (Fin d) ℂ} (h : Tendsto X atTop (𝓝 Y)) :
    Tendsto (fun m => (Matrix.trace (K * X m)).re) atTop (𝓝 (Matrix.trace (K * Y)).re) := by
  have hc : Continuous fun Z : Matrix (Fin d) (Fin d) ℂ => (Matrix.trace (K * Z)).re :=
    Complex.continuous_re.comp ((continuous_const.matrix_mul continuous_id).matrix_trace)
  exact (hc.tendsto Y).comp h

end GelfondSarnak.Spectral
