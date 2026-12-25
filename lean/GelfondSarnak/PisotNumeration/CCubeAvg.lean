import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Averaging over Haar-preserving changes of the base (`c:cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:cube`: "Averaging over all subsets of the
involutions bounds the absolute integral by the integral of `∏ |cos(πmθ₀)|`."

Abstract form: let `σ_v` (`v` in a finite set) be measure-preserving maps and `φ_v` bounded
measurable phases with `G ∘ σ_v = G · φ_v` a.e. and `φ_v ∘ σ_w = φ_v` a.e. for `v ≠ w`. Then
`∫ G = ∫ G ∏_v (1 + φ_v)/2`, hence `|∫ G| ≤ ∫ ∏_v |1 + φ_v|/2` when `|G| ≤ 1`.
(Neither commutation nor the involution property is needed for this inequality; they are used
to build the `σ_v` as measure-preserving maps.)
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {ι : Type*}

omit [IsFiniteMeasure μ] in
theorem ccube_integral_comp_mp {σ : X → X} (hσ : MeasurePreserving σ μ μ) {H : X → ℂ}
    (hH : Measurable H) : ∫ x, H (σ x) ∂μ = ∫ x, H x ∂μ := by
  rw [← integral_map hσ.aemeasurable hH.aestronglyMeasurable, hσ.map_eq]

theorem ccube_integrable_of_bound {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {H : X → E} (hH : Measurable H) {B : ℝ}
    (hB : ∀ x, ‖H x‖ ≤ B) : Integrable H μ :=
  Integrable.of_bound hH.aestronglyMeasurable B (Filter.Eventually.of_forall hB)

/-- The averaging identity `∫ G = ∫ G ∏_{v ∈ s} (1 + φ_v)/2`. -/
theorem ccube_avg_eq (G : X → ℂ) (hG : Measurable G) {BG : ℝ} (hG1 : ∀ x, ‖G x‖ ≤ BG)
    (σ : ι → X → X) (hσ : ∀ v, MeasurePreserving (σ v) μ μ)
    (φ : ι → X → ℂ) (hφ : ∀ v, Measurable (φ v)) (hφ1 : ∀ v x, ‖φ v x‖ ≤ 1)
    (hphase : ∀ v, (fun x => G (σ v x)) =ᵐ[μ] fun x => G x * φ v x)
    (hinv : ∀ v w, v ≠ w → (fun x => φ v (σ w x)) =ᵐ[μ] φ v) (s : Finset ι) :
    ∫ x, G x ∂μ = ∫ x, G x * ∏ v ∈ s, (1 + φ v x) / 2 ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert w s hw ih =>
    rw [ih]
    set H : X → ℂ := fun x => G x * ∏ v ∈ s, (1 + φ v x) / 2 with hHdef
    have hHm : Measurable H :=
      hG.mul (Finset.measurable_prod _ fun v _ =>
        ((measurable_const.add (hφ v)).div_const _))
    have hHb : ∀ x, ‖H x‖ ≤ BG := by
      intro x
      simp only [hHdef, norm_mul, norm_prod]
      have : ∏ v ∈ s, ‖(1 + φ v x) / 2‖ ≤ 1 := by
        apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
        intro v _
        rw [norm_div, Complex.norm_two]
        have := norm_add_le (1 : ℂ) (φ v x)
        rw [norm_one] at this
        linarith [hφ1 v x]
      calc ‖G x‖ * ∏ v ∈ s, ‖(1 + φ v x) / 2‖ ≤ ‖G x‖ * 1 :=
            mul_le_mul_of_nonneg_left this (norm_nonneg _)
        _ ≤ BG := by rw [mul_one]; exact hG1 x
    have hcomp : (fun x => H (σ w x)) =ᵐ[μ] fun x => H x * φ w x := by
      have hall : ∀ᵐ x ∂μ, ∀ v ∈ s, φ v (σ w x) = φ v x := by
        rw [Filter.eventually_all_finset]
        intro v hv
        exact hinv v w (fun h => hw (h ▸ hv))
      filter_upwards [hphase w, hall] with x h1 h2
      simp only [hHdef]
      rw [h1, Finset.prod_congr rfl fun v hv => by rw [h2 v hv]]
      ring
    have hint := ccube_integral_comp_mp (hσ w) hHm
    rw [integral_congr_ae hcomp] at hint
    have hI1 := ccube_integrable_of_bound (μ := μ) hHm hHb
    have hI2 : Integrable (fun x => H x * φ w x) μ :=
      ccube_integrable_of_bound (hHm.mul (hφ w)) (B := BG) fun x => by
        rw [norm_mul]
        calc ‖H x‖ * ‖φ w x‖ ≤ BG * 1 :=
              mul_le_mul (hHb x) (hφ1 w x) (norm_nonneg _) ((norm_nonneg _).trans (hHb x))
          _ = BG := mul_one _
    have e1 : ∫ x, G x * ∏ v ∈ insert w s, (1 + φ v x) / 2 ∂μ =
        ∫ x, (H x + H x * φ w x) / 2 ∂μ := by
      congr 1
      ext x
      rw [Finset.prod_insert hw]
      simp only [hHdef]
      ring
    rw [e1, integral_div, integral_add hI1 hI2, hint]
    ring

/-- The averaging bound `|∫ G| ≤ ∫ ∏_v |1 + φ_v|/2` for `|G| ≤ 1`. -/
theorem ccube_avg_le [Fintype ι] (G : X → ℂ) (hG : Measurable G) (hG1 : ∀ x, ‖G x‖ ≤ 1)
    (σ : ι → X → X) (hσ : ∀ v, MeasurePreserving (σ v) μ μ)
    (φ : ι → X → ℂ) (hφ : ∀ v, Measurable (φ v)) (hφ1 : ∀ v x, ‖φ v x‖ ≤ 1)
    (hphase : ∀ v, (fun x => G (σ v x)) =ᵐ[μ] fun x => G x * φ v x)
    (hinv : ∀ v w, v ≠ w → (fun x => φ v (σ w x)) =ᵐ[μ] φ v) :
    ‖∫ x, G x ∂μ‖ ≤ ∫ x, ∏ v, ‖1 + φ v x‖ / 2 ∂μ := by
  rw [ccube_avg_eq G hG hG1 σ hσ φ hφ hφ1 hphase hinv Finset.univ]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ (Filter.Eventually.of_forall
      fun x => ?_))
  · refine ccube_integrable_of_bound (H := fun x => ∏ v, ‖1 + φ v x‖ / 2)
      (Finset.measurable_prod _ fun v _ =>
      ((measurable_const.add (hφ v)).norm.div_const _)) (B := 1) fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ => by positivity)]
    apply Finset.prod_le_one₀ (fun _ _ => by positivity)
    intro v _
    have := norm_add_le (1 : ℂ) (φ v x)
    rw [norm_one] at this
    linarith [hφ1 v x]
  · simp only
    rw [norm_mul, norm_prod]
    calc ‖G x‖ * ∏ v, ‖(1 + φ v x) / 2‖ ≤ 1 * ∏ v, ‖(1 + φ v x) / 2‖ :=
          mul_le_mul_of_nonneg_right (hG1 x) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      _ = ∏ v, ‖1 + φ v x‖ / 2 := by
          rw [one_mul]
          refine Finset.prod_congr rfl fun v _ => ?_
          rw [norm_div, Complex.norm_two]

end GelfondSarnak.PisotNumeration
