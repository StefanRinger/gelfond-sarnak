import GelfondSarnak.LocalLaws.BlockCubeTwoB
import GelfondSarnak.PisotNumeration.COstKRedA

/-!
# Block cube: from order one to order two

Paper, Appendix `pisot-laws.tex`, proof of Lemma `cllt:blockcube`: the cube of order one
`𝒜₁(c) = ∫_x |I_c(x)|`, `I_c(x) = ∫_y B_c(y) 𝒞B_c(y + x)`, is bounded by the cube of order two
`∫_x |I_c(x)|² = ∫_{𝕋³} G_c` (Cauchy-Schwarz, here in the form `t ≤ t²/(2ε) + ε/2`).

* `bcI`, `bcA1`: the inner integral and the cube of order one;
* `bc_cube3_eq`: `∫_{𝕋³} G_c = ∫_x |I_c(x)|²`;
* `bc_A1_le`: `𝒜₁(c) ≤ |∫ G_c| / (2ε) + ε/2`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.PisotNumeration ComplexConjugate
open scoped goldenRatio

local notation "λI" => COst.costkLam

/-- The inner integral `I_c(x) = ∫_y B_c(y) 𝒞B_c(y + x)`. -/
def bcI {ι : Type*} [Fintype ι] (m : ℕ) (F : (Fin m → ℕ) → ℤ) (W : ℕ) (θ : ι → ℝ)
    (b : ι → (Fin m → ℕ) → (Fin m → ℕ) → ℂ) (c : ι → ℝ) (x : ℝ) : ℂ :=
  ∫ y in Set.Ico (0 : ℝ) 1, bcB m F W θ b c y * conj (bcB m F W θ b c (y + x))

/-- The cube of order one `𝒜₁(c) = ∫_x |I_c(x)|`. -/
def bcA1 {ι : Type*} [Fintype ι] (m : ℕ) (F : (Fin m → ℕ) → ℤ) (W : ℕ) (θ : ι → ℝ)
    (b : ι → (Fin m → ℕ) → (Fin m → ℕ) → ℂ) (c : ι → ℝ) : ℝ :=
  ∫ x in Set.Ico (0 : ℝ) 1, ‖bcI m F W θ b c x‖

section General

variable {ι : Type*} [Fintype ι] (m : ℕ) (F : (Fin m → ℕ) → ℤ) (W : ℕ) (θ : ι → ℝ)
  (b : ι → (Fin m → ℕ) → (Fin m → ℕ) → ℂ)

lemma bc_vol_Ico : (volume : Measure ℝ).real (Set.Ico (0 : ℝ) 1) = 1 := by
  simp [Measure.real]

lemma bc_f_measurable {α : Type*} [MeasurableSpace α] {cf : α → ι → ℝ} (hc : Measurable cf) :
    Measurable fun q : (α × ℝ) × ℝ =>
      bcB m F W θ b (cf q.1.1) q.2 * conj (bcB m F W θ b (cf q.1.1) (q.2 + q.1.2)) := by
  have hc' : Measurable fun q : (α × ℝ) × ℝ => cf q.1.1 := hc.comp (measurable_fst.comp measurable_fst)
  exact (bc_B_measurable_comp m F W θ b hc' measurable_snd).mul
    (Complex.continuous_conj.measurable.comp (bc_B_measurable_comp m F W θ b hc'
      (measurable_snd.add (measurable_snd.comp measurable_fst))))

lemma bc_I_measurable {α : Type*} [MeasurableSpace α] {cf : α → ι → ℝ} (hc : Measurable cf) :
    Measurable fun q : α × ℝ => bcI m F W θ b (cf q.1) q.2 :=
  ((bc_f_measurable m F W θ b hc).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1))).measurable

lemma bc_I_measurable_c (c : ι → ℝ) : Measurable fun x => bcI m F W θ b c x := by
  have hf : Measurable fun q : ℝ × ℝ =>
      bcB m F W θ b c q.2 * conj (bcB m F W θ b c (q.2 + q.1)) :=
    (bc_B_measurable_comp m F W θ b (cf := fun _ : ℝ × ℝ => c) measurable_const
      measurable_snd).mul (Complex.continuous_conj.measurable.comp
        (bc_B_measurable_comp m F W θ b (cf := fun _ : ℝ × ℝ => c) measurable_const
          (measurable_snd.add measurable_fst)))
  exact (hf.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1))).measurable

lemma bc_I_norm (hb : ∀ i v v', ‖b i v v'‖ ≤ 1) (c : ι → ℝ) (x : ℝ) :
    ‖bcI m F W θ b c x‖ ≤ 1 := by
  unfold bcI
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Ico (0 : ℝ) 1) (C := 1)
    (f := fun y => bcB m F W θ b c y * conj (bcB m F W θ b c (y + x)))
    (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top) (fun y _ => by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_one₀ (bc_B_norm m F W θ b hb c y) (norm_nonneg _)
        (bc_B_norm m F W θ b hb c _))
  rwa [bc_vol_Ico, one_mul] at this

lemma bc_A1_measurable {α : Type*} [MeasurableSpace α] {cf : α → ι → ℝ} (hc : Measurable cf) :
    Measurable fun a : α => bcA1 m F W θ b (cf a) :=
  ((bc_I_measurable m F W θ b hc).norm.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1))).measurable

lemma bc_A1_nonneg (c : ι → ℝ) : 0 ≤ bcA1 m F W θ b c :=
  integral_nonneg fun _ => norm_nonneg _

lemma bc_A1_le_one (hb : ∀ i v v', ‖b i v v'‖ ≤ 1) (c : ι → ℝ) : bcA1 m F W θ b c ≤ 1 := by
  unfold bcA1
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Ico (0 : ℝ) 1) (C := 1)
    (f := fun x => (‖bcI m F W θ b c x‖ : ℝ))
    (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top) (fun x _ => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact bc_I_norm m F W θ b hb c x)
  rw [bc_vol_Ico, one_mul] at this
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ this)

/-- Paper: cllt:blockcube. `∫_{𝕋³} G_c = ∫_x |I_c(x)|²`. -/
theorem bc_cube3_eq (hb : ∀ i v v', ‖b i v v'‖ ≤ 1) (c : ι → ℝ) :
    ∫ u in fibCube 3, bcG m F W θ b c u =
      ((∫ x in Set.Ico (0 : ℝ) 1, ‖bcI m F W θ b c x‖ ^ 2 : ℝ) : ℂ) := by
  have hres : (volume : Measure (Fin 3 → ℝ)).restrict (fibCube 3) = Measure.pi fun _ => λI := by
    unfold fibCube; rw [volume_pi, Measure.restrict_pi_pi]
  rw [hres]
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin 3 => λI) 0
  rw [← (MeasurePreserving.symm _ hmp).integral_comp' (bcG m F W θ b c)]
  have hGm : Measurable (bcG m F W θ b c) :=
    bc_G_measurable_comp m F W θ b (cf := fun u : Fin 3 → ℝ => c) measurable_const measurable_id
  have hint : Integrable (fun q => bcG m F W θ b c
      ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm q)) (λI.prod (Measure.pi fun _ => λI)) :=
    Integrable.of_bound (hGm.comp (MeasurableEquiv.measurable _)).aestronglyMeasurable 1
      (ae_of_all _ fun q => bc_G_norm m F W θ b hb c _)
  rw [integral_prod _ hint, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero]
  change ∫ v, bcG m F W θ b c (Fin.cons x v : Fin 3 → ℝ) ∂(Measure.pi fun _ : Fin 2 => λI) = _
  set f : ℝ → ℂ := fun y => bcB m F W θ b c y * conj (bcB m F W θ b c (y + x)) with hf
  have hG : ∀ v : Fin 2 → ℝ, bcG m F W θ b c (Fin.cons x v : Fin 3 → ℝ) =
      f (MeasurableEquiv.finTwoArrow v).1 * conj (f (MeasurableEquiv.finTwoArrow v).2) := by
    intro v
    simp only [MeasurableEquiv.finTwoArrow_apply, hf, map_mul, Complex.conj_conj]
    unfold bcG
    have e0 : (Fin.cons x v : Fin 3 → ℝ) 0 = x := rfl
    have e1 : (Fin.cons x v : Fin 3 → ℝ) 1 = v 0 := rfl
    have e2 : (Fin.cons x v : Fin 3 → ℝ) 2 = v 1 := rfl
    rw [e0, e1, e2]
    ring
  simp only [hG]
  rw [(measurePreserving_finTwoArrow λI).integral_comp'
    (fun q : ℝ × ℝ => f q.1 * conj (f q.2))]
  have hpm := integral_prod_mul (μ := λI) (ν := λI) (L := ℂ) f (fun t => conj (f t))
  rw [hpm, integral_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rfl

/-- Paper: cllt:blockcube. `𝒜₁(c) ≤ |∫ G_c| / (2ε) + ε/2`. -/
theorem bc_A1_le (hb : ∀ i v v', ‖b i v v'‖ ≤ 1) (c : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    bcA1 m F W θ b c ≤ ‖∫ u in fibCube 3, bcG m F W θ b c u‖ / (2 * ε) + ε / 2 := by
  have hQ0 : 0 ≤ ∫ x in Set.Ico (0 : ℝ) 1, ‖bcI m F W θ b c x‖ ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  rw [bc_cube3_eq m F W θ b hb c, Complex.norm_real, Real.norm_of_nonneg hQ0]
  have hIm : Measurable fun x => bcI m F W θ b c x := bc_I_measurable_c m F W θ b c
  have hfin : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩
  have i1 : Integrable (fun x => ‖bcI m F W θ b c x‖)
      ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) :=
    Integrable.of_bound hIm.norm.aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact bc_I_norm m F W θ b hb c x)
  have i2 : Integrable (fun x => ‖bcI m F W θ b c x‖ ^ 2)
      ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) :=
    Integrable.of_bound (hIm.norm.pow_const 2).aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have := bc_I_norm m F W θ b hb c x
      have h0 := norm_nonneg (bcI m F W θ b c x)
      nlinarith)
  unfold bcA1
  calc ∫ x in Set.Ico (0 : ℝ) 1, ‖bcI m F W θ b c x‖
      ≤ ∫ x in Set.Ico (0 : ℝ) 1, (‖bcI m F W θ b c x‖ ^ 2 / (2 * ε) + ε / 2) := by
        refine integral_mono i1 ((i2.div_const _).add (integrable_const _)) fun x => ?_
        have h0 := norm_nonneg (bcI m F W θ b c x)
        show ‖bcI m F W θ b c x‖ ≤ ‖bcI m F W θ b c x‖ ^ 2 / (2 * ε) + ε / 2
        rw [div_add_div _ _ (by positivity) (by norm_num), le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (‖bcI m F W θ b c x‖ - ε)]
    _ = (∫ x in Set.Ico (0 : ℝ) 1, ‖bcI m F W θ b c x‖ ^ 2) / (2 * ε) + ε / 2 := by
        rw [integral_add (i2.div_const _) (integrable_const _), integral_div, integral_const,
          measureReal_restrict_apply_univ, bc_vol_Ico, one_smul]

end General

end GelfondSarnak.LocalLaws
