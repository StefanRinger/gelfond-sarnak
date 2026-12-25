import GelfondSarnak.LocalLaws.MixedGauss

/-!
# Mixed laws: the comparison model as a probability measure

The comparison model `𝔼₀` of Lemma `cllt:jointmom` (`mixedModelMean`, `mixedModelMeanC`) is the
expectation for the probability measure on words `w ∈ {0,1}^{H+1}` with the Haar circle law
(`cllt:fibonacci-chain`, first digit zero) times the uniform law on `[q]^J`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration MeasureTheory
open scoped BigOperators

/-! ## The golden chain is a probability law -/

/-- The weight of a word without the initial condition. -/
def goldenPathW (H : ℕ) (w : Fin (H + 1) → Bool) : ℝ :=
  ∏ k : Fin H, goldenTrans (w k.castSucc) (w k.succ)

theorem goldenTrans_nonneg (a b : Bool) : 0 ≤ goldenTrans a b := by
  have := mixedPhi_pos
  cases a <;> cases b <;> simp [goldenTrans] <;> positivity

theorem goldenTrans_row (a : Bool) : goldenTrans a false + goldenTrans a true = 1 := by
  cases a
  · simp only [goldenTrans]
    have h := mixedPhi_sq
    have hp := mixedPhi_pos
    field_simp
    nlinarith
  · simp [goldenTrans]

theorem goldenPathW_nonneg (H : ℕ) (w : Fin (H + 1) → Bool) : 0 ≤ goldenPathW H w :=
  Finset.prod_nonneg fun k _ => goldenTrans_nonneg _ _

theorem goldenPathW_cons (H : ℕ) (b : Bool) (w : Fin (H + 1) → Bool) :
    goldenPathW (H + 1) (Fin.cons b w) = goldenTrans b (w 0) * goldenPathW H w := by
  unfold goldenPathW
  rw [Fin.prod_univ_succ]
  congr 1

theorem sum_cons {H : ℕ} (F : (Fin (H + 2) → Bool) → ℝ) :
    ∑ w : Fin (H + 2) → Bool, F w = ∑ b : Bool, ∑ w : Fin (H + 1) → Bool, F (Fin.cons b w) := by
  rw [← (Fin.consEquiv (fun _ : Fin (H + 2) => Bool)).sum_comp, Fintype.sum_prod_type]
  rfl

/-- Paths from a fixed initial digit have total weight one. -/
theorem goldenPathW_sum (H : ℕ) (b : Bool) :
    ∑ w : Fin (H + 1) → Bool, (if w 0 = b then goldenPathW H w else 0) = 1 := by
  induction H generalizing b with
  | zero =>
    rw [← (Fin.consEquiv (fun _ : Fin 1 => Bool)).sum_comp, Fintype.sum_prod_type]
    simp [Fin.consEquiv, goldenPathW]
  | succ H ih =>
    rw [sum_cons]
    simp only [Fin.cons_zero, goldenPathW_cons]
    rw [Finset.sum_eq_single b (fun b' _ hb' => by simp [hb'])
      (fun h => absurd (Finset.mem_univ b) h)]
    simp only [if_true]
    have hsplit : ∀ w : Fin (H + 1) → Bool, goldenTrans b (w 0) * goldenPathW H w =
        goldenTrans b false * (if w 0 = false then goldenPathW H w else 0) +
        goldenTrans b true * (if w 0 = true then goldenPathW H w else 0) := by
      intro w
      cases h : w 0 <;> simp
    rw [Finset.sum_congr rfl (fun w _ => hsplit w), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ih false, ih true, mul_one, mul_one, goldenTrans_row]

theorem goldenWordProb_eq (H : ℕ) (w : Fin (H + 1) → Bool) :
    goldenWordProb H w = if w 0 = false then goldenPathW H w else 0 := by
  unfold goldenWordProb goldenPathW
  split_ifs <;> simp

theorem goldenWordProb_nonneg (H : ℕ) (w : Fin (H + 1) → Bool) : 0 ≤ goldenWordProb H w := by
  rw [goldenWordProb_eq]; split_ifs
  · exact goldenPathW_nonneg H w
  · exact le_rfl

theorem goldenWordProb_sum (H : ℕ) : ∑ w : Fin (H + 1) → Bool, goldenWordProb H w = 1 := by
  simp_rw [goldenWordProb_eq]; exact goldenPathW_sum H false

/-! ## The model measure -/

/-- The model space: circle words and ordinary digit strings. -/
abbrev MixedModelSpace (q H J : ℕ) := (Fin (H + 1) → Bool) × (Fin J → Fin q)

/-- The model weight. -/
def mixedModelWeight (q H J : ℕ) (ω : MixedModelSpace q H J) : ℝ :=
  goldenWordProb H ω.1 * ((q : ℝ) ^ J)⁻¹

/-- The digit functions of a model point. -/
def mixedModelDigitsZ {q H J : ℕ} (ω : MixedModelSpace q H J) : ℕ → ℕ := goldenWordDigit ω.1

def mixedModelDigitsQ {q H J : ℕ} (ω : MixedModelSpace q H J) : ℕ → ℕ :=
  fun j => if h : j < J then ((ω.2 ⟨j, h⟩ : Fin q) : ℕ) else 0

/-- The model probability measure. -/
def mixedModelMeasure (q H J : ℕ) : Measure (MixedModelSpace q H J) :=
  ∑ ω : MixedModelSpace q H J, ENNReal.ofReal (mixedModelWeight q H J ω) • Measure.dirac ω

theorem mixedModelWeight_nonneg (q H J : ℕ) (ω : MixedModelSpace q H J) :
    0 ≤ mixedModelWeight q H J ω :=
  mul_nonneg (goldenWordProb_nonneg H ω.1) (by positivity)

theorem mixedModelWeight_sum {q : ℕ} (hq : 1 ≤ q) (H J : ℕ) :
    ∑ ω : MixedModelSpace q H J, mixedModelWeight q H J ω = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [mixedModelWeight]
  have hq0 : (0 : ℝ) < (q : ℝ) ^ J := by
    have : (0 : ℝ) < q := by exact_mod_cast hq
    positivity
  have hc : ∀ x : Fin (H + 1) → Bool,
      ∑ _y : Fin J → Fin q, goldenWordProb H x * ((q : ℝ) ^ J)⁻¹ = goldenWordProb H x := by
    intro x
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  rw [Finset.sum_congr rfl (fun x _ => hc x), goldenWordProb_sum]

theorem mixedModelMeasure_univ {q : ℕ} (hq : 1 ≤ q) (H J : ℕ) :
    mixedModelMeasure q H J Set.univ = 1 := by
  simp only [mixedModelMeasure, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ => mixedModelWeight_nonneg q H J ω),
    mixedModelWeight_sum hq, ENNReal.ofReal_one]

theorem mixedModelMeasure_isProbabilityMeasure {q : ℕ} (hq : 1 ≤ q) (H J : ℕ) :
    IsProbabilityMeasure (mixedModelMeasure q H J) :=
  ⟨mixedModelMeasure_univ hq H J⟩

theorem mixed_integrable_modelMeasure {E : Type} [NormedAddCommGroup E] (q H J : ℕ)
    (f : MixedModelSpace q H J → E) : Integrable f (mixedModelMeasure q H J) := by
  unfold mixedModelMeasure
  refine integrable_finsetSum_measure.mpr fun ω _ => ?_
  exact Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top

theorem mixed_integral_modelMeasure {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (q H J : ℕ) (f : MixedModelSpace q H J → E) :
    ∫ ω, f ω ∂(mixedModelMeasure q H J) = ∑ ω, mixedModelWeight q H J ω • f ω := by
  unfold mixedModelMeasure
  rw [integral_finsetSum_measure (fun ω _ => Integrable.smul_measure
    (integrable_dirac (by simp)) ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (mixedModelWeight_nonneg _ _ _ _)]

theorem mixed_integral_modelMeasure_complex (q H J : ℕ) (F : (ℕ → ℕ) → (ℕ → ℕ) → ℂ) :
    ∫ ω, F (mixedModelDigitsZ ω) (mixedModelDigitsQ ω) ∂(mixedModelMeasure q H J) =
      mixedModelMeanC q H J F := by
  rw [mixed_integral_modelMeasure, Fintype.sum_prod_type]
  unfold mixedModelMeanC mixedModelWeight
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun d _ => ?_
  rw [Complex.real_smul]
  rfl

theorem mixed_integral_modelMeasure_real (q H J : ℕ) (F : (ℕ → ℕ) → (ℕ → ℕ) → ℝ) :
    ∫ ω, F (mixedModelDigitsZ ω) (mixedModelDigitsQ ω) ∂(mixedModelMeasure q H J) =
      mixedModelMean q H J F := by
  rw [mixed_integral_modelMeasure, Fintype.sum_prod_type]
  unfold mixedModelMean mixedModelWeight
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun d _ => ?_
  rw [smul_eq_mul]
  rfl

end GelfondSarnak.LocalLaws
