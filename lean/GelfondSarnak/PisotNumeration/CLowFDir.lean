import GelfondSarnak.PisotNumeration.CLowFRet
import GelfondSarnak.Probability.Independent

/-!
# The direction kernels of the retained cube

Paper, c:pisot-lower-elimination (proof): "the directions `y_j = δ_j w_R v_{g₀}` are drawn
independently from the pair laws of the slots; at `R_*` their Fourier coefficients are the
squared target means of the slot laws."

* `clowF_A_calgW`, `clowF_Amul_csampWv`: `A^n w_b = w_{b−n}` (`n ≤ b ≤ M₀`);
* `clowFMeas p g`: the image measure of a finite law under `g` (a finite sum of Dirac masses),
  a probability measure (`clowFMeas_prob`) with `∫ f d(clowFMeas p g) = 𝔼_p f ∘ g`
  (`clowFMeas_integral`);
* `clowF_pi_meas`: the product of image measures is the image of the independent law;
* `clowF_pair_fourier`: the Fourier coefficient of a pair difference is `|𝔼 e(sφ)|²`;
* `clowF_dir_fourier`: the Fourier coefficient at `R_*` of the law of `π(δ w_R v)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak GelfondSarnak.Pisot MeasureTheory Finset UnitAddTorus

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-! ### `A^n w_b = w_{b−n}` -/

/-- `A^n w_b = w_{b−n}` for `n ≤ b ≤ M₀` (as integer matrices). -/
theorem clowF_A_calgW (c : Fld β) {M₀ b n : ℕ} (hnb : n ≤ b) (hb : b ≤ M₀) :
    calgA β ^ n * calgW c M₀ b = calgW c M₀ (b - n) := by
  unfold calgW
  have hpow : calgAinvN β ^ b = calgAinvN β ^ n * calgAinvN β ^ (b - n) := by
    rw [← pow_add, Nat.add_sub_cancel' hnb]
  rw [Matrix.mul_smul, hpow, Matrix.mul_assoc, ← Matrix.mul_assoc (calgA β ^ n),
    (calgAinvN_pow_mul n).2, Matrix.smul_mul, Matrix.one_mul, smul_smul, ← pow_add]
  congr 2
  omega

/-- `A^n (w_b v) = w_{b−n} v` for `n ≤ b ≤ M₀`. -/
theorem clowF_Amul_csampWv (c : Fld β) {M₀ b n : ℕ} (hnb : n ≤ b) (hb : b ≤ M₀)
    (v : Fin (dimP β - 1) → ℝ) :
    Amul^[n] (csampWv β c M₀ b v) = csampWv β c M₀ (b - n) v := by
  rw [ctorTor_Amul_iter_mat]
  unfold csampWv
  rw [Matrix.mulVec_mulVec, ← clowF_A_calgW c hnb hb]
  congr 1
  exact (Matrix.map_mul (L := calgA β ^ n) (M := calgW c M₀ b)
    (f := Int.castRingHom ℝ)).symm

/-! ### Image measures of finite laws -/

/-- The image measure of a finite law under `g`. -/
def clowFMeas {ι X : Type} [Fintype ι] [MeasurableSpace X] (p : FiniteLaw ι) (g : ι → X) :
    Measure X :=
  ∑ i, ENNReal.ofReal (p.weight i) • Measure.dirac (g i)

theorem clowFMeas_univ {ι X : Type} [Fintype ι] [MeasurableSpace X] (p : FiniteLaw ι)
    (g : ι → X) : clowFMeas p g Set.univ = 1 := by
  unfold clowFMeas
  rw [Measure.coe_finset_sum, Finset.sum_apply]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => p.nonneg i, p.total, ENNReal.ofReal_one]

instance clowFMeas_prob {ι X : Type} [Fintype ι] [MeasurableSpace X] (p : FiniteLaw ι)
    (g : ι → X) : IsProbabilityMeasure (clowFMeas p g) :=
  ⟨clowFMeas_univ p g⟩

theorem clowFMeas_integral {ι X E : Type} [Fintype ι] [MeasurableSpace X]
    [MeasurableSingletonClass X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (p : FiniteLaw ι) (g : ι → X) (f : X → E) :
    ∫ x, f x ∂(clowFMeas p g) = ∑ i, p.weight i • f (g i) := by
  unfold clowFMeas
  rw [integral_finset_sum_measure fun i _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (p.nonneg i)]

theorem clowF_prod_indicator {J : ℕ} {X : Type} (s : Fin J → Set X) (x : Fin J → X) :
    ∏ j, (s j).indicator (1 : X → ENNReal) (x j) = (Set.univ.pi s).indicator 1 x := by
  classical
  by_cases h : x ∈ Set.univ.pi s
  · rw [Set.indicator_of_mem h]
    exact Finset.prod_eq_one fun j _ => by
      rw [Set.indicator_of_mem (h j (Set.mem_univ _))]; rfl
  · rw [Set.indicator_of_notMem h]
    simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at h
    obtain ⟨j, hj⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj _)

/-- The product of the image measures is the image of the independent law. -/
theorem clowF_pi_meas {ι X : Type} [Fintype ι] [MeasurableSpace X] [MeasurableSingletonClass X]
    {J : ℕ} (p : Fin J → FiniteLaw ι) (g : Fin J → ι → X) :
    Measure.pi (fun j => clowFMeas (p j) (g j)) =
      clowFMeas (FiniteLaw.independent p) (fun v j => g j (v j)) := by
  classical
  refine Measure.pi_eq (μ := fun j => clowFMeas (p j) (g j)) fun s _ => ?_
  unfold clowFMeas
  simp only [Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  symm
  rw [Finset.prod_mul_distrib, clowF_prod_indicator s (fun j => g j (v j)),
    ← ENNReal.ofReal_prod_of_nonneg fun j _ => (p j).nonneg _]
  rfl

/-! ### Fourier coefficients of the directions -/

/-- The Fourier coefficient of a pair difference: `𝔼 e((s − s')φ) = |𝔼 e(sφ)|²`. -/
theorem clowF_pair_fourier {M : ℕ} (p : FiniteLaw (Fin M)) (φ : ℝ) :
    ∑ x, (p.prod p).weight x • ePhase ((drawDifference x : ℝ) * φ) =
      p.complex (fun s => ePhase ((drawStep s : ℝ) * φ)) *
        (starRingEnd ℂ) (p.complex (fun s => ePhase ((drawStep s : ℝ) * φ))) := by
  unfold FiniteLaw.complex FiniteLaw.prod
  rw [Fintype.sum_prod_type, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.real_smul, map_mul, Complex.conj_ofReal, ePhase_conj,
    show ((drawDifference (i, j) : ℤ) : ℝ) * φ = (drawStep i : ℝ) * φ + -((drawStep j : ℝ) * φ) by
      unfold drawDifference; push_cast; ring, ePhase_add]
  push_cast
  ring

theorem clowF_norm_pair_fourier {M : ℕ} (p : FiniteLaw (Fin M)) (φ : ℝ) :
    ‖∑ x, (p.prod p).weight x • ePhase ((drawDifference x : ℝ) * φ)‖ =
      ‖p.complex (fun s => ePhase ((drawStep s : ℝ) * φ))‖ ^ 2 := by
  rw [clowF_pair_fourier, norm_mul, Complex.norm_conj, sq]

/-- The character at a lifted multiple: `e(k · (δ w)) = e(δ (k · w))`. -/
theorem clowF_mFourier_smul (k : Fin (dimP β) → ℤ) (δ : ℝ) (w : Fin (dimP β) → ℝ) :
    mFourier k (ctorProj (δ • w)) = ePhase (δ * dotR k w) := by
  rw [ctorTor_mFourier_proj]
  unfold ePhase dotR
  congr 3
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- The Fourier coefficient at `R_* = b − n` of the law of the direction `π(δ w_b v)`, `δ` the
difference of two independent draws: the squared target mean. -/
theorem clowF_dir_fourier (c : Fld β) {M₀ b n : ℕ} (hnb : n ≤ b) (hb : b ≤ M₀)
    (v : Fin (dimP β - 1) → ℝ) {M : ℕ} (p : FiniteLaw (Fin M)) (k : Fin (dimP β) → ℤ) :
    ‖∫ x, mFourier k x ∂((clowFMeas (p.prod p) (fun x =>
        ctorProj (((drawDifference x : ℤ) : ℝ) • csampWv β c M₀ b v))).map
          ((ctorA β)^[n]))‖ =
      ‖p.complex (fun s => ePhase ((drawStep s : ℝ) * csampRowW β c M₀ (b - n) k v))‖ ^ 2 := by
  have hcont : Continuous ((ctorA β)^[n]) := (ctorEndo_continuous (calgA β)).iterate n
  rw [integral_map hcont.measurable.aemeasurable (mFourier k).continuous.aestronglyMeasurable,
    clowFMeas_integral, ← clowF_norm_pair_fourier]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ctorA_iterate_proj, clow_Amul_iter_smul, clowF_Amul_csampWv c hnb hb, clowF_mFourier_smul,
    clow_dotR_csampWv]

end GelfondSarnak.PisotNumeration
