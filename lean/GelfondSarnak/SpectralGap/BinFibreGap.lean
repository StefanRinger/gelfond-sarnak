import GelfondSarnak.SpectralGap.BinFibreCoeff
import GelfondSarnak.Spectral.ExpandingScalarStrictness

/-!
# The strict determinant gap on circles over fixed points

Paper: e:binary-proof. For an integral Perron root larger than four, a positive integral Perron
direction and a fixed point of the incidence action, the logarithmic mean of the determinant on
the corresponding circle is strictly below half the Perron logarithm.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators ComplexConjugate

/-- The integral direction of a natural column. -/
def binDir (v : Fin 2 → ℕ) : Fin 2 → ℤ := fun i => v i

theorem bin_action_affineLine (σ : Substitution (Fin 2)) (L : ℤ) (v : Fin 2 → ℕ)
    (hev : ∀ i, ∑ j, (incidenceMatrix σ i j : ℤ) * v j = L * v i)
    (y : Fin 2 → FrequencyCircle) (t : FrequencyCircle) :
    incidenceTorusAction σ (torusAffineLine (binDir v) y t) =
      torusAffineLine (binDir v) (incidenceTorusAction σ y) (L • t) := by
  ext i
  simp only [incidenceTorusAction, torusAffineLine, binDir, smul_add, Finset.sum_add_distrib]
  congr 1
  rw [smul_smul, mul_comm (v i : ℤ) L, ← hev i, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_smul, natCast_zsmul, natCast_zsmul]

theorem bin_action_iterate_affineLine (σ : Substitution (Fin 2)) (L : ℤ) (v : Fin 2 → ℕ)
    (hev : ∀ i, ∑ j, (incidenceMatrix σ i j : ℤ) * v j = L * v i)
    (y : Fin 2 → FrequencyCircle) (hy : incidenceTorusAction σ y = y) (n : ℕ)
    (t : FrequencyCircle) :
    (incidenceTorusAction σ)^[n] (torusAffineLine (binDir v) y t) =
      torusAffineLine (binDir v) y (L ^ n • t) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, bin_action_affineLine σ L v hev, hy, smul_smul,
        pow_succ']

theorem bin_finite_support_of_sum {S : Finset (Fin 2 → ℤ)} (f : (Fin 2 → ℤ) → ℂ)
    (g : (Fin 2 → ℤ) → ℤ) :
    (Function.support (torusFourierCoeff (∑ k ∈ S, f k • torusPhase (binFreq (g k)) :
      C((Fin 1 → FrequencyCircle), ℂ)))).Finite := by
  classical
  apply (S.image (fun k => binFreq (g k))).finite_toSet.subset
  intro l hl
  by_contra hn
  apply hl
  rw [torusFourierCoeff_finsetSum]
  apply Finset.sum_eq_zero
  intro k hk
  rw [torusFourierCoeff_smul, torusFourierCoeff_phase, ite_eq_right, mul_zero]
  rintro rfl
  exact hn (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hk))

/-- The determinant restricted to an integral circle. -/
def binLineDet (σ : Substitution (Fin 2)) (v : Fin 2 → ℕ) (y : Fin 2 → FrequencyCircle) :
    C((Fin 1 → FrequencyCircle), ℂ) :=
  ⟨fun x => binaryTorusDeterminant σ (torusAffineLine (binDir v) y (x 0)),
    (binaryTorusDeterminant σ).continuous.comp ((continuous_torusAffineLine (binDir v)).comp
      ((Continuous.prodMk_right y).comp (continuous_apply 0)))⟩

theorem binLineDet_finite (σ : Substitution (Fin 2)) (v : Fin 2 → ℕ)
    (y : Fin 2 → FrequencyCircle) :
    (Function.support (torusFourierCoeff (binLineDet σ v y))).Finite := by
  have hD := finite_fourier_support_binaryTorusDeterminant σ
  have he := finite_torusFourier_expansion _ hD
  have : binLineDet σ v y = ∑ k ∈ hD.toFinset,
      (torusFourierCoeff (binaryTorusDeterminant σ) k * torusPhase k y) •
        torusPhase (binFreq (integerLineFrequency (binDir v) k)) := by
    ext x
    change binaryTorusDeterminant σ (torusAffineLine (binDir v) y (x 0)) = _
    conv_lhs => rw [he]
    simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
      torusPhase_affineLine, torusPhase_binFreq, mul_assoc]
  rw [this]
  exact bin_finite_support_of_sum _ _

theorem bin_fourier_affineLine (v : Fin 2 → ℕ) (y : Fin 2 → FrequencyCircle)
    (t : FrequencyCircle) (a : Fin 2) :
    (fourier 1 (torusAffineLine (binDir v) y t a) : ℂ) =
      fourier 1 (y a) * fourier (v a : ℤ) t := by
  simp only [torusAffineLine, binDir]
  rw [fourier_one_add, natCast_zsmul, fourier_one_nsmul]

/-- The frozen character difference. -/
def binLineDiff (v : Fin 2 → ℕ) (y : Fin 2 → FrequencyCircle) :
    C((Fin 1 → FrequencyCircle), ℂ) :=
  torusPhase (binFreq 0) - (fourier 1 (y 1) : ℂ) • torusPhase (binFreq (v 1))

theorem binLineDiff_apply (v : Fin 2 → ℕ) (y : Fin 2 → FrequencyCircle)
    (x : Fin 1 → FrequencyCircle) :
    binLineDiff v y x = 1 - fourier 1 (y 1) * fourier (v 1 : ℤ) (x 0) := by
  simp only [binLineDiff, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
    torusPhase_binFreq, smul_eq_mul, fourier_zero]

theorem binLineDiff_mul_det (σ : Substitution (Fin 2)) (v : Fin 2 → ℕ)
    (y : Fin 2 → FrequencyCircle) :
    binLineDiff v y * binLineDet σ v y =
      binLineWord v (fun a => fourier 1 (y a)) (σ 0 ++ σ 1) 0 -
        binLineWord v (fun a => fourier 1 (y a)) (σ 1 ++ σ 0) 0 := by
  ext x
  have h := binary_fourierDeterminant_identity σ
    (fun a => (fourier 1 (y a) : ℂ) * fourier (v a : ℤ) (x 0))
  rw [ContinuousMap.mul_apply, binLineDiff_apply]
  change _ * binaryTorusDeterminant σ (torusAffineLine (binDir v) y (x 0)) = _
  rw [binaryTorusDeterminant_apply]
  simp only [bin_fourier_affineLine]
  exact h

theorem binLineDet_vertex_bound (σ : Substitution (Fin 2)) (v : Fin 2 → ℕ) (hv : ∀ a, 0 < v a)
    (y : Fin 2 → FrequencyCircle) (k : Fin 1 → ℤ)
    (hk : realFrequency k ∈ (torusNewtonPolytope (binLineDet σ v y)).extremePoints ℝ) :
    ‖torusFourierCoeff (binLineDet σ v y) k‖ ≤ 2 := by
  refine bin_extreme_coeff_bound (binLineDet σ v y) (v 1) (by exact_mod_cast hv 1)
    (fourier 1 (y 1)) (Circle.norm_coe _) 2 ?_ k hk
  intro l
  have h := binLineDiff_mul_det σ v y
  unfold binLineDiff at h
  rw [h, torusFourierCoeff_sub]
  have hu : ∀ a, ‖(fourier 1 (y a) : ℂ)‖ = 1 := fun a => Circle.norm_coe _
  have h1 := (binLineWord_coeff v hv _ hu (σ 0 ++ σ 1) 0 l).1
  have h2 := (binLineWord_coeff v hv _ hu (σ 1 ++ σ 0) 0 l).1
  exact (norm_sub_le _ _).trans (by linarith)

/-- The frozen weight. -/
def binLineWeight (v : Fin 2 → ℕ) (y : Fin 2 → FrequencyCircle) :
    C((Fin 1 → FrequencyCircle), ℝ) :=
  ⟨fun x => ‖binLineDiff v y x‖ ^ 2, (binLineDiff v y).continuous.norm.pow 2⟩

theorem binLineDiff_finite (v : Fin 2 → ℕ) (y : Fin 2 → FrequencyCircle) :
    (Function.support (torusFourierCoeff (binLineDiff v y))).Finite := by
  classical
  apply (({binFreq 0, binFreq (v 1)} : Finset (Fin 1 → ℤ)).finite_toSet).subset
  intro l hl
  by_contra hn
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_or] at hn
  apply hl
  rw [binLineDiff, torusFourierCoeff_sub, torusFourierCoeff_smul, torusFourierCoeff_phase,
    torusFourierCoeff_phase, ite_eq_right hn.1, ite_eq_right hn.2]
  simp

theorem binLineWeight_finite (v : Fin 2 → ℕ) (y : Fin 2 → FrequencyCircle) :
    (Function.support (torusFourierCoeff
      (Complex.ofRealCLM.compLeftContinuous ℝ (Fin 1 → FrequencyCircle)
        (binLineWeight v y)))).Finite := by
  have hF := binLineDiff_finite v y
  have he : Complex.ofRealCLM.compLeftContinuous ℝ (Fin 1 → FrequencyCircle)
      (binLineWeight v y) = complexSquaredNorm (binLineDiff v y) := rfl
  have hFexp : binLineDiff v y = torusPolynomial hF.toFinset
      (torusFourierCoeff (binLineDiff v y)) := finite_torusFourier_expansion _ hF
  rw [he, hFexp]
  exact finite_fourier_support_squared_torusPolynomial _ _

theorem binLineWeight_ne_zero (v : Fin 2 → ℕ) (hv : ∀ a, 0 < v a)
    (y : Fin 2 → FrequencyCircle) : binLineWeight v y ≠ 0 := by
  intro hz
  have hF : binLineDiff v y = 0 := by
    ext x
    have h := congrArg (fun f : C((Fin 1 → FrequencyCircle), ℝ) => f x) hz
    change ‖binLineDiff v y x‖ ^ 2 = 0 at h
    simpa using h
  have h1 : torusFourierCoeff (binLineDiff v y) (binFreq 0) = 1 := by
    have hne : binFreq 0 ≠ binFreq (v 1) := by
      intro h
      have := congrFun h 0
      simp only [binFreq] at this
      have := hv 1
      omega
    rw [binLineDiff, torusFourierCoeff_sub, torusFourierCoeff_smul, torusFourierCoeff_phase,
      torusFourierCoeff_phase, ite_eq_left rfl, ite_eq_right hne]
    simp
  rw [hF] at h1
  simp [torusFourierCoeff] at h1

/-- Paper: e:binary-proof. The strict gap on a circle over a fixed point. -/
theorem bin_fibre_gap (σ : Substitution (Fin 2)) (θ : ℝ) (hP : IsPositivePerronValue σ θ)
    (h4 : 4 < θ) (L : ℤ) (hL : (L : ℝ) = θ) (v : Fin 2 → ℕ) (hv : ∀ i, 0 < v i)
    (hev : ∀ i, ∑ j, (incidenceMatrix σ i j : ℤ) * v j = L * v i)
    (y : Fin 2 → FrequencyCircle) (hy : incidenceTorusAction σ y = y) :
    extendedLogMean circleHaar
      (fun t => binaryTorusDeterminant σ (torusAffineLine (binDir v) y t)) <
        ((Real.log θ / 2 : ℝ) : EReal) := by
  let A : Matrix (Fin 1) (Fin 1) ℤ := fun _ _ => L
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) FrequencyCircle)
      (letterTorusHaar 1) circleHaar := measurePreserving_funUnique circleHaar (Fin 1)
  have hexp : IsExpandingIntegerMatrix A := by
    intro z hz
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly, Matrix.det_fin_one,
      Matrix.charmatrix_apply_eq] at hz
    have hz' : z = (L : ℂ) := by
      simp [Polynomial.IsRoot, sub_eq_zero, A] at hz
      exact hz
    rw [hz', Complex.norm_intCast, hL, abs_of_pos (by linarith)]
    linarith
  have hiter : ∀ (n : ℕ) (x : Fin 1 → FrequencyCircle),
      ((integerTorusHom A)^[n] x) 0 = L ^ n • x 0 := by
    intro n x
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        change ∑ j : Fin 1, L • ((integerTorusHom A)^[n] x) j = _
        rw [Fin.sum_univ_one, ih, smul_smul, pow_succ']
  obtain ⟨C, _, hC⟩ := perron_binary_weightedDeterminant_moments σ θ hP
  have hmain := scalar_polynomial_strictness A hexp (binLineDet σ v y) (binLineWeight v y)
    (binLineDet_finite σ v y) (binLineWeight_finite v y) (fun x => sq_nonneg _)
    (binLineWeight_ne_zero v hv y) θ C 2 (by linarith) ?_
    (binLineDet_vertex_bound σ v hv y) (by linarith)
  · have : extendedLogMean (letterTorusHaar 1) (binLineDet σ v y) =
        extendedLogMean circleHaar
          (fun t => binaryTorusDeterminant σ (torusAffineLine (binDir v) y t)) := by
      unfold extendedLogMean
      rw [← hmp.map_eq, lintegral_map_equiv, lintegral_map_equiv]
      rfl
    rwa [← this]
  · intro n _
    refine le_trans (le_of_eq ?_) ((hC n).2 v hv (fun a => fourier 1 (y a))
      (fun a => Circle.norm_coe _))
    rw [← hmp.map_eq, integral_map_equiv]
    apply integral_congr_ae
    filter_upwards with x
    unfold scalarOrbitWeight
    change ‖binLineDiff v y x‖ ^ 2 * _ = _
    rw [Finset.prod_pow, ← mul_pow, ← norm_prod, ← norm_mul, binLineDiff_apply]
    congr 3
    have hd := additiveFourierProduct_det σ n (torusAffineLine (binDir v) y (x 0))
    have hB : additiveFourierProduct σ n (torusAffineLine (binDir v) y (x 0)) =
        fourierMatrix (iterateSubstitution σ n)
          (fun a => fourier 1 (y a) * fourier (v a : ℤ) (x 0)) := by
      unfold additiveFourierProduct
      simp only [bin_fourier_affineLine]
    rw [hB] at hd
    refine Eq.trans ?_ hd.symm
    apply Finset.prod_congr rfl
    intro j _
    change binaryTorusDeterminant σ (torusAffineLine (binDir v) y
      (((integerTorusHom A)^[j] x) 0)) = _
    rw [hiter, bin_action_iterate_affineLine σ L v hev y hy, binaryTorusDeterminant_apply]
    simp only [additiveFourierProduct, iterateSubstitution_one]

end GelfondSarnak.Spectral
