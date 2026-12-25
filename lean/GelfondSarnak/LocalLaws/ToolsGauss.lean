import GelfondSarnak.LocalLaws.Statements
import GelfondSarnak.LocalLimit.LocalLimitMain
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# The Gaussian Fourier transform in dimension `d`

Paper, proof of Lemma `a:lattice-inversion`: "The Gaussian Fourier
transform then gives (a:lattice-law)". For a real symmetric positive definite `Σ`,
`∫_{ℝ^d} e(t·x) exp(−2π²tᵀΣt) dt = (2π)^{−d/2}(det Σ)^{−1/2} exp(−½xᵀΣ^{−1}x)`.
The proof diagonalizes `Σ = UΛUᵀ` by the spectral theorem, changes variables by the orthogonal
matrix `U` (which preserves Lebesgue measure) and uses the one-dimensional formula
`GelfondSarnak.LocalLimit.gaussian_fourier_transform` in each coordinate.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open MeasureTheory Matrix
open scoped Matrix BigOperators

variable {d : ℕ}

/-- Spectral theorem for real symmetric matrices in the form `Σ = UΛUᵀ`, `UᵀU = UUᵀ = 1`. -/
theorem exists_orthogonal_diagonalization (Sig : Matrix (Fin d) (Fin d) ℝ)
    (hSym : Sig.transpose = Sig) :
    ∃ (U : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → ℝ),
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ Sig = U * diagonal lam * Uᵀ := by
  have hA : Sig.IsHermitian := by
    unfold Matrix.IsHermitian; rw [conjTranspose_eq_transpose_of_trivial, hSym]
  have hstar : star (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) =
      (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  refine ⟨(hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ), hA.eigenvalues, ?_, ?_, ?_⟩
  · rw [← hstar]; exact mem_unitaryGroup_iff'.1 hA.eigenvectorUnitary.2
  · rw [← hstar]; exact mem_unitaryGroup_iff.1 hA.eigenvectorUnitary.2
  · conv_lhs => rw [hA.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp]
    rw [show star (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) =
      (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)ᵀ from hstar]

theorem det_orthogonal_sq {U : Matrix (Fin d) (Fin d) ℝ} (hU : Uᵀ * U = 1) :
    U.det ^ 2 = 1 := by
  have := congrArg Matrix.det hU
  rw [det_mul, det_transpose, det_one] at this
  rw [sq]; exact this

theorem abs_det_orthogonal {U : Matrix (Fin d) (Fin d) ℝ} (hU : Uᵀ * U = 1) :
    |U.det| = 1 := by
  have h := det_orthogonal_sq hU
  have h0 : 0 ≤ |U.det| := abs_nonneg _
  have : |U.det| ^ 2 = 1 := by rw [sq_abs]; exact h
  nlinarith [sq_nonneg (|U.det| - 1), sq_nonneg (|U.det| + 1)]

/-- An orthogonal matrix preserves Lebesgue measure on `ℝ^d`. -/
theorem map_orthogonal_volume {U : Matrix (Fin d) (Fin d) ℝ} (hU : Uᵀ * U = 1) :
    Measure.map (Matrix.toLin' U) (volume : Measure (Fin d → ℝ)) = volume := by
  have hdet : U.det ≠ 0 := by
    intro h; have := abs_det_orthogonal hU; rw [h, abs_zero] at this; exact zero_ne_one this
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hdet, abs_inv, abs_det_orthogonal hU,
    inv_one, ENNReal.ofReal_one, one_smul]

/-- Orthogonal change of variables for continuous integrands. -/
theorem integral_comp_orthogonal {U : Matrix (Fin d) (Fin d) ℝ} (hU : Uᵀ * U = 1)
    (f : (Fin d → ℝ) → ℂ) (hf : Continuous f) :
    ∫ s, f (U *ᵥ s) = ∫ t, f t := by
  have hcont : Continuous (Matrix.toLin' U) := LinearMap.continuous_of_finiteDimensional _
  conv_rhs => rw [← map_orthogonal_volume hU]
  rw [integral_map hcont.measurable.aemeasurable hf.aestronglyMeasurable]
  rfl

theorem dotProduct_mulVec_orthogonal {U : Matrix (Fin d) (Fin d) ℝ} (s x : Fin d → ℝ) :
    (U *ᵥ s) ⬝ᵥ x = s ⬝ᵥ (Uᵀ *ᵥ x) := by
  rw [dotProduct_comm, dotProduct_mulVec, mulVec_transpose, dotProduct_comm]

theorem quadForm_orthogonal {U : Matrix (Fin d) (Fin d) ℝ} (hU : Uᵀ * U = 1)
    (lam : Fin d → ℝ) (s : Fin d → ℝ) :
    (U *ᵥ s) ⬝ᵥ ((U * diagonal lam * Uᵀ) *ᵥ (U *ᵥ s)) = ∑ i, lam i * s i ^ 2 := by
  have hM : Uᵀ * (U * diagonal lam * Uᵀ) * U = diagonal lam := by
    calc Uᵀ * (U * diagonal lam * Uᵀ) * U = (Uᵀ * U) * diagonal lam * (Uᵀ * U) := by
          simp only [Matrix.mul_assoc]
      _ = diagonal lam := by rw [hU, Matrix.one_mul, Matrix.mul_one]
  rw [dotProduct_mulVec_orthogonal, mulVec_mulVec, mulVec_mulVec, hM]
  simp only [dotProduct, mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The Gaussian Fourier transform after diagonalization: the product of the one-dimensional
transforms. -/
theorem gaussFourier_diag {U : Matrix (Fin d) (Fin d) ℝ} (hU : Uᵀ * U = 1) {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) (x : Fin d → ℝ) :
    ∫ t, e (∑ i, t i * x i) *
        ((Real.exp (-(2 * Real.pi ^ 2 * (t ⬝ᵥ ((U * diagonal lam * Uᵀ) *ᵥ t)))) : ℝ) : ℂ) =
      ((∏ i, (1 / Real.sqrt (2 * Real.pi * lam i) *
        Real.exp (-((Uᵀ *ᵥ x) i ^ 2 / (2 * lam i)))) : ℝ) : ℂ) := by
  set Sig := U * diagonal lam * Uᵀ
  set y := Uᵀ *ᵥ x with hy
  have hcont : Continuous fun t : Fin d → ℝ => e (∑ i, t i * x i) *
      ((Real.exp (-(2 * Real.pi ^ 2 * (t ⬝ᵥ (Sig *ᵥ t)))) : ℝ) : ℂ) := by
    have he : Continuous e := by
      have : e = fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
        funext x; exact e_eq_exp x
      rw [this]; fun_prop
    refine (he.comp (by fun_prop)).mul ?_
    refine Complex.continuous_ofReal.comp (Real.continuous_exp.comp ?_)
    refine (continuous_const.mul ?_).neg
    exact continuous_id.dotProduct (Continuous.matrix_mulVec continuous_const continuous_id)
  rw [← integral_comp_orthogonal hU _ hcont]
  have hpt : ∀ s : Fin d → ℝ, e (∑ i, (U *ᵥ s) i * x i) *
      ((Real.exp (-(2 * Real.pi ^ 2 * ((U *ᵥ s) ⬝ᵥ (Sig *ᵥ (U *ᵥ s))))) : ℝ) : ℂ) =
      ∏ i, (e (s i * (y i - 0)) *
        Complex.exp ((-(2 * Real.pi ^ 2 * lam i * 1 * s i ^ 2) : ℝ) : ℂ)) := by
    intro s
    have h1 : ∑ i, (U *ᵥ s) i * x i = ∑ i, s i * (y i - 0) := by
      have := dotProduct_mulVec_orthogonal (U := U) s x
      simp only [dotProduct] at this
      rw [this]; simp [hy]
    rw [h1, quadForm_orthogonal hU, e_sum, Finset.prod_mul_distrib]
    congr 1
    rw [Complex.ofReal_exp, ← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp_rw [hpt]
  have hprod := integral_fintype_prod_volume_eq_prod (ι := Fin d) (E := fun _ => ℝ) (𝕜 := ℂ)
    (fun i (t : ℝ) => e (t * (y i - 0)) *
      Complex.exp ((-(2 * Real.pi ^ 2 * lam i * 1 * t ^ 2) : ℝ) : ℂ))
  rw [hprod, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [GelfondSarnak.LocalLimit.gaussian_fourier_transform (hlam i) one_pos (y i) 0]
  congr 1
  simp only [mul_one, zero_sub, neg_sq]

/-- `√` of a finite product of nonnegative reals. -/
theorem sqrt_prod_eq {ι : Type} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.sqrt (∏ i ∈ s, f i) = ∏ i ∈ s, Real.sqrt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.sqrt_mul (hf a (Finset.mem_insert_self a s)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- The determinant and the inverse quadratic form after diagonalization. -/
theorem det_diagonalization {U : Matrix (Fin d) (Fin d) ℝ} (hU' : U * Uᵀ = 1)
    (lam : Fin d → ℝ) : (U * diagonal lam * Uᵀ).det = ∏ i, lam i := by
  have h1 : U.det * Uᵀ.det = 1 := by rw [← det_mul, hU', det_one]
  rw [det_mul, det_mul, det_diagonal]
  calc U.det * (∏ i, lam i) * Uᵀ.det = (U.det * Uᵀ.det) * ∏ i, lam i := by ring
    _ = ∏ i, lam i := by rw [h1, one_mul]

theorem inv_diagonalization {U : Matrix (Fin d) (Fin d) ℝ} (hU : Uᵀ * U = 1)
    (hU' : U * Uᵀ = 1) {lam : Fin d → ℝ} (hlam : ∀ i, lam i ≠ 0) :
    (U * diagonal lam * Uᵀ)⁻¹ = U * diagonal (fun i => (lam i)⁻¹) * Uᵀ := by
  apply Matrix.inv_eq_right_inv
  calc U * diagonal lam * Uᵀ * (U * diagonal (fun i => (lam i)⁻¹) * Uᵀ)
      = U * (diagonal lam * (Uᵀ * U) * diagonal (fun i => (lam i)⁻¹)) * Uᵀ := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [hU, Matrix.mul_one, diagonal_mul_diagonal]
        rw [show (fun i => lam i * (lam i)⁻¹) = fun _ => (1 : ℝ) from
          funext fun i => mul_inv_cancel₀ (hlam i)]
        rw [diagonal_one, Matrix.mul_one, hU']

/-- Paper: proof of `a:lattice-inversion`, "The Gaussian Fourier transform": for a real
symmetric `Σ` with `xᵀΣx ≥ a|x|²` (`a > 0`),
`∫ e(t·x)exp(−2π²tᵀΣt) dt = (2π)^{−d/2}(det Σ)^{−1/2}exp(−½xᵀΣ^{−1}x)`; also `det Σ > 0`. -/
theorem gaussFourier {Sig : Matrix (Fin d) (Fin d) ℝ} (hSym : Sig.transpose = Sig) {a : ℝ}
    (ha : 0 < a) (hpos : ∀ x : Fin d → ℝ, a * (∑ i, x i ^ 2) ≤ x ⬝ᵥ (Sig *ᵥ x))
    (x : Fin d → ℝ) :
    0 < Sig.det ∧
    ∫ t, e (∑ i, t i * x i) *
        ((Real.exp (-(2 * Real.pi ^ 2 * (t ⬝ᵥ (Sig *ᵥ t)))) : ℝ) : ℂ) =
      ((1 / ((2 * Real.pi) ^ ((d : ℝ) / 2) * Real.sqrt Sig.det) *
        Real.exp (-(1 / 2) * (x ⬝ᵥ (Sig⁻¹ *ᵥ x))) : ℝ) : ℂ) := by
  obtain ⟨U, lam, hU, hU', hSig⟩ := exists_orthogonal_diagonalization Sig hSym
  subst hSig
  -- eigenvalues are at least `a`
  have hlam : ∀ i, a ≤ lam i := by
    intro i
    have h := hpos (U *ᵥ Pi.single i 1)
    rw [quadForm_orthogonal hU] at h
    have hnorm : ∑ j, (U *ᵥ Pi.single i 1) j ^ 2 = 1 := by
      have := dotProduct_mulVec_orthogonal (U := U) (Pi.single i 1) (U *ᵥ Pi.single i 1)
      rw [mulVec_mulVec, hU, one_mulVec] at this
      simp only [dotProduct, ← sq] at this
      rw [this]; simp [Pi.single_apply]
    rw [hnorm, mul_one] at h
    simpa [Pi.single_apply] using h
  have hlam0 : ∀ i, 0 < lam i := fun i => lt_of_lt_of_le ha (hlam i)
  have hdet : (U * diagonal lam * Uᵀ).det = ∏ i, lam i := det_diagonalization hU' lam
  have hprodpos : 0 < ∏ i, lam i := Finset.prod_pos fun i _ => hlam0 i
  refine ⟨by rw [hdet]; exact hprodpos, ?_⟩
  rw [gaussFourier_diag hU hlam0 x]
  congr 1
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  congr 1
  · -- the normalizing constant
    rw [hdet, Finset.prod_div_distrib, Finset.prod_const_one, ← sqrt_prod_eq _ _
      (fun i _ => by have := hlam0 i; positivity)]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((2 * Real.pi) ^ d),
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 3; ring
  · -- the inverse quadratic form
    have hq : x ⬝ᵥ ((U * diagonal (fun i => (lam i)⁻¹) * Uᵀ) *ᵥ x) =
        ∑ i, (lam i)⁻¹ * (Uᵀ *ᵥ x) i ^ 2 := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_comm, dotProduct_mulVec_orthogonal]
      simp only [dotProduct, mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [inv_diagonalization hU hU' (fun i => (hlam0 i).ne'), hq]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (hlam0 i).ne'
    field_simp

/-! ### Bounds for the Gaussian -/

theorem exp_neg_sum_sq_eq_prod (b : ℝ) (t : Fin d → ℝ) :
    Real.exp (-b * ∑ i, t i ^ 2) = ∏ i, Real.exp (-b * t i ^ 2) := by
  rw [Finset.mul_sum, Real.exp_sum]

theorem integrable_gaussProd {b : ℝ} (hb : 0 < b) :
    Integrable (fun t : Fin d → ℝ => Real.exp (-b * ∑ i, t i ^ 2)) := by
  simp_rw [exp_neg_sum_sq_eq_prod]
  exact Integrable.fintype_prod (f := fun _ (x : ℝ) => Real.exp (-b * x ^ 2))
    (fun _ => integrable_exp_neg_mul_sq hb)

theorem integral_gaussProd (b : ℝ) :
    ∫ t : Fin d → ℝ, Real.exp (-b * ∑ i, t i ^ 2) = Real.sqrt (Real.pi / b) ^ d := by
  simp_rw [exp_neg_sum_sq_eq_prod]
  rw [integral_fintype_prod_volume_eq_pow (fun x : ℝ => Real.exp (-b * x ^ 2)),
    integral_gaussian, Fintype.card_fin]

theorem continuous_e'' : Continuous e := by
  have : e = fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
    funext x; exact e_eq_exp x
  rw [this]; fun_prop

/-- The complex Gaussian integrand `e(t·x) exp(−2π²tᵀΣt)`. -/
def gaussIntegrand (Sig : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) (t : Fin d → ℝ) : ℂ :=
  e (∑ i, t i * x i) * ((Real.exp (-(2 * Real.pi ^ 2 * (t ⬝ᵥ (Sig *ᵥ t)))) : ℝ) : ℂ)

theorem continuous_gaussIntegrand (Sig : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    Continuous (gaussIntegrand Sig x) := by
  unfold gaussIntegrand
  refine (continuous_e''.comp (by fun_prop)).mul ?_
  refine Complex.continuous_ofReal.comp (Real.continuous_exp.comp ?_)
  refine (continuous_const.mul ?_).neg
  exact continuous_id.dotProduct (Continuous.matrix_mulVec continuous_const continuous_id)

theorem norm_gaussIntegrand_le {Sig : Matrix (Fin d) (Fin d) ℝ} {a : ℝ}
    (hpos : ∀ x : Fin d → ℝ, a * (∑ i, x i ^ 2) ≤ x ⬝ᵥ (Sig *ᵥ x)) (x t : Fin d → ℝ) :
    ‖gaussIntegrand Sig x t‖ ≤ Real.exp (-(2 * Real.pi ^ 2 * a) * ∑ i, t i ^ 2) := by
  unfold gaussIntegrand
  rw [norm_mul, norm_e, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.2
  have := hpos t
  have hp : 0 ≤ 2 * Real.pi ^ 2 := by positivity
  nlinarith

theorem integrable_gaussIntegrand {Sig : Matrix (Fin d) (Fin d) ℝ} {a : ℝ} (ha : 0 < a)
    (hpos : ∀ x : Fin d → ℝ, a * (∑ i, x i ^ 2) ≤ x ⬝ᵥ (Sig *ᵥ x)) (x : Fin d → ℝ) :
    Integrable (gaussIntegrand Sig x) :=
  (integrable_gaussProd (by positivity : 0 < 2 * Real.pi ^ 2 * a)).mono'
    (continuous_gaussIntegrand Sig x).aestronglyMeasurable
    (ae_of_all _ fun t => norm_gaussIntegrand_le hpos x t)

/-- The value of the Gaussian main term is between `0` and `(2πa)^{−d/2}`. -/
theorem gaussValue_bounds {Sig : Matrix (Fin d) (Fin d) ℝ} (hSym : Sig.transpose = Sig) {a : ℝ}
    (ha : 0 < a) (hpos : ∀ x : Fin d → ℝ, a * (∑ i, x i ^ 2) ≤ x ⬝ᵥ (Sig *ᵥ x))
    (x : Fin d → ℝ) :
    0 ≤ 1 / ((2 * Real.pi) ^ ((d : ℝ) / 2) * Real.sqrt Sig.det) *
        Real.exp (-(1 / 2) * (x ⬝ᵥ (Sig⁻¹ *ᵥ x))) ∧
      1 / ((2 * Real.pi) ^ ((d : ℝ) / 2) * Real.sqrt Sig.det) *
        Real.exp (-(1 / 2) * (x ⬝ᵥ (Sig⁻¹ *ᵥ x))) ≤
      Real.sqrt (Real.pi / (2 * Real.pi ^ 2 * a)) ^ d := by
  obtain ⟨hdet, hft⟩ := gaussFourier hSym ha hpos x
  refine ⟨by positivity, ?_⟩
  have h1 : ‖∫ t, gaussIntegrand Sig x t‖ ≤
      ∫ t : Fin d → ℝ, Real.exp (-(2 * Real.pi ^ 2 * a) * ∑ i, t i ^ 2) :=
    norm_integral_le_of_norm_le (integrable_gaussProd (by positivity))
      (ae_of_all _ fun t => norm_gaussIntegrand_le hpos x t)
  unfold gaussIntegrand at h1
  rw [hft, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    integral_gaussProd] at h1
  exact h1

/-- Gaussian tail outside the cube `‖t‖_∞ ≤ T`:
`‖∫_{‖t‖_∞>T} e(t·x)exp(−2π²tᵀΣt) dt‖ ≤ exp(−π²aT²)(π/(π²a))^{d/2}`. -/
theorem gaussTail_le {Sig : Matrix (Fin d) (Fin d) ℝ} {a : ℝ} (ha : 0 < a)
    (hpos : ∀ x : Fin d → ℝ, a * (∑ i, x i ^ 2) ≤ x ⬝ᵥ (Sig *ᵥ x)) (x : Fin d → ℝ)
    {T : ℝ} (hT : 0 ≤ T) :
    ‖∫ t in {t : Fin d → ℝ | T < ‖t‖}, gaussIntegrand Sig x t‖ ≤
      Real.exp (-(Real.pi ^ 2 * a) * T ^ 2) *
        Real.sqrt (Real.pi / (Real.pi ^ 2 * a)) ^ d := by
  have hb : 0 < Real.pi ^ 2 * a := by positivity
  have hg : Integrable (fun t : Fin d → ℝ => Real.exp (-(Real.pi ^ 2 * a) * T ^ 2) *
      Real.exp (-(Real.pi ^ 2 * a) * ∑ i, t i ^ 2)) := (integrable_gaussProd hb).const_mul _
  have hmeas : MeasurableSet {t : Fin d → ℝ | T < ‖t‖} :=
    measurableSet_lt measurable_const continuous_norm.measurable
  have hbound : ∀ t ∈ {t : Fin d → ℝ | T < ‖t‖}, ‖gaussIntegrand Sig x t‖ ≤
      Real.exp (-(Real.pi ^ 2 * a) * T ^ 2) *
        Real.exp (-(Real.pi ^ 2 * a) * ∑ i, t i ^ 2) := by
    intro t ht
    have ht' : T < ‖t‖ := ht
    refine (norm_gaussIntegrand_le hpos x t).trans ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    -- `‖t‖² ≤ ∑ t_i²`
    have hsum : ‖t‖ ^ 2 ≤ ∑ i, t i ^ 2 := by
      have hn : ‖t‖ ≤ Real.sqrt (∑ i, t i ^ 2) := by
        refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
        rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => t j ^ 2)
          (fun j _ => sq_nonneg (t j)) (Finset.mem_univ i))
      have h0 : 0 ≤ ‖t‖ := norm_nonneg _
      calc ‖t‖ ^ 2 ≤ Real.sqrt (∑ i, t i ^ 2) ^ 2 := pow_le_pow_left₀ h0 hn 2
        _ = ∑ i, t i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
    have hT2 : T ^ 2 ≤ ∑ i, t i ^ 2 := by
      have : T ^ 2 ≤ ‖t‖ ^ 2 := pow_le_pow_left₀ hT ht'.le 2
      linarith
    have : (Real.pi ^ 2 * a) * T ^ 2 ≤ (Real.pi ^ 2 * a) * ∑ i, t i ^ 2 :=
      mul_le_mul_of_nonneg_left hT2 hb.le
    nlinarith
  calc ‖∫ t in {t : Fin d → ℝ | T < ‖t‖}, gaussIntegrand Sig x t‖
      ≤ ∫ t in {t : Fin d → ℝ | T < ‖t‖}, Real.exp (-(Real.pi ^ 2 * a) * T ^ 2) *
          Real.exp (-(Real.pi ^ 2 * a) * ∑ i, t i ^ 2) :=
        norm_integral_le_of_norm_le hg.integrableOn (ae_restrict_of_forall_mem hmeas hbound)
    _ ≤ ∫ t : Fin d → ℝ, Real.exp (-(Real.pi ^ 2 * a) * T ^ 2) *
          Real.exp (-(Real.pi ^ 2 * a) * ∑ i, t i ^ 2) :=
        setIntegral_le_integral hg (ae_of_all _ fun t => by positivity)
    _ = _ := by rw [integral_const_mul, integral_gaussProd]

end GelfondSarnak.LocalLaws
