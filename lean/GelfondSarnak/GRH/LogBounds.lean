import GelfondSarnak.GRH.RegularizedGrowth
import GelfondSarnak.GRH.CenterBounds
import GelfondSarnak.GRH.BorelCaratheodory

/-! The quantitative GRH logarithm and reciprocal bounds on the paper strip. -/

set_option autoImplicit false

open Set Metric Complex Filter
open scoped Topology Classical

namespace GelfondSarnak.GRH

noncomputable section

/-- The explicit logarithmic bound obtained at the paper's three radii. -/
def logarithmicGrowthBound (modulus : ℕ) (height : ℝ) : ℝ :=
  54 * Real.log (20 * (modulus : ℝ) * (2 + |height|)) + 55 * logCenterConstant

/-- Paper: a:grh-progression. The logarithm-branch construction and its
entire quantitative bound follow from GRH and established standard theory. -/
theorem exists_regularizedL_log_disk_with_bounds
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet)
    {modulus : ℕ} [NeZero modulus] (character : DirichletCharacter ℂ modulus)
    (height : ℝ) :
    ∃ logarithm : ℂ → ℂ,
      DifferentiableOn ℂ logarithm (ball (⟨2, height⟩ : ℂ) (7 / 5 : ℝ)) ∧
      EqOn (Complex.exp ∘ logarithm) (regularizedL character)
        (ball (⟨2, height⟩ : ℂ) (7 / 5 : ℝ)) ∧
      (∀ s : ℂ, ‖s - (⟨2, height⟩ : ℂ)‖ ≤ (27 / 20 : ℝ) →
        ‖logarithm s‖ ≤ logarithmicGrowthBound modulus height) ∧
      (∀ s : ℂ, ‖s - (⟨2, height⟩ : ℂ)‖ ≤ (5 / 4 : ℝ) →
        ‖deriv logarithm s‖ ≤ 20 * logarithmicGrowthBound modulus height) := by
  obtain ⟨logarithm, hlogarithm, hexp, hcenter⟩ :=
    exists_regularizedL_log_disk hGRH character height
  have hmodulus : (1 : ℝ) ≤ modulus := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne modulus)
  have hsize : 1 < 20 * (modulus : ℝ) * (2 + |height|) := by
    nlinarith [mul_nonneg (by positivity : 0 ≤ (modulus : ℝ)) (abs_nonneg height)]
  have hsizepos := zero_lt_one.trans hsize
  have hbound : ∀ s : ℂ, ‖s - (⟨2, height⟩ : ℂ)‖ ≤ (27 / 20 : ℝ) →
      ‖logarithm s‖ ≤ logarithmicGrowthBound modulus height := by
    intro s hs
    apply norm_logBranch_progression_le (Real.log_pos hsize) hlogarithm
      (fun w hw => hexp hw) _ _ hs
    · intro w hw
      rw [Real.exp_log hsizepos]
      exact norm_regularizedL_disk_le character height hw
    · rw [hcenter]
      exact norm_log_regularizedL_center_le character rfl
  exact ⟨logarithm, hlogarithm, hexp, hbound,
    fun s hs => norm_deriv_logBranch_progression_le hlogarithm hbound hs⟩

/-- Paper: a:grh-progression. Every point of the closed strip is in
the disk of radius `5/4` centered at its own height. -/
theorem strip_distance_to_center {s : ℂ} (hlower : (3 / 4 : ℝ) ≤ s.re)
    (hupper : s.re ≤ 2) : ‖s - (⟨2, s.im⟩ : ℂ)‖ ≤ (5 / 4 : ℝ) := by
  have heq : s - (⟨2, s.im⟩ : ℂ) = ((s.re - 2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
  linarith

/-- Paper: a:grh-progression. Differentiation of a genuine local
logarithm gives the logarithmic derivative of the original function. -/
theorem logBranch_deriv_eq {F G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : DifferentiableOn ℂ F U) (hexp : EqOn (Complex.exp ∘ F) G U)
    {s : ℂ} (hs : s ∈ U) : deriv G s / G s = deriv F s := by
  have hmem : U ∈ 𝓝 s := hU.mem_nhds hs
  have heq : G =ᶠ[𝓝 s] (fun w => Complex.exp (F w)) := by
    filter_upwards [hmem] with w hw
    exact (hexp hw).symm
  have hderiv : DifferentiableAt ℂ F s := (hF s hs).differentiableAt hmem
  rw [heq.deriv_eq, deriv_cexp hderiv, ← hexp hs]
  change Complex.exp (F s) * deriv F s / Complex.exp (F s) = deriv F s
  exact mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)

/-- Paper: a:grh-progression. The reciprocal of the pole-removed
function satisfies the stated polynomial-type bound on the closed strip. -/
theorem norm_inv_regularizedL_strip_le
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet)
    {modulus : ℕ} [NeZero modulus] (character : DirichletCharacter ℂ modulus)
    {s : ℂ} (hlower : (3 / 4 : ℝ) ≤ s.re) (hupper : s.re ≤ 2) :
    ‖(regularizedL character s)⁻¹‖ ≤
      Real.exp (logarithmicGrowthBound modulus s.im) := by
  obtain ⟨logarithm, hlogarithm, hexp, hbound, hderiv⟩ :=
    exists_regularizedL_log_disk_with_bounds hGRH character s.im
  have hdistance := strip_distance_to_center hlower hupper
  have hs : s ∈ ball (⟨2, s.im⟩ : ℂ) (7 / 5 : ℝ) := by
    rw [mem_ball, dist_eq_norm]
    linarith
  have hinner : ‖s - (⟨2, s.im⟩ : ℂ)‖ ≤ (27 / 20 : ℝ) := by linarith
  have hreal : -(logarithm s).re ≤ ‖logarithm s‖ :=
    (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  rw [← hexp hs]
  change ‖(Complex.exp (logarithm s))⁻¹‖ ≤ _
  rw [norm_inv, Complex.norm_exp, ← Real.exp_neg]
  exact Real.exp_le_exp.mpr (hreal.trans (hbound s hinner))

/-- Paper: a:grh-progression. The logarithmic derivative of the
pole-removed function is uniformly logarithmic on the closed strip. -/
theorem norm_logDeriv_regularizedL_strip_le
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet)
    {modulus : ℕ} [NeZero modulus] (character : DirichletCharacter ℂ modulus)
    {s : ℂ} (hlower : (3 / 4 : ℝ) ≤ s.re) (hupper : s.re ≤ 2) :
    ‖deriv (regularizedL character) s / regularizedL character s‖ ≤
      20 * logarithmicGrowthBound modulus s.im := by
  obtain ⟨logarithm, hlogarithm, hexp, hbound, hderiv⟩ :=
    exists_regularizedL_log_disk_with_bounds hGRH character s.im
  have hdistance := strip_distance_to_center hlower hupper
  have hs : s ∈ ball (⟨2, s.im⟩ : ℂ) (7 / 5 : ℝ) := by
    rw [mem_ball, dist_eq_norm]
    linarith
  rw [logBranch_deriv_eq isOpen_ball hlogarithm hexp hs]
  exact hderiv s hdistance

end

end GelfondSarnak.GRH
