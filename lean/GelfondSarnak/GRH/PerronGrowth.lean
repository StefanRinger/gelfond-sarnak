import GelfondSarnak.GRH.PerronBorel
import GelfondSarnak.GRH.PerronCenterBounds
import GelfondSarnak.GRH.LogBounds

/-!
# Sublinear vertical growth on the alternative Perron strip

Every point in `63/64 ≤ Re s ≤ 2` uses a disk centered at
`max (9/8) (Re s) + i Im s`. The entire outer disk is contained in the
original Paper disk, while the actual point lies in the smaller
Borel disk. This gives exponent `4/5` for triangular Perron inversion.
-/

set_option autoImplicit false

open Complex Metric Set
open scoped Classical Topology

namespace GelfondSarnak.GRH

noncomputable section

/-- The sublinear logarithmic bound at a fixed modulus and height. -/
def sublinearLogBound (modulus : ℕ) (height : ℝ) : ℝ :=
  (4 / 5 : ℝ) * Real.log (20 * (modulus : ℝ) * (2 + |height|)) +
    (9 / 5 : ℝ) * perronLogCenterConstant

/-- Paper: a:grh-progression. Every alternative outer disk is contained
in the original disk, uniformly in its allowed real center. -/
theorem perron_disk_subset_original {abscissa : ℝ}
    (hlower : (9 / 8 : ℝ) ≤ abscissa) (hupper : abscissa ≤ 2) (height : ℝ) :
    ball (⟨abscissa, height⟩ : ℂ) (1 / 2 : ℝ) ⊆
      ball (⟨2, height⟩ : ℂ) (7 / 5 : ℝ) := by
  have hcenters : ‖(⟨abscissa, height⟩ : ℂ) - (⟨2, height⟩ : ℂ)‖ ≤ (7 / 8 : ℝ) := by
    have heq : (⟨abscissa, height⟩ : ℂ) - (⟨2, height⟩ : ℂ) =
        ((abscissa - 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  intro s hs
  have hnorm : ‖s - (⟨abscissa, height⟩ : ℂ)‖ < (1 / 2 : ℝ) := by
    simpa only [mem_ball, dist_eq_norm] using hs
  have htriangle := norm_sub_le_norm_sub_add_norm_sub s
    (⟨abscissa, height⟩ : ℂ) (⟨2, height⟩ : ℂ)
  rw [mem_ball, dist_eq_norm]
  linarith

/-- Paper: a:grh-progression. The adaptive center remains in the
absolutely convergent half-plane and within the strict Borel radius. -/
theorem perron_adaptive_center {s : ℂ} (hlower : (63 / 64 : ℝ) ≤ s.re)
    (hupper : s.re ≤ 2) :
    (9 / 8 : ℝ) ≤ max (9 / 8 : ℝ) s.re ∧ max (9 / 8 : ℝ) s.re ≤ 2 ∧
      ‖s - (⟨max (9 / 8 : ℝ) s.re, s.im⟩ : ℂ)‖ ≤ (9 / 64 : ℝ) := by
  refine ⟨le_max_left _ _, max_le (by norm_num) hupper, ?_⟩
  have heq : s - (⟨max (9 / 8 : ℝ) s.re, s.im⟩ : ℂ) =
      ((s.re - max (9 / 8 : ℝ) s.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  rw [heq, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr (le_max_right _ _))]
  have hmax : max (9 / 8 : ℝ) s.re ≤ s.re + 9 / 64 := by
    apply max_le <;> linarith
  linarith

/-- Paper: a:grh-progression. The actual regularized L-function has a
normalized logarithm with sublinear vertical growth on every alternative disk. -/
theorem exists_regularizedL_sublinear_log
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet)
    {modulus : ℕ} [NeZero modulus] (character : DirichletCharacter ℂ modulus)
    {abscissa : ℝ} (hlower : (9 / 8 : ℝ) ≤ abscissa) (hupper : abscissa ≤ 2)
    (height : ℝ) :
    ∃ logarithm : ℂ → ℂ,
      DifferentiableOn ℂ logarithm (ball (⟨abscissa, height⟩ : ℂ) (1 / 2 : ℝ)) ∧
      EqOn (Complex.exp ∘ logarithm) (regularizedL character)
        (ball (⟨abscissa, height⟩ : ℂ) (1 / 2 : ℝ)) ∧
      (∀ s : ℂ, ‖s - (⟨abscissa, height⟩ : ℂ)‖ ≤ (1 / 7 : ℝ) →
        ‖logarithm s‖ ≤ sublinearLogBound modulus height) := by
  have hsubset := perron_disk_subset_original hlower hupper height
  have hhalf : ball (⟨abscissa, height⟩ : ℂ) (1 / 2 : ℝ) ⊆ grhHalfPlane :=
    hsubset.trans (progression_disk_subset_halfPlane height)
  have hcenter : (1 / 2 : ℝ) < (⟨abscissa, height⟩ : ℂ).re := by
    change (1 / 2 : ℝ) < abscissa
    linarith
  obtain ⟨logarithm, hdifferentiable, hexp, hnormalized⟩ :=
    exists_holomorphicLog_ball (by norm_num : (0 : ℝ) < 1 / 2)
      ((differentiableOn_regularizedL character).mono hhalf)
      (fun z hz => regularizedL_ne_zero hGRH character (hhalf hz))
      (Complex.exp_log (regularizedL_ne_zero hGRH character hcenter))
  have hmodulus : (1 : ℝ) ≤ modulus := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne modulus)
  have hsize : 1 < 20 * (modulus : ℝ) * (2 + |height|) := by
    nlinarith [mul_nonneg (by positivity : 0 ≤ (modulus : ℝ)) (abs_nonneg height)]
  refine ⟨logarithm, hdifferentiable, hexp, ?_⟩
  intro s hs
  apply norm_logBranch_sublinear_le (Real.log_pos hsize) hdifferentiable
    (fun z hz => hexp hz) _ _ hs
  · intro z hz
    rw [Real.exp_log (zero_lt_one.trans hsize)]
    exact norm_regularizedL_disk_le character height (hsubset hz)
  · rw [hnormalized]
    exact norm_log_regularizedL_perron_center_le character hlower

/-- Paper: a:grh-progression. The inverse regularized L-function has
vertical growth exponent `4/5` on the entire alternative Perron strip. -/
theorem norm_inv_regularizedL_sublinear_le
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet)
    {modulus : ℕ} [NeZero modulus] (character : DirichletCharacter ℂ modulus)
    {s : ℂ} (hlower : (63 / 64 : ℝ) ≤ s.re) (hupper : s.re ≤ 2) :
    ‖(regularizedL character s)⁻¹‖ ≤
      Real.exp ((9 / 5 : ℝ) * perronLogCenterConstant) *
        (20 * (modulus : ℝ) * (2 + |s.im|)) ^ (4 / 5 : ℝ) := by
  obtain ⟨hcenterlower, hcenterupper, hdistance⟩ := perron_adaptive_center hlower hupper
  obtain ⟨logarithm, hdifferentiable, hexp, hbound⟩ :=
    exists_regularizedL_sublinear_log hGRH character hcenterlower hcenterupper s.im
  have hs : s ∈ ball (⟨max (9 / 8 : ℝ) s.re, s.im⟩ : ℂ) (1 / 2 : ℝ) := by
    rw [mem_ball, dist_eq_norm]
    linarith
  have hinner : ‖s - (⟨max (9 / 8 : ℝ) s.re, s.im⟩ : ℂ)‖ ≤ (1 / 7 : ℝ) := by linarith
  have hreal : -(logarithm s).re ≤ ‖logarithm s‖ :=
    (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  have hsizepos : 0 < 20 * (modulus : ℝ) * (2 + |s.im|) := by
    have hm : 0 < modulus := Nat.pos_of_ne_zero (NeZero.ne modulus)
    positivity
  calc
    _ = Real.exp (-(logarithm s).re) := by
      rw [← hexp hs]
      change ‖(Complex.exp (logarithm s))⁻¹‖ = _
      rw [norm_inv, Complex.norm_exp, Real.exp_neg]
    _ ≤ Real.exp (sublinearLogBound modulus s.im) :=
      Real.exp_le_exp.mpr (hreal.trans (hbound s hinner))
    _ = _ := by
      rw [sublinearLogBound, Real.exp_add, Real.rpow_def_of_pos hsizepos,
        mul_comm (4 / 5 : ℝ) (Real.log (20 * (modulus : ℝ) * (2 + |s.im|)))]
      ring

/-- Paper: a:grh-progression. The actual logarithmic derivative on the
alternative strip has the explicit Cauchy constant `2048`. -/
theorem norm_logDeriv_regularizedL_sublinear_le
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet)
    {modulus : ℕ} [NeZero modulus] (character : DirichletCharacter ℂ modulus)
    {s : ℂ} (hlower : (63 / 64 : ℝ) ≤ s.re) (hupper : s.re ≤ 2) :
    ‖deriv (regularizedL character) s / regularizedL character s‖ ≤
      2048 * sublinearLogBound modulus s.im := by
  obtain ⟨hcenterlower, hcenterupper, hdistance⟩ := perron_adaptive_center hlower hupper
  obtain ⟨logarithm, hdifferentiable, hexp, hbound⟩ :=
    exists_regularizedL_sublinear_log hGRH character hcenterlower hcenterupper s.im
  have hs : s ∈ ball (⟨max (9 / 8 : ℝ) s.re, s.im⟩ : ℂ) (1 / 2 : ℝ) := by
    rw [mem_ball, dist_eq_norm]
    linarith
  rw [logBranch_deriv_eq isOpen_ball hdifferentiable hexp hs]
  exact norm_deriv_logBranch_sublinear_le hdifferentiable hbound hdistance

end

end GelfondSarnak.GRH
