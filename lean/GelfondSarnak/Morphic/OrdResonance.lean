import GelfondSarnak.Morphic.OrdSVF

/-!
# The limiting profiles of an ordered list and the finiteness of its resonance set

Paper, Appendix E, proof of Lemma `d:ordered-lists`, case `0 < L < ∞`: with
`z(u) = z₀ + z₁ u` (`α + (1-α)u` or `1 - (1-α)u`), the limiting length profile is
`B(u) = c z(u)^d`, the limiting start profile is `E(u) = X + Z ∫_0^u B` and the limiting
frequency is `ω(u) = σ B(u)/E(u)`. "The resonance equation `ω(u) ∈ 2πℤ` holds on only a finite
set": for `z₁ ≠ 0` the level equation is a polynomial equation in `z(u)` whose coefficient of
`z^d` is `σc ≠ 0`; for `z₁ = 0` it is linear in `u` with slope `-2πn Z c z₀^d ≠ 0`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology Finset

/-- The limiting length profile `B(u) = c (z₀ + z₁ u)^d`. -/
def profB (c z0 z1 : ℝ) (d : ℕ) (u : ℝ) : ℝ := c * (z0 + z1 * u) ^ d

/-- The limiting start profile `E(u) = X + Z ∫_0^u B`. -/
def profE (c z0 z1 : ℝ) (d : ℕ) (X Z u : ℝ) : ℝ :=
  X + Z * ∫ r in (0 : ℝ)..u, profB c z0 z1 d r

/-- The limiting frequency `ω(u) = σ B(u) / E(u)`. -/
def profW (σ c z0 z1 : ℝ) (d : ℕ) (X Z u : ℝ) : ℝ :=
  σ * profB c z0 z1 d u / profE c z0 z1 d X Z u

theorem continuous_profB (c z0 z1 : ℝ) (d : ℕ) : Continuous (profB c z0 z1 d) := by
  unfold profB; fun_prop

theorem integral_profB_of_ne (c z0 z1 : ℝ) (d : ℕ) (hz : z1 ≠ 0) (u : ℝ) :
    ∫ r in (0 : ℝ)..u, profB c z0 z1 d r =
      c * ((z0 + z1 * u) ^ (d + 1) - z0 ^ (d + 1)) / ((d + 1) * z1) := by
  unfold profB
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_mul (fun x => x ^ d) hz z0, integral_pow, mul_zero,
    add_zero, smul_eq_mul]
  field_simp

theorem integral_profB_of_eq (c z0 : ℝ) (d : ℕ) (u : ℝ) :
    ∫ r in (0 : ℝ)..u, profB c z0 0 d r = c * z0 ^ d * u := by
  unfold profB
  simp only [zero_mul, add_zero, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  ring

theorem continuous_profE (c z0 z1 : ℝ) (d : ℕ) (X Z : ℝ) :
    Continuous (profE c z0 z1 d X Z) := by
  unfold profE
  have h : Continuous fun u => ∫ r in (0 : ℝ)..u, profB c z0 z1 d r :=
    intervalIntegral.continuous_primitive (μ := MeasureTheory.volume)
      (fun a b => (continuous_profB c z0 z1 d).intervalIntegrable a b) 0
  fun_prop

theorem profB_nonneg {c z0 z1 : ℝ} (d : ℕ) (hc : 0 ≤ c) {u : ℝ} (hz : 0 ≤ z0 + z1 * u) :
    0 ≤ profB c z0 z1 d u := by
  unfold profB; positivity

theorem integral_profB_nonneg {c z0 z1 : ℝ} (d : ℕ) (hc : 0 ≤ c) (hz0 : 0 ≤ z0)
    (hz1 : 0 ≤ z0 + z1) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ ∫ r in (0 : ℝ)..u, profB c z0 z1 d r := by
  refine intervalIntegral.integral_nonneg hu.1 fun r hr => profB_nonneg d hc ?_
  have h1 : r ≤ 1 := hr.2.trans hu.2
  nlinarith [hr.1]

theorem le_profE {c z0 z1 : ℝ} (d : ℕ) (hc : 0 ≤ c) (hz0 : 0 ≤ z0) (hz1 : 0 ≤ z0 + z1)
    (X : ℝ) {Z : ℝ} (hZ : 0 ≤ Z) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    X ≤ profE c z0 z1 d X Z u := by
  unfold profE
  have := integral_profB_nonneg d hc hz0 hz1 hu
  nlinarith

theorem continuousOn_profW (σ c z0 z1 : ℝ) (d : ℕ) (X Z : ℝ)
    (hE : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < profE c z0 z1 d X Z u) :
    ContinuousOn (profW σ c z0 z1 d X Z) (Set.Icc 0 1) := by
  unfold profW
  refine ContinuousOn.div ((continuous_const.mul (continuous_profB c z0 z1 d)).continuousOn)
    (continuous_profE c z0 z1 d X Z).continuousOn fun u hu => (hE u hu).ne'

/-- Paper, Appendix E, proof of Lemma `d:ordered-lists`: "The resonance equation
`ω(u) ∈ 2πℤ` holds on only a finite set". -/
theorem finite_resonance {σ c z0 z1 X Z : ℝ} {d : ℕ} (hd : 1 ≤ d) (hc : 0 < c) (hσ : σ ≠ 0)
    (hE : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < profE c z0 z1 d X Z u)
    (hz : z1 ≠ 0 ∨ (z0 ≠ 0 ∧ 0 < Z)) (n : ℤ) :
    {u ∈ Set.Icc (0 : ℝ) 1 | profW σ c z0 z1 d X Z u = 2 * Real.pi * n}.Finite := by
  by_cases hz1 : z1 ≠ 0
  · -- a polynomial equation in `w = z₀ + z₁ u`
    set a : ℝ := 2 * Real.pi * n * (Z * c / ((d + 1) * z1)) with ha
    set e : ℝ := 2 * Real.pi * n * (X - Z * c * z0 ^ (d + 1) / ((d + 1) * z1)) with he
    let p : Polynomial ℝ := Polynomial.C (σ * c) * Polynomial.X ^ d -
      Polynomial.C a * Polynomial.X ^ (d + 1) - Polynomial.C e
    have hp : p ≠ 0 := by
      intro h0
      have h1 := congrArg (fun q : Polynomial ℝ => q.coeff d) h0
      simp only [p, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C,
        Polynomial.coeff_zero] at h1
      simp only [show (d = d + 1) = False from eq_false (by omega),
        show (d = 0) = False from eq_false (by omega), ↓reduceIte, sub_zero] at h1
      exact mul_ne_zero hσ hc.ne' h1
    have hsub : {u ∈ Set.Icc (0 : ℝ) 1 | profW σ c z0 z1 d X Z u = 2 * Real.pi * n} ⊆
        (fun u => z0 + z1 * u) ⁻¹' {x | p.IsRoot x} := by
      intro u ⟨hu, hω⟩
      have hEu := (hE u hu).ne'
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Polynomial.IsRoot, p,
        Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
      unfold profW at hω
      rw [div_eq_iff hEu] at hω
      unfold profE at hω
      rw [integral_profB_of_ne c z0 z1 d hz1 u] at hω
      unfold profB at hω
      rw [ha, he]
      have hd1 : ((d : ℝ) + 1) * z1 ≠ 0 := mul_ne_zero (by positivity) hz1
      field_simp at hω ⊢
      linear_combination hω
    refine Set.Finite.subset (Set.Finite.preimage ?_ (Polynomial.finite_setOfPred_isRoot hp)) hsub
    intro x _ y _ hxy
    have : z1 * x = z1 * y := by simpa using hxy
    exact mul_left_cancel₀ hz1 this
  · -- `z₁ = 0`: a linear equation in `u`
    push Not at hz1
    obtain ⟨hz0, hZ⟩ := hz.resolve_left (not_not.mpr hz1)
    · subst hz1
      have hcz : c * z0 ^ d ≠ 0 := mul_ne_zero hc.ne' (pow_ne_zero _ hz0)
      by_cases hn : (n : ℝ) = 0
      · refine Set.Finite.subset Set.finite_empty fun u ⟨hu, hω⟩ => ?_
        unfold profW profB at hω
        rw [hn, mul_zero, div_eq_zero_iff] at hω
        rcases hω with h | h
        · simp only [zero_mul, add_zero] at h
          exact mul_ne_zero hσ hcz h
        · exact (hE u hu).ne' h
      · refine Set.Finite.subset (Set.finite_singleton
          ((σ * (c * z0 ^ d) / (2 * Real.pi * n) - X) / (Z * (c * z0 ^ d)))) ?_
        intro u ⟨hu, hω⟩
        have hEu := (hE u hu).ne'
        unfold profW at hω
        rw [div_eq_iff hEu] at hω
        unfold profE at hω
        rw [integral_profB_of_eq] at hω
        unfold profB at hω
        simp only [zero_mul, add_zero] at hω
        rw [Set.mem_singleton_iff]
        have h2 : 2 * Real.pi * n ≠ 0 := mul_ne_zero (by positivity) hn
        have h3 : Z * (c * z0 ^ d) ≠ 0 := mul_ne_zero hZ.ne' hcz
        rw [eq_div_iff h3, eq_sub_iff_add_eq, eq_div_iff h2]
        linear_combination (-1 : ℝ) * hω
