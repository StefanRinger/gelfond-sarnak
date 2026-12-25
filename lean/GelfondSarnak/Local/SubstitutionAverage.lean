module

public import GelfondSarnak.Differencing.Interval
public import GelfondSarnak.Probability.Kernels

@[expose] public section

/-! # Exact interval substitution costs before any modulus is moved inward -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Local

open Classical
open scoped BigOperators

/-- Paper: b:sp-subs. A prefix-dependent mixture of integer translations pays exactly the original
two-endpoint cost. Every coefficient and auxiliary law is fixed before averaging the translated
coordinate. -/
theorem finite_interval_substitution_error {ι : Type*} [Fintype ι]
    (law : FiniteLaw ι) (A : ι → ℤ) (L : ℕ) (shift : ι → ℤ)
    (f : ι → ℤ → ℂ) (hf : ∀ i y, ‖f i y‖ ≤ 1) :
    ‖law.complex (fun i => intervalMean (A i + shift i) L (f i)) -
      law.complex (fun i => intervalMean (A i) L (f i))‖ ≤
        law.real (fun i => 2 * ((shift i).natAbs : ℝ) / L) := by
  rw [← law.complex_sub]
  exact (law.norm_complex_le _).trans
    (law.real_mono (fun i => norm_intervalMean_shift_le (A i) L (shift i) (f i) (hf i)))

/-- Paper: b:sp-subs. A common absolute shift budget is uniform in every fixed prefix and every
bounded test function. -/
theorem finite_interval_substitution_bound {ι : Type*} [Fintype ι]
    (law : FiniteLaw ι) (A : ι → ℤ) (L : ℕ) (shift : ι → ℤ)
    (f : ι → ℤ → ℂ) (hf : ∀ i y, ‖f i y‖ ≤ 1)
    {B : ℝ} (hshift : ∀ i, |(shift i : ℝ)| ≤ B) :
    ‖law.complex (fun i => intervalMean (A i + shift i) L (f i)) -
      law.complex (fun i => intervalMean (A i) L (f i))‖ ≤ 2 * B / L := by
  apply (finite_interval_substitution_error law A L shift f hf).trans
  apply law.real_le_const
  intro i
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg L)
  exact mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_natAbs, Int.cast_abs] using hshift i) (by norm_num)

/-- Paper: b:sp-subs. The same estimate applies while the shift remains inside the test function, on
the original unchanged interval. -/
theorem finite_function_substitution_bound {ι : Type*} [Fintype ι]
    (law : FiniteLaw ι) (A : ι → ℤ) (L : ℕ) (shift : ι → ℤ)
    (f : ι → ℤ → ℂ) (hf : ∀ i y, ‖f i y‖ ≤ 1)
    {B : ℝ} (hshift : ∀ i, |(shift i : ℝ)| ≤ B) :
    ‖law.complex (fun i => intervalMean (A i) L (fun x => f i (x + shift i))) -
      law.complex (fun i => intervalMean (A i) L (f i))‖ ≤ 2 * B / L := by
  simp only [intervalMean_shift]
  exact finite_interval_substitution_bound law A L shift f hf hshift

/-- Paper: b:sp-subs. A finite ordered chain of actual interval substitutions accumulates only its
endpoint errors. -/
theorem substitution_chain_error (means : ℕ → ℂ) (error : ℕ → ℝ) (count : ℕ)
    (hstep : ∀ j < count, ‖means (j + 1) - means j‖ ≤ error j) :
    ‖means count - means 0‖ ≤ ∑ j ∈ Finset.range count, error j := by
  induction count with
  | zero => simp
  | succ count ih =>
    have hprev := ih (fun j hj => hstep j (by omega))
    have hcurrent := hstep count (by omega)
    rw [Finset.sum_range_succ]
    have heq : means (count + 1) - means 0 =
        (means count - means 0) + (means (count + 1) - means count) := by ring
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add hprev hcurrent)

/-- Real interval expectations are the real parts of the same original complex averages. -/
theorem intervalMean_real_part (A : ℤ) (L : ℕ) (f : ℤ → ℝ) :
    (intervalMean A L (fun x => (f x : ℂ))).re =
      (L : ℝ)⁻¹ * ∑ n ∈ Finset.range L, f (A + (n : ℤ)) := by
  simp [intervalMean, intervalSum, Complex.mul_re]

/-- Paper: b:sp-subs. Original real event averages obey the identical substitution cost; no absolute
value is moved inside the coordinate mean. -/
theorem real_interval_substitution_bound {ι : Type*} [Fintype ι]
    (law : FiniteLaw ι) (A : ι → ℤ) (L : ℕ) (shift : ι → ℤ)
    (f : ι → ℤ → ℝ) (hf : ∀ i y, |f i y| ≤ 1)
    {B : ℝ} (hshift : ∀ i, |(shift i : ℝ)| ≤ B) :
    |law.real (fun i => (L : ℝ)⁻¹ * ∑ n ∈ Finset.range L, f i (A i + (n : ℤ) + shift i)) -
      law.real (fun i => (L : ℝ)⁻¹ * ∑ n ∈ Finset.range L, f i (A i + (n : ℤ)))| ≤ 2 * B / L := by
  have h := finite_function_substitution_bound law A L shift
    (fun i y => (f i y : ℂ)) (fun i y => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hf i y) hshift
  have hr := (Complex.abs_re_le_norm _).trans h
  simpa only [Complex.sub_re, FiniteLaw.complex_re, intervalMean_real_part] using hr

end GelfondSarnak.Local
