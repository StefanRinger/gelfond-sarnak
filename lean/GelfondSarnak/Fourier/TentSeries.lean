module

public import GelfondSarnak.Fourier.TentCoefficients

@[expose] public section

/-! # The absolutely convergent Fourier series of the actual periodic tent -/

set_option autoImplicit false
noncomputable section
open Complex MeasureTheory
open scoped BigOperators

namespace GelfondSarnak.Fourier

/-- Paper: Fourier tools. The real tent coefficients are summable. -/
theorem summable_tentCoefficient {r : ℝ} (hr : 0 < r) :
    Summable (tentCoefficient r) := by
  have hp : Summable (fun n : ℤ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)
  have hz : Summable (fun n : ℤ => if n = 0 then r else 0) := (hasSum_ite_eq 0 r).summable
  have hm := hz.add (hp.mul_left (1 / r))
  apply Summable.of_nonneg_of_le (tentCoefficient_nonneg hr) _ hm
  intro n
  by_cases hn : n = 0
  · subst n
    simp [tentCoefficient_zero]
  · simp only [hn, ite_false, zero_add]
    convert tentCoefficient_le_inv_sq hr n hn using 1 <;> ring

/-- Paper: Fourier tools, b:sp-upperdraw.
The Fourier series of the genuine tent converges at every circle point. -/
theorem hasSum_circleTent {r : ℝ} (hr : 0 < r) (hrhalf : r ≤ 1 / 2) (x : UnitAddCircle) :
    HasSum (fun n : ℤ => (tentCoefficient r n : ℂ) * fourier n x) (circleTent r x : ℂ) := by
  let F : C(UnitAddCircle, ℂ) := ⟨fun x => (circleTent r x : ℂ),
    Complex.continuous_ofReal.comp (continuous_circleTent r)⟩
  have hc : ∀ n : ℤ, fourierCoeff F n = (tentCoefficient r n : ℂ) :=
    fun n => fourierCoeff_circleTent hr hrhalf n
  have hs : Summable (fourierCoeff F) := by
    exact (Complex.summable_ofReal.mpr (summable_tentCoefficient hr)).congr (fun n => (hc n).symm)
  have h := has_pointwise_sum_fourier_series_of_summable hs x
  change HasSum (fun n : ℤ => fourierCoeff F n * fourier n x) (circleTent r x : ℂ) at h
  simpa only [hc] using h

/-- Paper: Fourier tools, b:sp-upperdraw, b:sp-lowerdraw.
The nonnegative Fourier coefficients have total mass exactly one. -/
theorem hasSum_tentCoefficient_one {r : ℝ} (hr : 0 < r) (hrhalf : r ≤ 1 / 2) :
    HasSum (tentCoefficient r) 1 := by
  have h := hasSum_circleTent hr hrhalf 0
  have hz (n : ℤ) : fourier n (0 : UnitAddCircle) = 1 := by
    rw [show (0 : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) by simp,
      fourier_real_argument]
    simp
  simp only [hz, mul_one, circleTent_zero hr, Complex.ofReal_one] at h
  exact Complex.hasSum_ofReal.mp h

/-- Paper: Fourier tools. -/
theorem tsum_tentCoefficient {r : ℝ} (hr : 0 < r) (hrhalf : r ≤ 1 / 2) :
    ∑' n : ℤ, tentCoefficient r n = 1 := (hasSum_tentCoefficient_one hr hrhalf).tsum_eq

/-- Paper: Fourier tools. Every finite truncation has coefficient mass at most one. -/
theorem sum_tentCoefficient_le_one {r : ℝ} (hr : 0 < r) (hrhalf : r ≤ 1 / 2)
    (S : Finset ℤ) : ∑ n ∈ S, tentCoefficient r n ≤ 1 := by
  rw [← tsum_tentCoefficient hr hrhalf]
  exact (summable_tentCoefficient hr).sum_le_tsum S (fun n _ => tentCoefficient_nonneg hr n)

/-- Paper: Fourier tools. Every Fourier summand has exactly its coefficient norm. -/
theorem norm_tent_fourier_term {r : ℝ} (hr : 0 < r) (n : ℤ) (x : UnitAddCircle) :
    ‖(tentCoefficient r n : ℂ) * fourier n x‖ = tentCoefficient r n := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tentCoefficient_nonneg hr n)]
  simp

end GelfondSarnak.Fourier
