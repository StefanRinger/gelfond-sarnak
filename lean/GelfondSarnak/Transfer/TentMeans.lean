module

public import GelfondSarnak.Transfer.TentExpansion
public import GelfondSarnak.Transfer.FiniteExpansion
public import GelfondSarnak.Transfer.IntervalWeights

@[expose] public section

/-! Mean-one and twisted-mean estimates for the actual normalized product of tents. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer
noncomputable section
open Classical

/-- Paper: b:sp-adm.
After genuine nonconstant character bounds are supplied, the mean of the
actual normalized tent product differs from one by the explicit Fourier
mass times the mode and truncation errors. -/
theorem productTent_mean_one {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : FiniteLaw κ) (radius : ι → ℝ) (hr : ∀ i, 0 < radius i)
    (hrhalf : ∀ i, radius i ≤ 1 / 2) (H : ℕ) (hH : 1 ≤ H)
    (coordinate : κ → ι → UnitAddCircle) {C : ℝ} (hC : 0 ≤ C)
    (hmode : ∀ k ∈ frequencyBox ι H, k ≠ 0 →
      ‖p.complex (fun u => productCirclePhase k (coordinate u))‖ ≤ C) :
    |p.real (fun u => productTentWeight radius (coordinate u)) - 1| ≤
      inverseRadiusProduct radius * C +
        inverseRadiusProduct radius * ∑ i, 2 / (radius i * H) := by
  have h := finite_expansion_mean_one (E := inverseRadiusProduct radius * ∑ i, 2 / (radius i * H))
    p (frequencyBox ι H) 0 (zero_mem_frequencyBox ι H)
    (productTentCoefficient radius) (fun k u => productCirclePhase k (coordinate u))
    (fun u => (productTentWeight radius (coordinate u) : ℂ)) hC
    (fun k _ => productTentCoefficient_nonneg radius hr k)
    (sum_productTentCoefficient_le radius hr hrhalf H)
    (productTentCoefficient_zero radius hr) (fun u => productCirclePhase_zero _)
    hmode (fun u => ?_)
  · rw [complex_of_real, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] at h
    exact h
  · rw [← productTentPolynomial_expansion]
    exact productTentWeight_truncation_error radius hr hrhalf H hH _

/-- Paper: b:sp-lin.
The same actual weight cancels against any unit-modulus twist once all
its shifted modes, including the zero weight mode, satisfy the stated bound. -/
theorem productTent_twisted_mean {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : FiniteLaw κ) (radius : ι → ℝ) (hr : ∀ i, 0 < radius i)
    (hrhalf : ∀ i, radius i ≤ 1 / 2) (H : ℕ) (hH : 1 ≤ H)
    (coordinate : κ → ι → UnitAddCircle) (twist : κ → ℂ)
    (htwist : ∀ u, ‖twist u‖ = 1) {C : ℝ} (hC : 0 ≤ C)
    (hmode : ∀ k ∈ frequencyBox ι H,
      ‖p.complex (fun u => productCirclePhase k (coordinate u) * twist u)‖ ≤ C) :
    ‖p.complex (fun u => (productTentWeight radius (coordinate u) : ℂ) * twist u)‖ ≤
      inverseRadiusProduct radius * C +
        inverseRadiusProduct radius * ∑ i, 2 / (radius i * H) := by
  apply finite_expansion_estimate p (frequencyBox ι H) (productTentCoefficient radius)
    (fun k u => productCirclePhase k (coordinate u) * twist u)
    (fun u => (productTentWeight radius (coordinate u) : ℂ) * twist u) hC
    (fun k _ => productTentCoefficient_nonneg radius hr k)
    (sum_productTentCoefficient_le radius hr hrhalf H) hmode
  intro u
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, ← productTentPolynomial_expansion, ← sub_mul, norm_mul, htwist u, mul_one]
  exact productTentWeight_truncation_error radius hr hrhalf H hH _

end
end GelfondSarnak.Transfer
