module

public import GelfondSarnak.Differencing.Interval
public import GelfondSarnak.Fourier.GeometricSum

@[expose] public section

/-! # Exact interval geometric bounds in the paper's character convention -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak

open scoped BigOperators ComplexConjugate

/-- Paper: a:weyl. Integer multiples in the real character agree with circle Fourier modes. -/
theorem e_int_mul_eq_fourier (α : ℝ) (n : ℤ) :
    e (α * n) = fourier n (α : UnitAddCircle) := by
  rw [e_eq_exp, fourier_coe_apply]
  congr 1
  push_cast
  ring

/-- Paper: a:weyl. The exact starting phase and normalized geometric sum on any integer interval. -/
theorem intervalMean_linear (A : ℤ) (L : ℕ) (α β : ℝ) :
    intervalMean A L (fun y => e (α * y + β)) =
      (L : ℂ)⁻¹ * e (α * A + β) * ∑ n : Fin L, fourier (n.val : ℤ) (α : UnitAddCircle) := by
  unfold intervalMean intervalSum
  have he (n : ℕ) : e (α * (A + (n : ℤ)) + β) =
      e (α * A + β) * fourier (n : ℤ) (α : UnitAddCircle) := by
    rw [← e_int_mul_eq_fourier, ← e_add]
    congr 1
    push_cast
    ring
  simp_rw [Int.cast_add, he]
  rw [← Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  ring

/-- Paper: a:weyl. Every nonintegral linear phase has normalized geometric decay with constant
`1/2`. -/
theorem norm_intervalMean_linear_le {L : ℕ} (hL : 0 < L) (A : ℤ) (α β : ℝ)
    (hα : 0 < circleNorm α) :
    ‖intervalMean A L (fun y => e (α * y + β))‖ ≤ 1 / (2 * L * circleNorm α) := by
  rw [intervalMean_linear, norm_mul, norm_mul, norm_e, mul_one, norm_inv,
    Complex.norm_natCast]
  have hs := Fourier.norm_fourier_sum_le_inv L (α : UnitAddCircle) hα
  calc
    (L : ℝ)⁻¹ * ‖∑ n : Fin L, fourier (n.val : ℤ) (α : UnitAddCircle)‖ ≤
        (L : ℝ)⁻¹ * (1 / (2 * circleNorm α)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 1 / (2 * L * circleNorm α) := by ring

/-- Paper: a:weyl. A positive lower bound for the linear slope gives uniform normalized decay. -/
theorem norm_intervalMean_linear_le_of_lower {L : ℕ} (hL : 0 < L) (A : ℤ)
    (α β gap : ℝ) (hgap : 0 < gap) (hα : gap ≤ circleNorm α) :
    ‖intervalMean A L (fun y => e (α * y + β))‖ ≤ 1 / (2 * L * gap) := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  exact (norm_intervalMean_linear_le hL A α β (hgap.trans_le hα)).trans
    (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hα (by positivity)))

end GelfondSarnak
