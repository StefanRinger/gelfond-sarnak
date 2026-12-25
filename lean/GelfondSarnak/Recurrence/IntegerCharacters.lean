module

public import GelfondSarnak.Recurrence.PositiveTensor
public import GelfondSarnak.Foundation.CombinedDefects

@[expose] public section

/-! # Integer frequencies and the circle norm in the return argument -/

set_option autoImplicit false

noncomputable section

open Finset Complex
open scoped BigOperators

namespace GelfondSarnak

/-- Paper: a:weyl-inverse. Changing an integer multiplier to its absolute
value preserves the circle norm. -/
theorem circleNorm_natAbs_mul (a : ℤ) (x : ℝ) :
    circleNorm ((a.natAbs : ℝ) * x) = circleNorm ((a : ℝ) * x) := by
  simpa only [circleNorm, ← nsmul_eq_mul, ← zsmul_eq_mul,
    AddCircle.coe_nsmul, AddCircle.coe_zsmul] using
    (norm_natAbs_smul (x : UnitAddCircle) a)

/-- Paper: a:weyl-inverse. The circle norm is sublinear under integer multiplication. -/
theorem circleNorm_int_mul_le (a : ℤ) (x : ℝ) :
    circleNorm ((a : ℝ) * x) ≤ (a.natAbs : ℝ) * circleNorm x := by
  rw [← circleNorm_natAbs_mul]
  exact circleNorm_nat_mul_le _ _

/-- Paper: a:weyl-inverse. Absolute integer powers preserve the circle norm. -/
theorem circleNorm_natAbs_pow_mul (a : ℤ) (k : ℕ) (x : ℝ) :
    circleNorm ((a.natAbs : ℝ) ^ k * x) = circleNorm ((a : ℝ) ^ k * x) := by
  simpa only [Int.natAbs_pow, Nat.cast_pow, Int.cast_pow] using
    circleNorm_natAbs_mul (a ^ k) x

/-- Paper: a:weyl-inverse. The circle Fourier convention agrees with the
real exponential convention at every integer frequency. -/
theorem fourier_real_argument (a : ℤ) (x : ℝ) :
    fourier a (x : UnitAddCircle) = e ((a : ℝ) * x) := by
  rw [e_eq_toCircle, fourier_apply]
  simp only [← zsmul_eq_mul, AddCircle.coe_zsmul]

namespace Recurrence

open Fourier

/-- Paper: a:weyl-inverse. A tensor character of monomial phases is a
single monomial phase with the integer linear combination as coefficient. -/
theorem tupleCharacter_monomial {m L : ℕ} (v : TupleFrequency m L)
    (α : Fin m → ℝ) (z : ℝ) (k : ℕ) :
    tupleCharacter v (fun i => ((α i * z ^ k : ℝ) : UnitAddCircle)) =
      e ((∑ i, ((v i).val : ℝ) * α i) * z ^ k) := by
  unfold tupleCharacter
  rw [Finset.sum_mul, e_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [fourier_real_argument]
  congr 1
  ring

/-- Paper: a:weyl-inverse. Explicit integer-vector output of the positive
finite Fourier selection, on an arbitrary finite probability space. -/
theorem exists_integer_mode_of_no_return {Ω : Type*} [Fintype Ω]
    (p : FiniteLaw Ω) {m L : ℕ} (hL : 0 < L) (r : ℝ)
    (hr : 0 < r) (hrone : r ≤ 1) (α : Fin m → ℝ) (z : Ω → ℝ) (k : ℕ)
    (hfar : ∀ ω, ∃ i, 2 * r < circleNorm (α i * z ω ^ k))
    (hcutoff : 1 / (4 * (L : ℝ) * r) < r ^ m / 2) :
    ∃ v : Fin m → ℤ, (∃ i, v i ≠ 0) ∧ (∀ i, |v i| < (L : ℤ)) ∧
      r ^ m / 2 < ‖p.complex (fun ω => e ((∑ i, (v i : ℝ) * α i) * z ω ^ k))‖ := by
  classical
  let I := centeredArc r hr.le hrone
  obtain ⟨v, hv, hlarge⟩ := exists_large_tuple_mode_of_no_return p hL I hr
    (centeredArc_norm_le r hr.le hrone)
    (fun ω i => ((α i * z ω ^ k : ℝ) : UnitAddCircle)) hfar hcutoff
  refine ⟨fun i => (v i).val, ?_, ?_, ?_⟩
  · by_contra hnone
    push_neg at hnone
    apply hv
    funext i
    apply Subtype.ext
    exact hnone i
  · intro i
    exact fejer_frequency_bound (v i).property
  · simpa only [tupleCharacter_monomial, I, centeredArc] using hlarge

end Recurrence
end GelfondSarnak
