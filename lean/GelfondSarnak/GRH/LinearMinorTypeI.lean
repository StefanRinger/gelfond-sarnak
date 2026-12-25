import GelfondSarnak.Arithmetic.TransferInterface
import GelfondSarnak.Differencing.Linear
import Mathlib.Algebra.BigOperators.Intervals

/-! # The complete Type-I side of the linear minor arcs

The minor-arc exclusion itself supplies the required small-multiplier
separation.
-/

set_option autoImplicit false

namespace GelfondSarnak.GRH

noncomputable section

open scoped BigOperators

/-- Paper: a:linear-minor. An actual natural interval has the unnormalized
geometric bound, with arbitrary constant phase and both endpoints retained. -/
theorem linear_sum_Icc_le (lower upper : ℕ) (alpha beta : ℝ)
    (halpha : 0 < circleNorm alpha) :
    ‖∑ n ∈ Finset.Icc lower upper, e (alpha * (n : ℝ) + beta)‖ ≤
      1 / (2 * circleNorm alpha) := by
  have hinterval : Finset.Icc lower upper = Finset.Ico lower (upper + 1) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hinterval, Finset.sum_Ico_eq_sum_range]
  have hphase (n : ℕ) :
      e (alpha * ((lower + n : ℕ) : ℝ) + beta) =
        e (alpha * (lower : ℝ) + beta) *
          fourier (n : ℤ) (alpha : UnitAddCircle) := by
    rw [← e_int_mul_eq_fourier, ← e_add]
    congr 1
    push_cast
    ring
  simp_rw [hphase]
  rw [← Finset.mul_sum, norm_mul, norm_e, one_mul,
    ← Fin.sum_univ_eq_sum_range]
  exact Fourier.norm_fourier_sum_le_inv _ _ halpha

/-- Paper: a:linear-minor. The geometric bound holds for every finite
order-connected set, including the empty set. -/
theorem linear_sum_ordConnected_le (indices : Finset ℕ)
    (hconnected : Set.OrdConnected (indices : Set ℕ)) (alpha beta : ℝ)
    (halpha : 0 < circleNorm alpha) :
    ‖∑ n ∈ indices, e (alpha * (n : ℝ) + beta)‖ ≤
      1 / (2 * circleNorm alpha) := by
  classical
  by_cases hempty : indices = ∅
  · simp only [hempty, Finset.sum_empty, norm_zero]
    positivity
  have hne : indices.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
  have heq : indices = Finset.Icc (indices.min' hne) (indices.max' hne) := by
    ext n
    constructor
    · intro hn
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hn, Finset.le_max' _ _ hn⟩
    · intro hn
      exact hconnected.out (Finset.min'_mem _ _) (Finset.max'_mem _ _)
        (Finset.mem_Icc.mp hn)
  rw [heq]
  exact linear_sum_Icc_le _ _ _ _ halpha

/-- Paper: a:linear-minor. Excluding all small rational denominators
gives separation for every multiplier in that range, by rounding its phase. -/
theorem linear_minor_circle_lower {X R alpha : ℝ} (hX : 0 < X)
    (minor : ∀ (numerator : ℤ) (modulus : ℕ), 1 ≤ modulus → (modulus : ℝ) ≤ R →
      R < |alpha - (numerator : ℝ) / (modulus : ℝ)| * X)
    {multiplier : ℕ} (hm : 1 ≤ multiplier) (hmR : (multiplier : ℝ) ≤ R) :
    (multiplier : ℝ) * R / X < circleNorm ((multiplier : ℝ) * alpha) := by
  have hmpos : (0 : ℝ) < multiplier := by exact_mod_cast hm
  have hround := minor (round ((multiplier : ℝ) * alpha)) multiplier hm hmR
  have hidentity :
      |alpha - (round ((multiplier : ℝ) * alpha) : ℝ) / (multiplier : ℝ)| *
        (multiplier : ℝ) = circleNorm ((multiplier : ℝ) * alpha) := by
    rw [circleNorm_eq_abs_sub_round]
    calc
      _ = |(alpha - (round ((multiplier : ℝ) * alpha) : ℝ) /
          (multiplier : ℝ)) * (multiplier : ℝ)| := by
        rw [abs_mul, abs_of_pos hmpos]
      _ = _ := by
        congr 1
        field_simp <;> ring
  apply (div_lt_iff₀ hX).mpr
  have hscaled := mul_lt_mul_of_pos_right hround hmpos
  nlinarith [hidentity]

/-- Paper: a:linear-minor. The full Type-I input follows directly from
the actual minor-arc exclusion. The stronger error `R⁻¹` is uniform in
every product cutoff and every constant phase. -/
theorem linear_minor_typeI {X R U alpha beta : ℝ} (hX : 0 < X) (hR : 0 < R)
    (hUR : U ^ 2 ≤ R)
    (minor : ∀ (numerator : ℤ) (modulus : ℕ), 1 ≤ modulus → (modulus : ℝ) ≤ R →
      R < |alpha - (numerator : ℝ) / (modulus : ℝ)| * X) :
    Arithmetic.TypeIEstimate X U R⁻¹ 1
      (fun n => e (alpha * (n : ℝ) + beta)) := by
  classical
  intro interval multiplier hm hmU
  have hmpos : (0 : ℝ) < multiplier := by exact_mod_cast hm
  have hgap := linear_minor_circle_lower hX minor hm (hmU.trans hUR)
  have hpositive : 0 < circleNorm ((multiplier : ℝ) * alpha) :=
    lt_trans (by positivity) hgap
  let indices := (Finset.Icc 1 ⌊2 * X⌋₊).filter
    (fun n => multiplier * n ∈ interval.indices)
  have hconnected : Set.OrdConnected (indices : Set ℕ) := by
    refine ⟨fun a ha b hb c hc => ?_⟩
    simp only [indices, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha hb ⊢
    refine ⟨⟨ha.1.1.trans hc.1, hc.2.trans hb.1.2⟩, ?_⟩
    exact interval.orderConnected.out ha.2 hb.2
      ⟨Nat.mul_le_mul_left multiplier hc.1, Nat.mul_le_mul_left multiplier hc.2⟩
  have heq : Arithmetic.typeISum (fun n => e (alpha * (n : ℝ) + beta))
      interval multiplier =
      ∑ n ∈ indices, e (((multiplier : ℝ) * alpha) * (n : ℝ) + beta) := by
    unfold Arithmetic.typeISum
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    split_ifs <;> simp only [Nat.cast_mul]
    congr 1
    ring
  rw [heq]
  apply (linear_sum_ordConnected_le indices hconnected _ beta hpositive).trans
  have hdenom : 0 < (multiplier : ℝ) * R / X := by positivity
  calc
    1 / (2 * circleNorm ((multiplier : ℝ) * alpha)) ≤
        1 / ((multiplier : ℝ) * R / X) := by
      apply one_div_le_one_div_of_le hdenom
      linarith
    _ = 1 * (X / (multiplier : ℝ)) * R⁻¹ := by
      field_simp

end

end GelfondSarnak.GRH
