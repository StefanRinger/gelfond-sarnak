import GelfondSarnak.PisotNumeration.CLocCancel
import GelfondSarnak.PisotNumeration.CLocHolder
import GelfondSarnak.PisotNumeration.CUpStatement

/-!
# The van der Corput shell of the lower elimination

Paper, c:pisot-lower-elimination (proof): "Apply the shifted Cauchy–Schwarz inequality once
per discarded factor with its independent direction law. … Taking the fixed `2^J`-th root and
using Hölder over the bounded data mass proves the assertion."

* `clow_cupMean_eq`: the mean `cupMean T` over `[1, T]` is the interval mean `intervalMean 1 T`;
* `clow_vdc`: `cloc_vdc_cancel` for `cupMean`;
* `clow_holder_root`: `∑ m X ≤ ((∑ m)^{q−1} ∑ m X^q)^{1/q}`;
* `clow_shell`: the integrated lower mean is bounded by the `2^a`-th root of the integrated
  vdC bounds.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak

theorem clow_cupMean_eq (T : ℕ) (f : ℤ → ℂ) : cupMean T f = intervalMean 1 T f := by
  unfold cupMean intervalMean intervalSum
  congr 1
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun n _ => ?_
  push_cast
  ring_nf

/-- Paper, c:pisot-lower-elimination (proof): shifted Cauchy–Schwarz once per discarded factor
and cancellation outside the exceptional sets, for the mean over `[1, T]`. -/
theorem clow_vdc {a B T : ℕ} (ha : 0 < a) (hT : 0 < T) (p : Fin a → FiniteLaw (Fin B))
    (R : ℤ → ℂ) (hR : ∀ y, ‖R y‖ ≤ 1) (U : Fin a → ℤ → ℂ) (hU : ∀ j y, ‖U j y‖ = 1)
    (Good : (Fin a → ℤ) → ℤ → Prop) [∀ b, DecidablePred (Good b)]
    (hGood : ∀ b y, Good b y → CLocEdgeGood U b y) :
    ‖cupMean T (fun t => R t * ∏ j, U j t)‖ ^ (2 ^ a) ≤
      (FiniteLaw.independent (fun j => (p j).prod (p j))).real
        (fun v => ‖intervalMean 1 T (complexCube R (fun j => drawDifference (v j)))‖) +
      2 * (FiniteLaw.independent (fun j => (p j).prod (p j))).real
        (fun v => (T : ℝ)⁻¹ * ((Finset.range T).filter
          fun n : ℕ => ¬ Good (fun j => drawDifference (v j)) (1 + (n : ℤ))).card) +
      vdError a B T := by
  rw [clow_cupMean_eq]
  exact cloc_vdc_cancel ha hT p 1 R hR U hU Good hGood

/-- Hölder with a root: `∑ m X ≤ ((∑ m)^{q−1} ∑ m X^q)^{1/q}`. -/
theorem clow_holder_root {ι : Type} [Fintype ι] (m X : ι → ℝ) (hm : ∀ i, 0 ≤ m i)
    (hX : ∀ i, 0 ≤ X i) (q : ℕ) (hq : 1 ≤ q) :
    ∑ i, m i * X i ≤ ((∑ i, m i) ^ (q - 1) * ∑ i, m i * X i ^ q) ^ (1 / (q : ℝ)) := by
  have hy : 0 ≤ ∑ i, m i * X i := Finset.sum_nonneg fun i _ => mul_nonneg (hm i) (hX i)
  have h := cloc_holder m X hm hX q hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  calc ∑ i, m i * X i = ((∑ i, m i * X i) ^ q) ^ (1 / (q : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hy, mul_one_div_cancel hq0.ne', Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow (pow_nonneg hy q) h (by positivity)

/-- Paper, c:pisot-lower-elimination (proof): Hölder over the data mass after the `2^a`-fold
differencing. -/
theorem clow_shell {Ω : Type} [Fintype Ω] (mass : Ω → ℝ) (hm : ∀ ω, 0 ≤ mass ω)
    (Y X : Ω → ℝ) (hY : ∀ ω, 0 ≤ Y ω) (a : ℕ) (hYX : ∀ ω, Y ω ^ (2 ^ a) ≤ X ω) :
    ∑ ω, mass ω * Y ω ≤
      ((∑ ω, mass ω) ^ (2 ^ a - 1) * ∑ ω, mass ω * X ω) ^ (1 / ((2 ^ a : ℕ) : ℝ)) := by
  refine (clow_holder_root mass Y hm hY (2 ^ a) Nat.one_le_two_pow).trans ?_
  refine Real.rpow_le_rpow ?_ ?_ (by positivity)
  · exact mul_nonneg (pow_nonneg (Finset.sum_nonneg fun ω _ => hm ω) _)
      (Finset.sum_nonneg fun ω _ => mul_nonneg (hm ω) (pow_nonneg (hY ω) _))
  · exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hYX ω) (hm ω))
      (pow_nonneg (Finset.sum_nonneg fun ω _ => hm ω) _)

end GelfondSarnak.PisotNumeration
