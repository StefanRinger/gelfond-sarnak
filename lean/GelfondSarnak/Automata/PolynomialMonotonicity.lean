import GelfondSarnak.Automata.PolynomialLeadingApproximation
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The fixed initial segment in the high-reset argument

A real polynomial with positive leading coefficient is eventually positive.
For a nonconstant polynomial the same statement applies to its derivative,
so the polynomial is strictly increasing on one fixed terminal interval.
The resulting integer cutoff is independent of the ambient window length.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section

/-- Paper: thm:automatic-orbit. A positive leading coefficient
implies eventual positivity, including the constant-polynomial case. -/
theorem real_polynomial_eventually_positive (polynomial : Polynomial ℝ)
    (hleading : 0 < polynomial.leadingCoeff) :
    ∃ cutoff : ℝ, ∀ input : ℝ, cutoff ≤ input → 0 < polynomial.eval input := by
  by_cases hdegree : polynomial.natDegree = 0
  · have hconstant : polynomial = Polynomial.C polynomial.leadingCoeff := by
      simpa only [Polynomial.leadingCoeff, hdegree] using
        Polynomial.eq_C_of_natDegree_eq_zero hdegree
    refine ⟨0, ?_⟩
    intro input _
    rw [hconstant, Polynomial.eval_C]
    exact hleading
  · have hlimit := polynomial.tendsto_atTop_of_leadingCoeff_nonneg
      (Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hdegree)) hleading.le
    exact Filter.eventually_atTop.mp (hlimit.eventually (Filter.eventually_gt_atTop 0))

/-- Paper: thm:automatic-orbit. A nonconstant real polynomial
with positive leading coefficient is strictly increasing beyond one fixed cutoff. -/
theorem real_polynomial_eventually_strictMono (polynomial : Polynomial ℝ)
    (hdegree : 1 ≤ polynomial.natDegree) (hleading : 0 < polynomial.leadingCoeff) :
    ∃ cutoff : ℝ, StrictMonoOn polynomial.eval (Set.Ici cutoff) := by
  have hderivativeLeading : 0 < polynomial.derivative.leadingCoeff := by
    rw [Polynomial.leadingCoeff_derivative]
    exact mul_pos hleading (by exact_mod_cast (show 0 < polynomial.natDegree by omega))
  obtain ⟨cutoff, hpositive⟩ :=
    real_polynomial_eventually_positive polynomial.derivative hderivativeLeading
  refine ⟨cutoff, strictMonoOn_of_deriv_pos (convex_Ici cutoff)
    polynomial.differentiable.continuous.continuousOn ?_⟩
  intro input hinput
  rw [Polynomial.deriv]
  exact hpositive input (show cutoff ≤ input from interior_subset hinput)

end

end GelfondSarnak.Automata
