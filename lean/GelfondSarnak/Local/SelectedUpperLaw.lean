module

public import GelfondSarnak.Local.UpperSlope
public import GelfondSarnak.Probability.Support

@[expose] public section

/-! # Deterministic upper laws, chosen before the original future coordinates -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Drawing

/-- The selected original law depends only on the already fixed polynomial coefficients and
numerical scales. -/
def selectedUpperLaw {vars s B Q : ℕ} (hB : 0 < B) (hQ : 4 ≤ Q)
    (U : ℝ) (hU : 1 ≤ U) (P : MvPolynomial (Fin vars) ℝ) (hP : P.totalDegree ≤ s - 1) :
    FiniteLaw (Fin B) := (upper_draw_mvPolynomial hB hQ U hU P hP).choose

/-- Paper: `b:sp-upperdraw`, the selected law works simultaneously on every original future integer
tuple. -/
theorem selectedUpperLaw_support {vars s B Q : ℕ} (hB : 0 < B) (hQ : 4 ≤ Q)
    (U : ℝ) (hU : 1 ≤ U) (P : MvPolynomial (Fin vars) ℝ) (hP : P.totalDegree ≤ s - 1)
    (p p' : Fin B) (hp : 0 < (selectedUpperLaw hB hQ U hU P hP).weight p)
    (hp' : 0 < (selectedUpperLaw hB hQ U hU P hP).weight p')
    (z : Fin vars → ℤ) (hz : ∀ j, |(z j : ℝ)| ≤ U) :
    circleNorm (((p.val : ℝ) - p'.val) * MvPolynomial.eval (fun j => (z j : ℝ)) P) ≤
      2 * (P.support.card : ℝ) / (Q : ℝ) ^ 2 :=
  (upper_draw_mvPolynomial hB hQ U hU P hP).choose_spec.1 p p' hp hp' z hz

/-- Paper: `b:sp-upperdraw`, the same selected law retains its full Fourier domination for offset
marginal tests. -/
theorem selectedUpperLaw_fourier {vars s B Q : ℕ} (hB : 0 < B) (hQ : 4 ≤ Q)
    (U : ℝ) (hU : 1 ≤ U) (P : MvPolynomial (Fin vars) ℝ) (hP : P.totalDegree ≤ s - 1)
    (H : Fin B → ℂ) :
    ‖(selectedUpperLaw hB hQ U hU P hP).complex H‖ ≤
      (upperRadius Q U (s - 1) ^ P.support.card)⁻¹ * linearPeak H :=
  (upper_draw_mvPolynomial hB hQ U hU P hP).choose_spec.2 H

/-- Paper: `b:sp-iteration`.
Every nonzero original independent product sample satisfies the actual selected polynomial return,
without conditioning the product law or changing any marginal. -/
theorem selectedUpperLaw_product_support {vars s B Q : ℕ} (hB : 0 < B) (hQ : 4 ≤ Q)
    (U : ℝ) (hU : 1 ≤ U) (P : MvPolynomial (Fin vars) ℝ) (hP : P.totalDegree ≤ s - 1)
    (laws : List (FiniteLaw (Fin B))) (direction : Fin laws.length)
    (hlaw : laws.get direction = selectedUpperLaw hB hQ U hU P hP)
    (t : DrawSamples B laws.length) (ht : (drawProductLaw laws).weight t ≠ 0)
    (z : Fin vars → ℤ) (hz : ∀ j, |(z j : ℝ)| ≤ U) :
    circleNorm ((drawVector t direction : ℝ) * MvPolynomial.eval (fun j => (z j : ℝ)) P) ≤
      2 * (P.support.card : ℝ) / (Q : ℝ) ^ 2 := by
  have hpair := drawProductLaw_coordinate_support laws t ht direction
  rw [hlaw] at hpair
  have hp := lt_of_le_of_ne ((selectedUpperLaw hB hQ U hU P hP).nonneg (drawPairVector t direction).1) hpair.1.symm
  have hp' := lt_of_le_of_ne ((selectedUpperLaw hB hQ U hU P hP).nonneg (drawPairVector t direction).2) hpair.2.symm
  have hh := selectedUpperLaw_support hB hQ U hU P hP _ _ hp hp' z hz
  rw [drawVector_eq_pairVector]
  simpa only [drawDifference, drawStep, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one, add_sub_add_right_eq_sub] using hh

/-- Paper: `b:sp-upperdraw`, all selected stage laws are fixed from the prefix before any remaining
coordinate is supplied. -/
theorem selectedUpperLaw_prefix_congr {vars s B Q : ℕ} (hB : 0 < B) (hQ : 4 ≤ Q)
    (U : ℝ) (hU : 1 ≤ U) {P P' : MvPolynomial (Fin vars) ℝ}
    (hP : P.totalDegree ≤ s - 1) (hP' : P'.totalDegree ≤ s - 1) (heq : P = P') :
    selectedUpperLaw hB hQ U hU P hP = selectedUpperLaw hB hQ U hU P' hP' := by
  subst P'
  rfl

end GelfondSarnak.Local
