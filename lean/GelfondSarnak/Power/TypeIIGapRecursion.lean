import GelfondSarnak.Power.LargeAmplitudeParameters
import GelfondSarnak.Local.LocalWindowTheorem
import GelfondSarnak.Transfer.PolynomialFixedSelection
import GelfondSarnak.Power.TypeIScaleParameters
import GelfondSarnak.Power.LocalDegreeSelection
import GelfondSarnak.Parameters.PowerBudgets

/-! # The literal finite Type-II gap recursion and first actual gap

The epsilon minimum ranges over every genuine degree 1,...,r. Its
entries come from the actual original local trees, followed by the
explicit target-height cap. The chosen gap and its Taylor orders follow
from the genuine empty-gap argument. Local estimates are only
collected at their unchanged original epsilon: no estimate at the
smaller capped epsilon is asserted or assumed in this module.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical

namespace GelfondSarnak.PowerTransfer
open Targets Parameters Local Filter

/-- Paper: b:sp-powerscales. The actual Type-II analytic order is
fixed after the Type-I outer exponent and before every moving scale. -/
def typeIIPowerAnalyticOrder (c b : ℝ) : ℕ := ⌈2 * (c + 2) / b⌉₊ + 4

/-- Paper: b:sp-powerscales. The literal first gap uses all four
original fixed distances, including the previously chosen outer exponent. -/
def typeIIPowerInitialGap (c b : ℝ) : ℝ :=
  min b (min (c - (typeIPowerDegree c : ℝ))
    (min (1 + (typeIPowerDegree c : ℝ) - c) (c - 1))) /
      (10000 * (typeIIPowerAnalyticOrder c b : ℝ) ^ 2)

/-- Paper: b:sp-powerscales. The actual candidate order is positive. -/
theorem typeIIPowerAnalyticOrder_ge_four (c b : ℝ) : 4 ≤ typeIIPowerAnalyticOrder c b := by
  unfold typeIIPowerAnalyticOrder
  omega

/-- Paper: b:sp-powerscales. The original first gap is positive
and is at most one before the ratio, order list or multiplier pair is chosen. -/
theorem typeIIPowerInitialGap_bounds {c b : ℝ} (hc : 1 < c)
    (hnonintegral : c ∉ Set.range (Int.cast : ℤ → ℝ))
    (hb : 0 < b) (hbsmall : b ≤ 1 / 100) :
    0 < typeIIPowerInitialGap c b ∧ typeIIPowerInitialGap c b ≤ 1 := by
  have hd := typeIPowerDegree_bounds hc hnonintegral
  have hr : (4 : ℝ) ≤ typeIIPowerAnalyticOrder c b := by
    exact_mod_cast typeIIPowerAnalyticOrder_ge_four c b
  have hnum : 0 < min b (min (c - (typeIPowerDegree c : ℝ))
      (min (1 + (typeIPowerDegree c : ℝ) - c) (c - 1))) :=
    lt_min hb (lt_min (by linarith [hd.2.1])
      (lt_min (by linarith [hd.2.2]) (by linarith)))
  have hden : 1 ≤ 10000 * (typeIIPowerAnalyticOrder c b : ℝ) ^ 2 := by nlinarith
  refine ⟨div_pos hnum (by linarith), ?_⟩
  unfold typeIIPowerInitialGap
  exact ((div_le_self hnum.le hden).trans (min_le_left _ _)).trans (by linarith)

section FixedFamily
variable (shape : LocalShape) (hgroups : shape.groups = 2)
  (star : Fin shape.baseCount) (position : Fin (shape.positionCount star))
  (r : ℕ) (hr : 1 ≤ r) (targetHeight : ℕ) (hheight : 1 ≤ targetHeight)

end FixedFamily

/-- Paper: b:sp-gap. The original Type-II ratio lies inside the
true candidate degree cap chosen before that ratio. -/
theorem typeIIPowerRatio_degree_cap {c b rho : ℝ} (hc : 1 < c) (hb : 0 < b)
    (hlower : 1 + b / 2 ≤ rho) (hupper : rho ≤ 2 / b) :
    1 ≤ rho ∧ 1 < c * rho ∧ c * rho ≤ (typeIIPowerAnalyticOrder c b : ℝ) - 1 := by
  have hrho : 1 ≤ rho := by linarith
  have hcpos : 0 < c := by linarith
  have hproduct : c ≤ c * rho := by nlinarith
  have hcap : c * rho ≤ 2 * (c + 2) / b := by
    have hmul := mul_le_mul_of_nonneg_left hupper hcpos.le
    have hpositive : 0 ≤ 4 / b := by positivity
    calc
      c * rho ≤ c * (2 / b) := hmul
      _ ≤ c * (2 / b) + 4 / b := le_add_of_nonneg_right hpositive
      _ = 2 * (c + 2) / b := by ring
  have hceil : 2 * (c + 2) / b ≤ (⌈2 * (c + 2) / b⌉₊ : ℝ) := Nat.le_ceil _
  refine ⟨hrho, lt_of_lt_of_le hc hproduct, ?_⟩
  have horder : (typeIIPowerAnalyticOrder c b : ℝ) = (⌈2 * (c + 2) / b⌉₊ : ℝ) + 4 := by
    simp only [typeIIPowerAnalyticOrder, Nat.cast_add, Nat.cast_ofNat]
  linarith

end GelfondSarnak.PowerTransfer
