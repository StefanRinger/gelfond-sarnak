module

public import GelfondSarnak.Local.FormalModulus
public import GelfondSarnak.Local.TaylorCoefficients

@[expose] public section

/-! # The fresh coefficient bound at every actual child height -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Local

open Classical Parameters Targets Filter

/-- Paper: `b:sp-aff`, actual formal returns and the exact child-height quotient give the new
current-order error `b_u N^(-89 gamma_u/100)`. -/
theorem eventually_actual_fresh_return {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (datum : LocalDatum shape), LocalRootTests grid datum → ∀ (x : ℕ → ℤ)
      (i : Fin (parameterTree fixed).created.length) (hp : (treeNode fixed i).parent ≠ 0),
      let r := parentRecord fixed (treeNode fixed i) (List.get_mem _ _) hp
      let steps := actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length
      ∀ (height : ℕ), height ∈ nodeHeightRange grid (treeNode fixed i) →
      ∀ (label : Fin (shape.positionCount r.node.base)) (z : Fin (1 + r.pendingOther.length) → ℤ),
      (∀ j, |(z j : ℝ)| ≤ N ^ (r.gamma fixed / (100 * (shape.degree : ℝ)))) →
      circleNorm (MvPolynomial.eval (fun j => (z j : ℝ)) (recordFormalPolynomial datum r steps x label) *
        (actualTreeMultiplier fixed hs grid datum x i : ℝ) ^ r.node.order /
          (localBaseRadix fixed (localEpsilon fixed) N (treeNode fixed i).base : ℝ) ^ height) ≤
        (r.coefficients : ℝ) * N ^ (-(89 / 100 : ℝ) * r.gamma fixed) := by
  filter_upwards [eventually_actual_formal_value_bound fixed hs, eventual_local_radix_bounds fixed,
    eventually_gt_atTop (1 : ℝ)] with N hvalues hradix hN
  intro grid datum hroot x i hp r steps height hheight label z hz
  let Q := localBaseRadix fixed (localEpsilon fixed) N (treeNode fixed i).base
  let small := Q ^ height
  let large := Q ^ nodeUpperHeight grid (treeNode fixed i)
  have hQ : 2 ≤ Q := by have := (hradix.2 (treeNode fixed i).base).2.2; dsimp only [Q]; omega
  have hsmall : 0 < small := pow_pos (by omega : 0 < Q) _
  have hlarge : 0 < large := pow_pos (by omega : 0 < Q) _
  have hwidth := actual_node_width hs grid (u := treeNode fixed i) (List.get_mem _ _) hN hQ hradix.1 hheight
  have hdiv : small ∣ large := hwidth.1
  have hsmallR : (small : ℝ) ≠ 0 := by exact_mod_cast hsmall.ne'
  have hlargeR : (large : ℝ) ≠ 0 := by exact_mod_cast hlarge.ne'
  have hr := parentRecord_spec fixed (treeNode fixed i) (List.get_mem _ _) hp
  have hratio : ((large / small : ℕ) : ℝ) ≤ N ^ (r.gamma fixed / 10) := by
    rw [Nat.cast_div hdiv hsmallR]
    simpa only [small, large, Q, Nat.cast_pow, hr.2.2] using hwidth.2.1.trans hwidth.2.2
  have hU : 1 ≤ N ^ (r.gamma fixed / (100 * (shape.degree : ℝ))) :=
    Real.one_le_rpow hN.le (div_nonneg (r.gamma_pos fixed).le (by positivity))
  have hvalue := hvalues grid datum hroot x i hp label _ hU z hz
  let value := MvPolynomial.eval (fun j => (z j : ℝ)) (recordFormalPolynomial datum r steps x label) *
    (actualTreeMultiplier fixed hs grid datum x i : ℝ) ^ r.node.order
  have hval : circleNorm (value / (large : ℝ)) ≤
      (r.coefficients : ℝ) * (N ^ (r.gamma fixed / (100 * (shape.degree : ℝ)))) ^
        (shape.degree - r.node.order) * N ^ (-r.gamma fixed) := by
    simpa only [value, large, Q, Nat.cast_pow, treeChildModulus] using hvalue
  have hh := fresh_return_numeric hN.le (r.gamma_pos fixed).le (Nat.cast_nonneg r.coefficients) hratio
    (formal_input_power_bound hN.le (r.gamma_pos fixed).le shape.degree_pos (Nat.sub_le _ _)) hval
  have heq : ((large / small : ℕ) : ℝ) * (value / (large : ℝ)) = value / (small : ℝ) := by
    rw [Nat.cast_div hdiv hsmallR]
    field_simp
  rw [heq] at hh
  simpa only [value, small, Q, Nat.cast_pow] using hh

/-- The literal outside-subtree point encoded by the stored formal variables. -/
def recordFormalPoint {shape : LocalShape} (datum : LocalDatum shape) (r : ProcessingRecord shape)
    (steps : ℕ → ℕ) (x : ℕ → ℤ) (z : Fin (1 + r.pendingOther.length) → ℤ) : ℝ :=
  recordFixedShift r steps x + ∑ j, recordVariableSteps datum r steps j * (z j : ℝ)

/-- Paper: `b:sp-formal`, the selected multivariate polynomial evaluates to the exact scaled
derivative at its literal outside point. -/
theorem recordFormalPolynomial_eval {shape : LocalShape} (datum : LocalDatum shape)
    (r : ProcessingRecord shape) (steps : ℕ → ℕ) (x : ℕ → ℤ)
    (label : Fin (shape.positionCount r.node.base)) (z : Fin (1 + r.pendingOther.length) → ℤ) :
    MvPolynomial.eval (fun j => (z j : ℝ)) (recordFormalPolynomial datum r steps x label) =
      (steps r.node.creation : ℝ) ^ r.node.order *
        (dividedDerivative (recordPolynomial datum r label) r.node.order).eval (recordFormalPoint datum r steps x z) := by
  exact formalDerivativePolynomial_eval _ _ _ _ _ _

end GelfondSarnak.Local
